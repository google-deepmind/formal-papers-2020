# Regularity and Energy Transfer for a Nonlinear Beam Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Giuseppe Maria Coclite, Giuseppe Fanizza, Francesco Maddalena
- **Source**: `arXiv:2011.05246v1` (*Applied Mathematics Letters* 115 (2021), 106959; DOI: `10.1016/j.aml.2020.106959`)
- **Compiled TeX**: `Scale_coupling-fin.tex`
- **Modules**: `Papers/arxiv_2011_05246/*.lean` (`Papers_arxiv_2011_05246`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero megatheorems and zero open-conjecture assumptions.

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing the compiled source `Scale_coupling-fin.tex` (`arXiv:2011.05246v1`, Giuseppe Maria Coclite, Giuseppe Fanizza, and Francesco Maddalena, *Regularity and energy transfer for a nonlinear beam equation*, *Applied Mathematics Letters* 115 (2021), 106959). Each item cites the exact location in `arXiv:2011.05246v1`, explains the mathematical discrepancy, points to a compiling Lean counterexample on the paper's canonical Sobolev and weak-solution carriers, and references the amended statement proved in the formalization. Additionally, a minor notational typo appears on the right-hand side of Eq. (1.7) in Definition 1.1, which prints $\Phi(u_0(x))$ in place of the initial displacement $\Phi(v_0(x))$; the formalization resolves this directly in `beamInitialEnergy` using $v_0$.

---

### 1. Initial-Velocity Frequency in Lemma 2.2

- **Source location (`arXiv:2011.05246v1`)**: Section 2, Lemma 2.2, unnumbered initial-condition display at lines 404–407 (and its proof display at line 422) of `Scale_coupling-fin.tex`.
- **Note**: In the detached regime $\lvert u\rvert > 1$, Lemma 2.2 shows that the spatial modes $n \ge 1$ evolve according to $\alpha_n(t) = B_n \cos(\nu_n t + \psi_n)$ with detached frequency $\nu_n = \lvert\kappa_1\rvert (n\pi / L)^2$ (Eq. (2.8), line 399). Differentiating at $t = 0$ gives $\dot{\alpha}_n(0) = -B_n \nu_n \sin(\psi_n)$. However, the displayed initial-velocity expansion in Lemma 2.2 writes
  \[
    v_1(x) = -\sum_{n=1}^\infty B_n \omega_n \sin(\psi_n) u_n(x) + C_1 u_0(x),
  \]
  using the attached frequency $\omega_n = \bigl[\kappa_1^2 (n\pi / L)^4 + \kappa_2^2\bigr]^{1/2}$ from Lemma 2.1 instead of $\nu_n$. Whenever $\kappa_2 \ne 0$, $\omega_n > \nu_n$, so $(B_n, \psi_n)$ cannot simultaneously match $\alpha_n(t) = B_n \cos(\nu_n t + \psi_n)$ for $t > 0$ and the printed formula for $v_1$.
- **Lean counterexample**: `Papers.arxiv_2011_05246.erratum_lemma_detached_initial_vel_counterexample` (`Papers/arxiv_2011_05246/Errata.lean`) constructs the globally detached dissipative weak solution $u(t, x) = 2 + \sin(t)\,u_1(x)$ on $(0, \pi)$ with $\kappa_1 = \kappa_2 = 1$, $v_0 = 2$, and $v_1 = u_1$, satisfying $\lvert u(t, x)\rvert > 1$ everywhere and $E[u]{}(t) = (\pi + 1)/2$, and proves that no parameters $(B, \psi, C_0, C_1)$ satisfy both $\alpha_n(t) = B_n \cos(\nu_n t + \psi_n)$ almost everywhere and the $\omega_n$-weighted expansion of $v_1$ (since $\omega_1 = \sqrt{2} \ne 1 = \nu_1$).
- **Formalized statement**: `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_spectral_decomposition` (`Papers/arxiv_2011_05246/Spectral.lean`) proves Lemma 2.2 with $\nu_n$ (`detachedFreq L κ₁ (n + 1)`) in the $L^2(0, L)$ expansion of $v_1$.

---

### 2. Joint Inconsistency of the Non-$C^1$ Hypothesis in Corollary 2.1

- **Source location (`arXiv:2011.05246v1`)**: Section 2, Corollary 2.1, lines 493–501 of `Scale_coupling-fin.tex`.
- **Note**: Corollary 2.1 assumes that $u$ is a dissipative solution in the sense of Definition 1.1 satisfying constant initial data $(v_0, v_1)$ with $\lvert v_0\rvert < 1$ (Eq. (1.8)), full-interval detachment $\lvert u(\bar{t}, x)\rvert > 1$ for all $x \in [0, L]$ at some $\bar{t} > 0$ (Eq. (1.9)), and the negation of $u \in C^1([0, \infty) \times [0, L])$ (Eq. (1.10)). Under Definition 1.1 with $\kappa_1 > 0$, however, Eqs. (1.8) and (1.9) already force $u$ to be spatially constant for all $t \ge 0$, energy preserving, and in $C^1([0, \infty) \times [0, L])$: before the first time $t_* \in (0, \bar{t})$ at which $\lvert u\rvert$ reaches $1$, $u$ is a spatially homogeneous harmonic oscillation crossing $\lvert u(t_*, \cdot)\rvert = 1$ with nonzero velocity $\dot{\alpha}_0(t_*)$; immediately after $t_*$, the Lipschitz continuity of $\dot{\alpha}_0$ combined with $E[u]{}(t) \le E[u]{}(0)$ bounds the non-zero-mean $L^2$ tail by $O((t - t_*)^{3/2})$ and $\lVert \partial_{xx}^2 u(t, \cdot)\rVert_{L^2}$ by $O((t - t_*)^{1/2})$, which by 1D $H^2(0, L)$ Agmon interpolation gives $\lVert u(t, \cdot) - \alpha_0(t)/\sqrt{L}\rVert_{L^\infty} = O((t - t_*)^{5/4}) = o(t - t_*)$, keeping $\lvert u(t, x)\rvert > 1$ across $[0, L]$ on $(t_*, t_* + \delta]$ and hence for all $t > t_*$. Consequently, every spatial mode $n \ge 1$ vanishes identically, $\alpha_0$ has a continuous derivative across $t_*$, and $u \in C^1([0, \infty) \times [0, L])$, making the hypothesis $\neg\text{(1.10)}$ impossible under (1.8)–(1.9).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2011_05246.IsDissipativeSolution.c1_and_energyPreserving_and_const_of_const_init_of_detached` (`Papers/arxiv_2011_05246/DetachedRegularity.lean`) proves `IsC1BeamReg`, `IsEnergyPreserving`, and global spatial constancy directly from `IsDissipativeSolution`, $0 < \kappa_1$, (1.8), and (1.9); `Papers.arxiv_2011_05246.erratum_corollary_nonc1_vacuous` (`Papers/arxiv_2011_05246/Errata.lean`) deduces `False` when `¬ IsC1BeamReg L u` is adjoined.
- **Formalized statement**: `Papers.arxiv_2011_05246.IsDissipativeSolution.mode_decay_of_detached_from` and `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_const_init_bounds` (`Papers/arxiv_2011_05246/MainTheorem.lean`) formulate the detached energy-dissipation estimates directly for dissipative weak solutions that enter the detached regime $\lvert u\rvert > 1$ on $(t_0, \infty) \times (0, L)$ without imposing the inconsistent assumption $\neg\text{(1.10)}$ alongside (1.8)–(1.9).

---

### 3. Asymptotic Mode Decay $B_n \lesssim n^{-5/2}$ vs. $\sum_{n=1}^\infty B_n^2 n^4 < \infty$ in Corollary 2.1

- **Source location (`arXiv:2011.05246v1`)**: Section 2, Corollary 2.1, Eq. (2.14) at line 499 and Eq. (2.16) at lines 516–521 of `Scale_coupling-fin.tex`.
- **Note**: In the proof of Corollary 2.1, the second estimate $B_n \lesssim n^{-5/2}$ of Eq. (2.14) is deduced solely from the convergence of the weighted series
  \[
    \sum_{n=1}^\infty B_n^2 n^4 \le \frac{\kappa_2^2 (A_0^2 - L) L^4}{\pi^4 \kappa_1^2} < \infty.
  \]
  Convergence of $\sum_{n=1}^\infty B_n^2 n^4$ implies only $B_n^2 n^4 \to 0$, i.e., $B_n = o(n^{-2})$ (and in particular $\lvert B_n\rvert \le C n^{-2}$), not $B_n = O(n^{-5/2})$; the stronger $O(n^{-5/2})$ bound requires an additional regularity or monotonicity hypothesis such as $n \mapsto B_n^2 n^4$ being nonincreasing (by Cauchy's condensation / tail-block inequality). Along lacunary frequencies $n_k = 16^{k+1}$ with amplitudes $B_{n_k} = 2^{-9(k+1)}$, one has $\sum_{k=0}^\infty B_{n_k}^2 n_k^4 = \sum_{k=0}^\infty 4^{-(k+1)} = 1/3 < \infty$, whereas $n_k^{5/2} B_{n_k} = 2^{k+1} \to \infty$.
- **Lean counterexamples**:
  1. `Papers.arxiv_2011_05246.erratum_sequence_decay_counterexample` (`Papers/arxiv_2011_05246/Errata.lean`) proves at the sequence level that $b(16^{k+1}) = 2^{-9(k+1)}$ (and $0$ otherwise) satisfies $\sum_{n=1}^\infty b(n)^2 n^4 = 1/3$ while violating $\exists C,\; \forall n > 1,\; \lvert b(n)\rvert \le C n^{-5/2}$.
  2. `Papers.arxiv_2011_05246.erratum_solution_decay_counterexample` (`Papers/arxiv_2011_05246/Errata.lean`, built on `Papers.arxiv_2011_05246.lac_isDissipativeSolution_witness` in `Papers/arxiv_2011_05246/LacunarySolution.lean`) realizes this sequence as a genuine globally detached dissipative weak solution $u(t, x) = 10 + \sum_{k=0}^\infty 2^{-9(k+1)} \sin(2^{8(k+1)} t)\,u_{16^{k+1}}(x)$ on $(0, \pi)$ with $\kappa_1 = \kappa_2 = 1$, satisfying Definition 1.1 (`IsDissipativeSolution`), $\lvert u(t, x)\rvert > 1$ everywhere, and $\sum_{n=1}^\infty B_n^2 n^4 < \infty$, while disproving $\lvert B_n\rvert \le C n^{-5/2}$ for every detached modal representation of $u$.
- **Formalized statement**: `Papers.arxiv_2011_05246.IsDissipativeSolution.mode_decay_of_detached_from` (`Papers/arxiv_2011_05246/MainTheorem.lean`) proves both the unconditional sharp decay $n^2 \lvert B_n\rvert \to 0$ (and $\lvert B_n\rvert \le C n^{-2}$) from $\sum_{n=1}^\infty B_n^2 n^4 < \infty$, and the conditional $O(n^{-5/2})$ bound under `AntitoneOn (fun n ↦ B n ^ 2 * (n : ℝ) ^ 4) (Ici 1)`.

## Source & Attribution

- **Title**: *Regularity and energy transfer for a nonlinear beam equation*
- **Author(s)**: Giuseppe Maria Coclite, Giuseppe Fanizza, Francesco Maddalena
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.05246 (`arXiv:2011.05246v1`); DOI: https://doi.org/10.1016/j.aml.2020.106959; *Applied Mathematics Letters* Volume 115, May 2021, 106959
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Formulation

This directory formalizes the mathematical content of Coclite, Fanizza, and Maddalena, *Regularity and energy transfer for a nonlinear beam equation* (`arXiv:2011.05246v1`), which studies the fourth-order Bernoulli–Navier beam equation on a bounded interval $(0, L)$ ($0 < L$) with an elastic-breakable substrate adhesion law:

\[
  \partial_{tt}^2 u = -\kappa_1^2 \partial_{xxxx}^4 u - \Phi'(u), \qquad t > 0,\; 0 < x < L,
\]

subject to homogeneous Neumann boundary conditions $\partial_x u(t, 0) = \partial_x u(t, L) = 0$ and $\partial_{xxx}^3 u(t, 0) = \partial_{xxx}^3 u(t, L) = 0$, and initial data $(v_0, v_1) \in H^2(0, L) \times L^2(0, L)$. The adhesive potential $\Phi(u) = \frac{1}{2}\kappa_2^2 \min(\lvert u\rvert, 1)^2$ produces a jump discontinuity in $\Phi'(u)$ across the debonding threshold $\lvert u\rvert = 1$, modeled in the weak formulation via measurable selections $h_u \in \partial\Phi'(u)$ of the Filippov subdifferential.

All function spaces, differential operators, boundary traces, and spectral expansions are represented on canonical Sobolev and $L^p$ spaces:
- Spatial Sobolev spaces $H^2(0, L)$ (`TauCeti.Wkp volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2`) and $L^2(0, L)$ (`Lp ℝ 2 (volume.restrict (Ioo 0 L))`), with endpoint derivative traces extracted via `TauCeti.Wkp.derivIntervalRepresentativeL`.
- Space-time Bochner regularity $u_t, u_{xx} \in L^\infty(0, \infty; L^2(0, L))$, $u \in L^\infty(0, T; H^2(0, L))$ for all $T > 0$, and weak time differentiation via `TauCeti.HasWeakLineDerivOn`.
- The orthonormal Neumann cosine Hilbert basis $\{u_n\}_{n \in \mathbb{N}}$ of $L^2(0, L)$ (`FourierSeries.intervalCosineBasis` in `PaperLib/Analysis/Fourier/IntervalCosine.lean`), together with $H^2(0, L)$ integration by parts and Parseval identities for $\partial_{xx}^2 u$.

Three statement discrepancies in Section 2 of `arXiv:2011.05246v1` (in Lemma 2.2 and Corollary 2.1) are documented in `## Formalization Notes` alongside compiling counterexamples in `Errata.lean` and sharp amended theorems in `Spectral.lean`, `MainTheorem.lean`, and `DetachedRegularity.lean`.

## Module Overview and Source Mapping

| Module | Paper correspondence | Mathematical content |
|:--- |:--- |:--- |
| `Basic.lean` | Section 1, Eqs. (1.1)–(1.7), Definition 1.1 | Adhesive potential `phiPotential`, regular derivative `phiDeriv`, Filippov subdifferential `InFilippovSubdiffPhiPrime`, modal frequencies `attachedFreq` ($\omega_n$) and `detachedFreq` ($\nu_n$), energy functional `beamEnergy` and `beamInitialEnergy`, Neumann spectral energy identities, dissipative weak solution predicate `IsDissipativeSolution`, joint $C^1$ regularity `IsC1BeamReg`, and `IsEnergyPreserving`. |
| `WeakModalODE.lean` | Section 1, Eq. (1.6); Section 2, Eq. (2.5) | Spatial Fourier cosine coordinates `modeCoeff`, `modeVelCoeff`, and continuous modal velocity `modeVelocity`; bump-function lifting of smooth temporal test functions to Neumann-admissible space-time test functions; $C^1([0, \infty))$ regularity of every modal trajectory $\alpha_n$, initial traces at $t = 0$, $\sqrt{L}\kappa_2^2$-Lipschitz bound on the mean velocity, and harmonic-oscillator ODE uniqueness on arbitrary intervals. |
| `Spectral.lean` | Section 2, Eqs. (2.1)–(2.11), Lemma 2.1, Lemma 2.2 | Third-order Neumann boundary identities for cosine eigenmodes, local and global spectral decompositions in the attached regime (`attached_spectral_decomposition`) and detached regime (`detached_spectral_decomposition_from`, `detached_spectral_decomposition`, using the detached frequency $\nu_n$ in the initial velocity series). |
| `MainTheorem.lean` | Section 1, Theorem 1.1; Section 2, Proof of Theorem 1.1 & Corollary 2.1 | First threshold-crossing analysis (`preCrossing_of_const_init_of_detached`), Theorem 1.1 (`spatially_const_after_detachment`), and repaired detached energy-dissipation estimates (`mode_decay_of_detached_from`, `detached_const_init_bounds`) proving $C_1^2 \le 2 E[u]{}(0) - L\kappa_2^2$, $\sum_{n=1}^\infty B_n^2 n^4 < \infty$, $B_n = o(n^{-2})$, and $B_n = O(n^{-5/2})$ under antitonicity of $n \mapsto B_n^2 n^4$. |
| `DetachedRegularity.lean` | Section 1, Theorem 1.1; Section 2, Corollary 2.1 | One-dimensional $H^2(0, L)$ Agmon interpolation and post-crossing energy-dissipation bootstrap (`c1_and_energyPreserving_and_const_of_const_init_of_detached`) showing that any dissipative weak solution with $0 < \kappa_1$, constant initial data ($\lvert c_0\rvert < 1$), and full-interval detachment at some $\bar{t} > 0$ automatically satisfies `IsC1BeamReg`, `IsEnergyPreserving`, and global spatial constancy. |
| `SeparatedModes.lean` | Sections 1–2 (analytic witness infrastructure) | Compact-support time cutoffs, Fubini swap helpers, $H^2(0, L)$ cosine-mode liftings (`intervalCosineMode_wkp`) with explicit Sobolev norm bounds, and weak-PDE verification for separated cosine modes (`separated_mode_weak_eq`). |
| `Witnesses.lean` | Section 1, Theorem 1.1; Section 2, Lemma 2.1 | Non-vacuous regime-transition witness (`theorem_main_nonvacuous_witness`) on $(0, \pi)$ crossing from $\lvert u\rvert < 1$ to $\lvert u\rvert > 1$ at $t = \pi/6$ while satisfying all hypotheses of Theorem 1.1, and non-constant attached standing-wave witness (`attached_spatial_witness`). |
| `LacunarySolution.lean` | Section 2, Corollary 2.1 | Construction and full `IsDissipativeSolution` verification of the lacunary detached beam solution $u(t, x) = 10 + \sum_{k=0}^\infty 2^{-9(k+1)} \sin(2^{8(k+1)} t)\,e_{16^{k+1}}(x)$ on $(0, \pi)$ (`lac_isDissipativeSolution_witness`, `lacU_modeCoeff_eq`). |
| `Errata.lean` | Section 2, Lemma 2.2 & Corollary 2.1 | Compiling disproofs and structural discrepancy theorems (`erratum_lemma_detached_initial_vel_counterexample`, `erratum_corollary_nonc1_vacuous`, `erratum_sequence_decay_counterexample`, `erratum_solution_decay_counterexample`). |
