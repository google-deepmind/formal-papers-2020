# Parameter Robust Preconditioning for Multi-Compartmental Darcy Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eleonora Piersanti, Marie E. Rognes, and Kent-Andre Mardal, *Parameter robust preconditioning for multi-compartmental Darcy equations* (`arXiv:2003.09633v1`, `2020-03-21`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: `MPT-preconditioning.tex` (*Parameter robust preconditioning for multi-compartmental Darcy equations*, Eleonora Piersanti, Marie E. Rognes, Kent-Andre Mardal, `arXiv:2003.09633v1`, `2020-03-21`).

### 1. Missing Minus Sign in the Diffusion Block Matrix `\mathcal{K}` (Unnumbered Display Following Eq. (3))

- **Source location**: Section 2, unnumbered matrix display following Eq. (3), `MPT-preconditioning.tex`, line 176.
- **Note**: The display prints
  $$\mathcal{A} = \mathcal{K} + E, \qquad \mathcal{K} = \begin{pmatrix} K_1 \Delta & 0 & \cdots & 0 \\ 0 & K_2 \Delta & \cdots & 0 \\ \vdots & \vdots & \ddots & \vdots \\ 0 & 0 & \cdots & K_J \Delta \end{pmatrix},$$
  omitting the minus sign on each diagonal diffusion block `-K_j \Delta`. Elsewhere in the same preprint—namely the strong PDE in Eq. (1) (`-K_j \mathrm{div} \nabla p_j`), the variational form in Eq. (2) (`\langle K_j \nabla p_j, \nabla q_j \rangle`, obtained via integration by parts from `-K_j \Delta`), the block preconditioner in Eq. (4) (`-K_j \Delta + \sum_i \xi_{j \leftarrow i}`), and the transformed matrix in Eq. (14) (`(-\Delta)\tilde{K}`)—the positive-definite operator `-K_j \Delta` is used. With un-negated `K_j \Delta`, `\langle \mathcal{K} p, p \rangle` is negative definite (`-k(p, p) < 0`) for every nonzero `p \in (H^1_0(\Omega))^J` whenever `K_j > 0`, contradicting coercivity (Eqs. (7)–(8)).
- **Compiling Lean counterexample and repair**:
  - `Papers.arxiv_2003_09633.erratum_mptDiffusionBlock_missing_neg_sign` (`Papers/arxiv_2003_09633/WeakForm.lean`) constructs, on every nonempty open domain `\Omega \subseteq \mathbb{R}^{n+1}` with `J = 2` networks and positive permeabilities `K = (1, 1)`, a nonzero smooth compactly supported test field `\varphi \in (\mathcal{D}(\Omega))^2` (whose embedding `p` lies in `(H^1_0(\Omega))^2`) satisfying:
    1. `\sum_{j=1}^2 K_j \int_\Omega (\Delta \varphi_j) \varphi_j < 0`,
    2. `0 < k(p, p)`, and
    3. `\sum_{j=1}^2 K_j \int_\Omega (-\Delta \varphi_j) \varphi_j = k(p, p)`.
  - The general repaired strong-to-weak Green's identity for `C^2` compartment pressures with `-K_j \Delta` is established in `mptDiffusionForm_eq_sum_setIntegral_neg_laplacian`, `mptForm_eq_sum_setIntegral_neg_laplacian_add_exchange`, and `mptDiagForm_eq_sum_setIntegral_neg_laplacian_add`.

## Source & Attribution

- **Title**: *Parameter robust preconditioning for multi-compartmental Darcy equations*
- **Author(s)**: Eleonora Piersanti, Marie E. Rognes, Kent-Andre Mardal
- **Copyright**: Copyright © 2020 Eleonora Piersanti, Marie E. Rognes, Kent-Andre Mardal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.09633 (`arXiv:2003.09633v1`); arXiv math.NA (2020-03-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modeling & Numerical Benchmarks

- **Exact-solve modeling and computational tables**: All continuous and discrete theoretical results in Sections 1–4 are formalized on genuine `(H^1_0(\Omega))^J` Sobolev spaces, real symmetric matrices, conforming `P_k`/`P_1` simplicial finite element subspaces, exact block preconditioners `B^{-1/2} A B^{-1/2}`, and Conjugate Gradient iterates. While `feSingleBasis_blowup_lower_bound` applies to arbitrary conforming simplicial meshes, the concrete unit-square examples instantiate the theory on the uniform `N × N` triangular mesh `uniformTriMesh N` (`N \ge 2`) rather than the `2N × N` mesh used in the numerical runs of Example 1. The empirical FEniCS / `cbc.block` / Hypre algebraic multigrid (AMG) floating-point solver iteration counts and Krylov condition number estimates reported in Table 1, Table 2, and Table 3, as well as the figure `3net_mpt_tol1e-9.png` referenced in Example 4 (absent from the source archive), are external computational experiments; our discrete conditioning theorems model exact block solves rather than AMG approximations.

## Module Overview

| Module | Mathematical Content | Source Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2003_09633/Congruence.lean` | Permeability/exchange matrices, Hilbert decoupling, general simultaneous congruence diagonalization (Horn–Johnson Theorem 4.5.17), spectral reality/diagonalizability of `K^{-1} E`, distinct-eigenvalue column construction, explicit 2-network formulas | Section 3 (Eqs. (11)–(15), Example 2) |
| `Papers/arxiv_2003_09633/WeakForm.lean` | Product Sobolev space `(H^1_0(\Omega))^J`, diffusion/exchange/preconditioner bilinear forms, Poincaré coercivity and `C_\Omega` constants, `2` and `J + 1` continuity bounds, Lax–Milgram well-posedness, continuous Rayleigh quotient degeneration, strong-to-weak Green's identity, sign discrepancy counterexample and repair | Sections 1–2 (Eqs. (1)–(10) and unnumbered display following Eq. (3)) |
| `Papers/arxiv_2003_09633/Preconditioning.lean` | Continuous `p = T \tilde{p}` equivalence, transposed forcing `T^T g`, decoupled diagonal form `\tilde{\mathcal{B}}`, unit coercivity/continuity (`1`), decoupled scalar equations, 2-network specialization under `twoNetT` | Section 3 (Eqs. (11)–(17), Example 2) |
| `Papers/arxiv_2003_09633/Discretization.lean` | Homogeneous-Dirichlet conforming finite element spaces, Kronecker congruence `(T \otimes I_M)^T A_h (T \otimes I_M) = \tilde{A}_h`, block-diagonal decoupling, symmetric preconditioning, Chebyshev CG convergence, standard preconditioner bounds/blowup, exact `\kappa_2 = 1` and 1-step CG termination | Section 2 (Example 1) & Section 3 (Eqs. (16)–(17)) |
| `Papers/arxiv_2003_09633/Examples.lean` | Rescaled Courant hat finite element and full `P_1` nontriviality on `(0, 1)^2` with `uniformTriMesh N` (`N \ge 2`), linear `\xi_{0 \leftarrow 1} \to \infty` condition-number divergence, and joint 2-network and 3-network witness theorems | Section 2 (Example 1) & Section 4 (Example 3, Example 4) |
