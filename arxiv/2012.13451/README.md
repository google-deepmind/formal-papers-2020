# The $\theta$-Congruent Numbers Elliptic Curves via a Fermat-Type Theorem (`arXiv:2012.13451v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sajad Salami and Arman Shamsi Zargar, *The $\theta$-congruent numbers elliptic curves via a Fermat-type theorem* (`arXiv:2012.13451v1`, `main.tex`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the `PaperLib` megatheorem `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (Mazur's 1977 rational torsion theorem, Theorem 2.1).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2012.13451v1`) of Sajad Salami and Arman Shamsi Zargar, *The $\theta$-congruent numbers elliptic curves via a Fermat-type theorem*. Items 1–3 and 5 are accompanied by compiling Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2012_13451/Errata.lean) on genuine carriers satisfying all standing and local assumptions of the paper, and each item is accompanied by a sharp amended theorem.

1. **Equal-leg characterization (Remark 2.4, `main.tex`, lines 351–369)**
   - **Note**: Remark 2.4 states that for a $\theta$-congruent number $N > 0$, there exists a rational $\theta$-triple $(a, b, c)$ with $|a| = |b|$ if and only if both $2r(r - s)$ and $2r(r + s)$ are rational squares, writing an $a = -b$ branch with $2rN = a^2$ and $2r(r + s) = (rc/a)^2$. However, for $N > 0$ and $r > 0$, the defining relation $ab = 2rN > 0$ forces $a$ and $b$ to have the same sign, so $a = -b$ cannot occur; consequently $2r(r + s)$ need not be a square, whereas $2rN$ itself must be a rational square.
   - **Counterexample (`Errata.lean`)**: `errata_crite_piDivThree_one` exhibits $\theta = \pi/3$ ($r = 2, s = 1$), $N = 1$ (squarefree, $0 < N$), and the rational $(\pi/3)$-triple $(2, 2, 2)$ with $|a| = |b|$, for which $2r(r + s) = 12$ is not a square in $\mathbb{Q}$.
   - **Amended formulation (`Basic.lean`)**: `not_exists_isThetaTriple_neg_legs` rules out $a = -b$ for $N > 0$, and `isThetaTriple_eq_abs_legs_iff` establishes the sharp equivalence: $\exists (a, b, c), \mathrm{IsThetaTriple}\ \theta\ N\ a\ b\ c \wedge |a| = |b| \iff \mathrm{IsSquare}(2rN) \wedge \mathrm{IsSquare}(2r(r - s))$.

2. **Sign of $d_n := b_n^2 - a_n^2$ (Equations (6) and (7), `main.tex`, lines 466–480)**
   - **Note**: Equations (6) and (7) equate $d_n := b_n^2 - a_n^2$ with the non-negative principal square root $\sqrt{c_n^4 + 8sNc_n^2 - 16N^2(r^2 - s^2)}$, which fails in sign whenever $|a_n| > |b_n|$.
   - **Counterexample (`Errata.lean`)**: `errata_eq4a_sign_piDivThree_six` exhibits $\theta = \pi/3$ ($r = 2, s = 1$), $N = 6$ (squarefree, $0 < N$), and the rational $(\pi/3)$-triangle $(8, 3, 7)$, where $b_0^2 - a_0^2 = -55 \neq 55 = \sqrt{c_0^4 + 8sNc_0^2 - 16N^2(r^2 - s^2)}$.
   - **Amended formulation (`FermatTransform.lean`, `FermatIteration.lean`)**: `isThetaTriple_denom_sq_eq` and `fermatDenom_sq_eq` establish the signed identity $(b_n^2 - a_n^2)^2 = c_n^4 + 8sNc_n^2 - 16N^2(r^2 - s^2)$, and `abs_fermatStep_c` establishes $|c_{n+1}| = (c_n^4 + 16N^2(r^2 - s^2)) / (2 |d_n| |c_n|)$.

3. **Single-step $2$-adic valuation argument in Case 1 (Proof of Theorem 3.3, `main.tex`, lines 485–503)**
   - **Note**: In Case 1 of the proof of Theorem 3.3 (where $|c_n| = u/v$ in lowest terms has $u$ even), the argument writes $N = 2^\ell \tilde{N}$ with $\ell \ge 1$ ($N$ even) and assigns the same $2$-adic valuation exponent $2m$ to both $d_n^2$ and $c_n^4 + 16N^2(r^2 - s^2)$. Neither property holds at an arbitrary single step when $u$ is even: $N$ can be odd, and $v_2(d_n^2)$ can differ from $v_2(c_n^4 + 16N^2(r^2 - s^2))$ (with $|c_{n+1}| = |c_n|$ when the next step hits a fixed-point torsion relation).
   - **Counterexample (`Errata.lean`)**: `errata_fer2_case1_odd_N_and_valuation_gap` provides two witnesses:
     - For $\theta$ with $(r, s) = (8, -1)$ and $N = 1$ (squarefree, odd), $(4, 4, 6)$ is a rational $\theta$-triangle with even numerator $6$ while $N = 1$ is odd.
     - For $\theta$ with $(r, s) = (16, 11)$ and $N = 1$ (squarefree), $T_0 = (8, 4, 6)$ is a rational $\theta$-triangle with $b_0^2 - a_0^2 = -48 \neq 0$ and even numerator $6$, yet $v_2(d_0^2) = 8 \neq 7 = v_2(c_0^4 + 16N^2(r^2 - s^2))$ and $|c_1| = 6 = |c_0|$.
   - **Amended formulation (`FermatIteration.lean`)**: The statement of Theorem 3.3 under the all-$n$ non-degeneracy assumptions is proved via the elliptic-curve group law and Mazur's torsion constraint (`fermatSeq_not_isOfFinAddOrder`, `fermatSeq_abs_c_pairwise_ne`, `infinite_thetaTriangles_of_fermatSeq`, which transitively depend on `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` via `exists_torsion_addEquiv_zmod_two_prod`). Meanwhile, the single-step $2$-adic valuation decrease in Case 2 ($v_2(|c_n|) \le 0$, `padicValRat_two_fermatStep_c`) and classical Fermat's algorithm for $\theta = \pi/2$ (`infinite_setOf_isRationalRightTriangle`, Theorem 3.1) are proved directly by $2$-adic valuation strictly under standard Lean axioms.

4. **Tangent slope display (Proof of Theorem 4.1, `main.tex`, line 573)**
   - **Note**: The displayed formula for the tangent slope at $(x_0, y_0)$ prints $(3x_0^4 + 4sNx_0^2 - 4N^2(r^2 - s^2)) / (2y_0)$ instead of the Weierstrass tangent slope $(3x_0^2 + 4sNx_0 - (r^2 - s^2)N^2) / (2y_0)$ from Section 2 (line 283).
   - **Amended formulation (`FermatTransform.lean`)**: `two_nsmul_psi_coords` and `psi_fermatStep` verify that the Weierstrass tangent slope $(3x_0^2 + 4sNx_0 - (r^2 - s^2)N^2) / (2y_0)$ simplifies to $(2a_0 + c_0) / 2$ and yields $[2](x_0, y_0) = (x_1, -y_1)$.

5. **Sign and exponent in triple addition (Equation (9) and Theorem 4.2, `main.tex`, lines 601–625)**
   - **Note**: Equation (9) prints $+ t_0 t_1$ instead of $- t_0 t_1$ in $T = 4r^2 N^2 - t_0 t_1 + a_0 a_1(t_0 + t_1 - 4sN)$, and Theorem 4.2 prints $(t_0 - t_1)^2$ instead of $(t_0 - t_1)^4$ in the second term of the numerator of $c_2$. In addition, well-definedness requires $a_0 \neq a_1$, $t_0 \neq t_1$, and $T \neq 0$ (which fail if $(a_1, b_1, c_1)$ is obtained from $(a_0, b_0, c_0)$ by swapping $a_0$ and $b_0$ or negating $c_0$).
   - **Counterexample (`Errata.lean`)**: `errata_t5_fer6_printed_formula` verifies on $\theta = \pi/3$, $N = 6$, $T_0 = (3, 8, 7)$, and $T_1 = (55/14, 336/55, 4129/770)$ that the printed formula fails the defining $\theta$-triple equations, whereas `thetaTripleAdd` produces a valid distinct rational $(\pi/3)$-triple.
   - **Amended formulation (`TripleAddition.lean`)**: `thetaTripleT` and `thetaTripleAdd` establish the corrected formulas and agreement with $\phi(\psi(T_0) + \psi(T_1))$ (`thetaTripleAdd_eq_phi`), and `thetaTriangleAdd_nondegenerate` proves automatic non-degeneracy for any two positive rational $\theta$-triangles not equal up to swapping the first two legs.

## Source & Attribution

- **Title**: *The $\theta$-congruent numbers elliptic curves via a Fermat-type theorem*
- **Author(s)**: Sajad Salami, Arman Shamsi Zargar
- **Copyright**: Copyright © 2020 Sajad Salami, Arman Shamsi Zargar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13451v1 (`arXiv:2012.13451v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`): all definitions, birational correspondences (`phi`, `psi`), single-step Fermat transformation (Theorem 3.2, Corollary 3.4), duplication correspondence (Theorem 4.1), single-step $2$-adic valuation decrease (`padicValRat_two_fermatStep_c`), classical Fermat's algorithm for $\theta = \pi/2$ (`classicalFermatStep_isRationalRightTriangle`, `infinite_setOf_isRationalRightTriangle`, Theorem 3.1), triple addition (Theorem 4.2), explicit torsion constructions (Table 1), Theorem 2.2(1) (`isThetaCongruent_iff_exists_order_gt_two`), and all source-discrepancy counterexamples in `Errata.lean`.
- **`PaperLib` megatheorem**: `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (`PaperLib/AlgebraicGeometry/AbelianVariety/MazurTorsion.lean`, Mazur's 1977 rational torsion theorem, Theorem 2.1). It is invoked in `exists_torsion_addEquiv_zmod_two_prod` (`EllipticCurve.lean`) and transitively used by:
  - the general-$\theta$ iterated Fermat infinitude theorems (`fermatSeq_not_isOfFinAddOrder`, `fermatSeq_abs_c_pairwise_ne`, `infinite_thetaTriangles_of_fermatSeq` in `FermatIteration.lean`, Theorem 3.3);
  - the full rational torsion classification (Theorem 2.3 in `FujiwaraTorsionExplicit.lean` and `FujiwaraTorsionConverse.lean`);
  - the positive-rank characterization for squarefree $N \nmid 6$ (Theorem 2.2(2) in `FujiwaraRank.lean`).

## Scope & Module Overview

All modules live under [`Papers/arxiv_2012_13451/`](Papers/arxiv_2012_13451/) inside `namespace Papers.arxiv_2012_13451`.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2012_13451/Basic.lean) | Section 1, Equation (1), Remark 2.4 | `IsRationalRightTriangle`, `IsCongruentNumber`, `RationalCosineAngle`, `realAngleEquiv`, `IsThetaTriple`, `IsThetaTriangle`, `IsThetaCongruent`, `ThetaTriple`, `isThetaTriangle_area_iff`, `isThetaCongruent_piDivTwo_iff`, `isThetaTriple_eq_abs_legs_iff`, `exists_isThetaTriangle_equilateral_iff` |
| [`EllipticCurve.lean`](Papers/arxiv_2012_13451/EllipticCurve.lean) | Section 2, Theorem 2.1 | `thetaCurve`, `thetaCurve_Δ`, `isElliptic_thetaCurve`, `thetaCurve_equation_factored_iff`, `thetaCurve_add_of_X_ne`, `thetaCurve_add_self_of_Y_ne`, `thetaCurveScaleAddEquiv`, `ptZero`, `ptNeg`, `ptPos`, `two_nsmul_eq_zero_iff`, `twoTorsionAddEquiv`, `exists_torsion_addEquiv_zmod_two_prod`, `thetaCurve_mordellWeil_addEquiv`, `exists_not_isOfFinAddOrder_iff_finrank_pos` |
| [`Correspondence.lean`](Papers/arxiv_2012_13451/Correspondence.lean) | Section 2, Equations (2)–(3) | `NonTwoTorsionPoint`, `nonTwoTorsionPoint_iff_some_y_ne_zero`, `phi`, `psi`, `psi_alt_simplified`, `nonTwoTorsionEquivThetaTriple`, `psi_pos_of_isThetaTriangle`, `psi_neg_triple`, `phi_neg` |
| [`FermatTransform.lean`](Papers/arxiv_2012_13451/FermatTransform.lean) | Sections 3–4, Equations (4)–(6), Theorem 3.2, Corollary 3.4, Theorem 4.1 | `fermatDenom`, `fermatDenom_sq_eq`, `fermatStepRaw`, `fermatStepRaw_eq_simplified`, `fermatStepRaw_isThetaTriple`, `fermatStepRaw_ne_self_iff`, `fermatStepRaw_eq_legs_iff`, `fermatStep`, `two_nsmul_psi_coords`, `psi_fermatStep`, `two_nsmul_psi_xCoord_and_squares`, `fermatStep_thetaTriplePiDivThreeSix` |
| [`FermatIteration.lean`](Papers/arxiv_2012_13451/FermatIteration.lean) | Section 3, Equations (7)–(8), Theorems 3.1 & 3.3 | `abs_fermatStep_c`, `fermatSeq_abs_c_succ`, `fermatSeq_point_eq`, `fermatSeq_not_isOfFinAddOrder`, `fermatSeq_abs_c_pairwise_ne`, `infinite_thetaTriangles_of_fermatSeq`, `padicValRat_two_fermatStep_c`, `classicalFermatRaw`, `classicalFermatStep`, `classicalFermatRaw_eq_real_sqrt`, `classicalFermatStep_isRationalRightTriangle`, `infinite_setOf_isRationalRightTriangle` |
| [`TripleAddition.lean`](Papers/arxiv_2012_13451/TripleAddition.lean) | Section 4, Equation (9), Theorem 4.2 | `thetaTripleT`, `add_psi_coords`, `thetaTripleAdd`, `thetaTripleAdd_eq_phi`, `psi_thetaTripleAdd`, `thetaTripleAdd_ne_left`, `thetaTripleAdd_ne_right`, `thetaTriangleAdd_nondegenerate`, `nondegenerate_thetaTriplePiDivThreeSix_fermatStep` |
| [`FujiwaraTorsionExplicit.lean`](Papers/arxiv_2012_13451/FujiwaraTorsionExplicit.lean) | Sections 2 & 5, Theorem 2.3, Table 1 | `IsFujiwaraCase1i`–`IsFujiwaraCase3ii`, `fujiwaraCase1i_triple_and_torsion`–`fujiwaraCase3ii_triple_and_torsion`, `isFujiwaraCase1_torsion_addEquiv`, `isFujiwaraCase2_torsion_addEquiv`, `isFujiwaraCase3_torsion_addEquiv` |
| [`FujiwaraTorsionConverse.lean`](Papers/arxiv_2012_13451/FujiwaraTorsionConverse.lean) | Sections 2 & 5, Theorem 2.3 | `torsion_addEquiv_zmod_two_four_imp`, `torsion_addEquiv_zmod_two_eight_imp`, `torsion_addEquiv_zmod_two_six_imp`, `torsion_addEquiv_zmod_two_eight_iff`, `torsion_addEquiv_zmod_two_six_iff`, `torsion_addEquiv_zmod_two_four_iff`, `torsion_addEquiv_zmod_two_two_iff`, `fujiwara_torsion_classification` |
| [`FujiwaraRank.lean`](Papers/arxiv_2012_13451/FujiwaraRank.lean) | Sections 2 & 5, Theorem 2.2 | `isThetaCongruent_iff_exists_nonTwoTorsion`, `isThetaCongruent_iff_exists_order_gt_two`, `not_dvd_six_torsion_addEquiv_zmod_two_two`, `not_dvd_six_fermat_conditions`, `not_dvd_six_nonTwoTorsion_not_isOfFinAddOrder`, `isThetaCongruent_iff_finrank_pos`, `finrank_pos_thetaCurve_piDivThree_ten`, `finrank_pos_thetaCurve_piDivTwo_five` |
| [`Errata.lean`](Papers/arxiv_2012_13451/Errata.lean) | Source-discrepancy counterexamples | `errata_crite_piDivThree_one`, `errata_eq4a_sign_piDivThree_six`, `errata_fer2_case1_odd_N_and_valuation_gap`, `errata_t5_fer6_printed_formula` |
