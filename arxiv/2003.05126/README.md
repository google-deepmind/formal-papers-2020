# A Variability Measure for Estimates of Parameters in Interval Data Fitting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Sergey P. Shary, *"A variability measure for estimates of parameters in interval data fitting"*,
`arXiv:2003.05126v1`.

## Source & Attribution

- **Title**: *A variability measure for estimates of parameters in interval data fitting*
- **Author(s)**: Sergey P. Shary
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2003.05126 (`arXiv:2003.05126v1`); arXiv math.NA (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Notes

This formalization covers the mathematical definitions, propositions, derivations, and analytical
examples of `arXiv:2003.05126v1` (Sections 2–5, `SShary-VariabilityMeasure.tex`) under standard
Lean axioms, built directly on `Mathlib`'s `NonemptyInterval ℝ`, `Matrix`, and
`EuclideanSpace ℝ n`. Note that `SShary-VariabilityMeasure.tex` contains zero theorem-like
environments and states its analytical results via numbered equations (`Eq. (1)`–`Eq. (30)`),
Irene Sharaya's boundedness criterion (`SShary-VariabilityMeasure.tex:345-348`), and prose
derivations and examples:

- **Section 2 (Maximum compatibility method, tolerable solution set, and variability measures,
  `SShary-VariabilityMeasure.tex:180-487`)**:
  Formalizes the united solution set $\varXi_{\mathrm{uni}}(\mathbf{A}, \mathbf{b})$
  (`InteLAS1`/`Eq. (3)`, `SShary-VariabilityMeasure.tex:210-240`), the tolerable solution set
  $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$ (`InteLAS2`/`Eq. (4)`,
  `SShary-VariabilityMeasure.tex:227-249`), the recognizing functional
  $\mathrm{Tol}(x, \mathbf{A}, \mathbf{b})$ (`TolAbExpr`/`Eq. (5)`,
  `SShary-VariabilityMeasure.tex:298-318`), the rectangular smallest singular value
  $\sigma_{\min}(A)$ (indexed at $\min(m, n) - 1$) and spectral condition number
  $\mathrm{cond}_2(A) = \sigma_{\max}(A)/\sigma_{\min}(A)$ (with transpose invariance), the
  representative right-hand side vector $\hat{\mathbf{b}}$ (`hatbFormula`/`Eq. (7)`,
  `SShary-VariabilityMeasure.tex:395-398`), and the variability measures $\mathrm{IVE}$
  (`IVE`/`Eq. (6)`, `SShary-VariabilityMeasure.tex:367-372`) and $\mathrm{RVE}$ (`RVE`/`Eq. (8)`,
  `SShary-VariabilityMeasure.tex:429-439`) together with their extended-real (`WithTop ℝ`)
  carriers `minSpectralCond2Ext`, `iveExt`, and `rveExt` capturing $+\infty$ when all
  $A \in \mathbf{A}$ have $\sigma_{\min}(A) = 0$. Proves Irene Sharaya's boundedness criterion
  (`sharaya_boundedness_criterion`, `SShary-VariabilityMeasure.tex:345-348`), coercivity and
  attainment of global maximizers of $\mathrm{Tol}$ when no point columns are linearly dependent
  (`exists_isMaxTolPoint_of_not_hasLinearlyDependentPointColumns`), and a positive non-collapse
  witness (`ive_rve_pos_witness`).
- **Section 3 (Perturbation derivation and justification of IVE,
  `SShary-VariabilityMeasure.tex:491-832`)**:
  Formalizes the relative perturbation inequality
  $\|\Delta x\|_2 / \|x\|_2 \le \mathrm{cond}_2(A) \cdot \|\Delta b\|_2 / \|b\|_2$
  (`CondIneq`/`Eq. (9)`, `SShary-VariabilityMeasure.tex:517-559`) for full-column-rank
  rectangular matrices ($n \le m$) and proves its sharpness along extreme right singular vectors
  (`rect_perturbation_rel_bound`, `rect_perturbation_rel_bound_sharp`, valid for all $n \ge 1$).
  Proves the point-matrix intermediate bound (`point_matrix_intermediate_bound`,
  `IntermEst`/`Eq. (11)`, `SShary-VariabilityMeasure.tex:604-608`), uniform right-hand side
  expansion and contraction identities (`tol_expandRhs`, `maxTol_expandRhs`,
  `maxTol_contractRhs_eq_zero`, `ContractRHS`/`Eq. (14)`, `TolEvol`/`Eq. (15)`,
  `MaxTolEvol`/`Eq. (16)`, `SShary-VariabilityMeasure.tex:642-687`), empty interior of the
  tolerable solution set at the zero maximum tolerance level under a non-zero-row guard
  (`interior_tolerableSolutionSet_contractRhs_eq_empty`,
  `SShary-VariabilityMeasure.tex:689-697`, with zero-row counterexample
  `interior_contractRhs_zero_row_counterexample`), $\ell_\infty$/$\ell_2$ norm equivalences
  (`EquivIneqs`/`Eq. (17)`, `SShary-VariabilityMeasure.tex:729-732`), the general rectangular
  ($n \le m$) point-matrix enclosure bound (`point_matrix_rect_enclosure_bound_of_eq_rad`, with
  dimensional factor $\sqrt{m}$ from $\|\Delta b\|_2 \le \sqrt{m}\|\Delta b\|_\infty$ on
  $\Delta b \in \mathbb{R}^m$), its square-case $\mathrm{IVE}$ corollary
  (`point_matrix_ive_bound_of_eq_rad`, when $m = n$, `PointEstim`/`Eq. (18)`,
  `SShary-VariabilityMeasure.tex:734-739`, with tall-system counterexample
  `point_matrix_sqrt_n_bound_counterexample`), and the intersection representation
  (`tolerableSolutionSet_eq_iInter`, `IxSSRepres`/`Eq. (19)`,
  `SShary-VariabilityMeasure.tex:756-760`).
- **Sections 4–5 (Analytical examples, test systems, and discussion,
  `SShary-VariabilityMeasure.tex:836-1315`)**:
  Formalizes all four test systems: (1) the unstable $2 \times 2$ interval system
  (`UnstableISys`/`Eq. (23)`, `SShary-VariabilityMeasure.tex:842-885`) whose tolerable solution set
  is the segment joining $(0, -1)$ and $(1, 0)$ of diameter $\sqrt{2}$ while $\max \mathrm{Tol} = 0$,
  $\mathrm{IVE} = 0$, and `iveExt = 0`, and whose tolerable solution set becomes empty under
  arbitrarily small endpoint shifts; (2) the overdetermined $3 \times 2$ interval system
  (`2LinFunc`/`Eq. (24)`, `1stSampleISys`/`Eq. (25)`, `Rank1Matr`/`Eq. (26)`,
  `SShary-VariabilityMeasure.tex:889-1008`) containing a rank-1 matrix with unbounded united
  solution set (`sample1_unitedSolutionSet_unbounded`) yet nonempty bounded tolerable solution set;
  (3) the underdetermined $2 \times 3$ transposed system (`3vLinFun`/`Eq. (27)`,
  `2ndSampleISys`/`Eq. (28)`, `SShary-VariabilityMeasure.tex:1012-1100`) sharing `minSpectralCond2`
  and `minSpectralCond2Ext` with `sample1A` (`sample2_minSpectralCond2_eq`,
  `sample2_minSpectralCond2Ext_eq`), having unbounded united solution set
  (`sample2_unitedSolutionSet_unbounded`) yet nonempty bounded tolerable solution set; and (4) the
  Neumaier $n \times n$ test matrix family (`NeumNelSys`/`Eq. (29)`,
  `SShary-VariabilityMeasure.tex:1104-1187`), proving both the elementary singular ($0 \le \theta
  \le 2$) and strict diagonal-dominance ($\theta > 2(n-1)$) regimes and the exact sharp
  regularity criterion (`neumaierMatrix_regular_iff`: $\theta > n$ for even $n$ and
  $\theta > \sqrt{n^2 - 1}$ for odd $n$ when $n \ge 1$ and $\theta \ge 0$,
  `SShary-VariabilityMeasure.tex:1171-1175`). Also proves global concavity of $\mathrm{Tol}$
  (`tol_concave`, Section 5, `SShary-VariabilityMeasure.tex:1232-1233`). External numerical
  optimization software cited in Section 4 (`tolsolvty2.m`, simulated annealing) is outside the
  scope of formal analytical theorem statements.

## Formalization Notes

- **Non-zero-row guard for empty interior at $\max\,\mathrm{Tol} = 0$ (Section 3.2,
  `SShary-VariabilityMeasure.tex:689-697`)**:
  Section 3.2 states that when $\max_{x \in \mathbb{R}^n} \mathrm{Tol}(x, A, \mathbf{b}) = 0$, the
  tolerable solution set $\varXi_{\mathrm{tol}}(A, \mathbf{b})$ has empty interior. This fails if
  $A$ has an all-zero row: for the full-column-rank matrix $A = (1, 0)^\top$ and
  $\mathbf{b} = ([-1, 1], [0, 0])^\top$, $\max_x \mathrm{Tol}(x, A, \mathbf{b}) = 0$ while
  $\varXi_{\mathrm{tol}}(A, \mathbf{b}) = [-1, 1]$ has nonempty interior. This counterexample is
  formalized in `interior_contractRhs_zero_row_counterexample`, and theorem
  `interior_tolerableSolutionSet_contractRhs_eq_empty` includes the sharp hypothesis
  `hrow : ∀ i : m, ∃ j : n, A i j ≠ 0`.
- **Dimensional factor $\sqrt{m}$ vs. $\sqrt{n}$ and exactness hypotheses in `Eq. (18)` (`PointEstim`,
  Section 3.2, `SShary-VariabilityMeasure.tex:728-739`)**:
  Section 3.2 writes `Eq. (18)` (`PointEstim`) heuristically ($\lessapprox$) for $m \ge n$ with
  factor $\sqrt{n}$, obtained by applying `Eq. (17)` (`EquivIneqs`,
  $\|y\|_2 \le \sqrt{n}\|y\|_\infty$ in $\mathbb{R}^n$) to $\Delta b \in \mathbb{R}^m$, where the
  sharp bound is $\sqrt{m}$. For instance, for the tall $4 \times 1$ system $A = (1, 1, 1, 1)^\top$
  and $\mathbf{b} = ([9, 11], [9, 11], [9, 11], [9, 11])^\top$, $\mathrm{cond}_2(A) = 1$,
  $\max_x \mathrm{Tol} = 1$ at $\hat{x} = (10)$, $\hat{\mathbf{b}} = (10, 10, 10, 10)^\top$, and
  $x' = (11) \in \varXi_{\mathrm{tol}}(A, \mathbf{b})$ has $\|x' - \hat{x}\|_2 = 1 > 1/2 =
  \mathrm{IVE}(A, \mathbf{b})$ while satisfying the $\sqrt{m}$ bound ($1 \le \sqrt{4}/2 = 1$).
  This counterexample is formalized in `point_matrix_sqrt_n_bound_counterexample`; theorem
  `point_matrix_rect_enclosure_bound_of_eq_rad` proves the exact $\le$ inequality with factor
  $\sqrt{m}$ for all $n \le m$ under the explicit hypotheses of equal right-hand side radii
  (`hrad`), exact midpoint matching (`hmid`), and $\|\hat{\mathbf{b}}\|_2 \le \|A\hat{x}\|_2$
  (`hrep_le`), and `point_matrix_ive_bound_of_eq_rad` specializes it to $\mathrm{IVE}$ in the square
  case $m = n$.
- **Minor typographical slips in Section 3.3 and Section 4**:
  In Section 3.3 (`SShary-VariabilityMeasure.tex:827`), the numerator of the last display writes
  $\|x' - x''\|_\infty$ for $\|x' - \hat{x}\|_\infty$. In Section 4 (Example 3, `3vLinFun`/`Eq. (27)`,
  `SShary-VariabilityMeasure.tex:1012-1015`), the display prints $b = x_1 a_1 + x_2 a_2 + x_2 a_3$
  where the last term is intended as $x_3 a_3$ (matching `2ndSampleISys`/`Eq. (28)`,
  `SShary-VariabilityMeasure.tex:1028-1042`), and the subsequent $\mathrm{IVE}$ calculation
  (`SShary-VariabilityMeasure.tex:1081-1084`) prints $\sqrt{2}$ in place of $\sqrt{3}$ ($n = 3$).
  The formalization uses the intended mathematical expressions throughout.

## Section-to-Module Map

| Source Section & Equations | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Sections 2.1–2.2 (`InteLAS1`/`Eq. (3)`–`RVE`/`Eq. (8)`, `SShary-VariabilityMeasure.tex:210-439`) | `Papers/arxiv_2003_05126/Defs.lean` | `MatrixMem`, `VecMem`, `unitedSolutionSet`, `tolerableSolutionSet`, `intervalModulus`, `intervalRowDot`, `tol`, `IsMaxTolPoint`, `maxTol`, `sigmaMax`, `sigmaMin`, `sigmaMin_transpose`, `spectralCond2`, `one_le_spectralCond2`, `HasFullRankMember`, `minSpectralCond2`, `minSpectralCond2_transpose`, `minSpectralCond2Ext`, `representativeRhs`, `euclideanNorm`, `ive`, `rve`, `iveExt`, `rveExt` |
| Sections 2.1, 3.3, 5 (`TolAbExpr`/`Eq. (5)`, `IxSSRepres`/`Eq. (19)`, `SShary-VariabilityMeasure.tex:298-348,756-760,1232-1233`) | `Papers/arxiv_2003_05126/TolerableSet.lean` | `tolerableSolutionSet_eq_iInter`, `mem_tolerableSolutionSet_iff_abs_sub_mid_add_rad`, `tolerableSolutionSet_convex`, `tolerableSolutionSet_isClosed`, `tol_nonneg_iff_mem_tolerableSolutionSet`, `tol_pos_implies_mem_interior`, `tol_continuous`, `tol_concave`, `sharaya_boundedness_criterion`, `exists_isMaxTolPoint_of_not_hasLinearlyDependentPointColumns` |
| Sections 3.1–3.3 (`CondIneq`/`Eq. (9)`–`PointEstim`/`Eq. (18)`, `SShary-VariabilityMeasure.tex:517-831`) | `Papers/arxiv_2003_05126/PerturbationBounds.lean` | `sigmaMin_mul_norm_le_norm_mulVec`, `norm_mulVec_le_sigmaMax_mul_norm`, `exists_unit_norm_apply_eq_sigmaMax`, `exists_unit_norm_apply_eq_sigmaMin`, `rect_perturbation_rel_bound`, `rect_perturbation_rel_bound_sharp`, `point_matrix_intermediate_bound`, `expandRhs`, `tol_expandRhs`, `maxTol_expandRhs`, `contractRhs`, `contractRhs_fst_eq`, `contractRhs_snd_eq`, `maxTol_contractRhs_eq_zero`, `mem_tolerableSolutionSet_contractRhs`, `interior_tolerableSolutionSet_contractRhs_eq_empty`, `interior_contractRhs_zero_row_counterexample`, `point_matrix_rect_enclosure_bound_of_eq_rad`, `point_matrix_ive_bound_of_eq_rad`, `point_matrix_sqrt_n_bound_counterexample`, `ive_rve_pos_witness`, `ive_eq_zero_of_tol_eq_zero`, `iveExt_eq_zero_of_tol_eq_zero`, `iveExt_nonneg_of_tol_nonneg`, `iveExt_neg_of_tol_neg` |
| Section 4 (`UnstableISys`/`Eq. (23)`–`NeumNelSys`/`Eq. (29)`, `SShary-VariabilityMeasure.tex:842-1187`) | `Papers/arxiv_2003_05126/Examples.lean` | `unstableSys_mem_tolerableSolutionSet_iff`, `unstableSys_diam_tolerableSolutionSet`, `unstableSys_isMaxTolPoint`, `unstableSys_hasFullRankMember`, `unstableSys_ive_eq_zero`, `unstableSys_iveExt_eq_zero`, `unstableSys_perturbation_lower_empty`, `unstableSys_perturbation_upper_empty`, `sample1Rank1Mat_mem`, `sample1WellCondMat_mem_and_injective`, `sample1_hasFullRankMember`, `sample1_tolerableSolutionSet_isBounded`, `sample1_unitedSolutionSet_unbounded`, `sample2_minSpectralCond2_eq`, `sample2_minSpectralCond2Ext_eq`, `sample2_tolerableSolutionSet_isBounded`, `sample2_unitedSolutionSet_unbounded`, `neumaierMatrix_contains_singular`, `neumaierMatrix_strict_diag_dom_injective`, `neumaierMatrix_regular_iff` |
