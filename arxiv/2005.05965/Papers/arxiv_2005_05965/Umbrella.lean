module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Geng Sun,
   "Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
   Optimization with Noisy Data", arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

import Papers.arxiv_2005_05965.GlobalConvergence
import Papers.arxiv_2005_05965.NavigationAndTestProblems
import Papers.arxiv_2005_05965.PenaltyAndFlow
import Papers.arxiv_2005_05965.PtctrAlgorithm
import Papers.arxiv_2005_05965.SVDAndBFGS

/-!
# Continuation Method with the Trusty Time-stepping Scheme (`arXiv:2005.05965v3`)

Aggregate module importing the Lean 4 formalization of Xin-long Luo, Jia-hui Lv, and
Geng Sun, *Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
Optimization with Noisy Data* (`arXiv:2005.05965v3`, `ptctr_bold.tex`).

## Included modules

- `Papers.arxiv_2005_05965.PenaltyAndFlow`: Section 1 (Eqs. (1)–(7), `ptctr_bold.tex:157-254`),
  Section 2.1 (Eqs. (8)–(17), Remarks 1–2, `ptctr_bold.tex:299-395`), and Section 4.1
  (Eqs. (80)–(81), `ptctr_bold.tex:1248-1256`).
- `Papers.arxiv_2005_05965.SVDAndBFGS`: Section 2.2 (Eqs. (23)–(27), `ptctr_bold.tex:449-494`),
  Section 2.4 (Eqs. (31)–(38), `ptctr_bold.tex:543-618`), and Section 2.5 (Eqs. (39)–(40),
  `ptctr_bold.tex:621-669`).
- `Papers.arxiv_2005_05965.NavigationAndTestProblems`: Section 4.2 visual-inertial navigation
  localization (Eqs. (82)–(93), Figure 3, `ptctr_bold.tex:1367-1711`) and Appendix A
  (Examples 1–10, `ptctr_bold.tex:1740-1856`).
- `Papers.arxiv_2005_05965.PtctrAlgorithm`: Section 2.3 (Eqs. (28)–(30), `ptctr_bold.tex:497-538`),
  Algorithm 1 (`ALGPTCTR`, `ptctr_bold.tex:678-761`), and Section 3 Lemma 1 (`LBSOAM`,
  Eqs. (41)–(52), `ptctr_bold.tex:776-908`).
- `Papers.arxiv_2005_05965.GlobalConvergence`: Section 3 Lemma 2 (`DTBOUND`, Eqs. (53)–(68),
  `ptctr_bold.tex:919-1065`) and Theorem 1 (unlabeled in `ptctr_bold.tex:1075-1085`,
  global first-order convergence `liminf_{k → ∞} ‖p_{g_k}‖ = 0`, Eqs. (69)–(79)).

## Axiom profile

All declarations in `Papers.arxiv_2005_05965` are proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no external axioms, and no
open-conjecture hypotheses.

## Formalization notes

See `README.md` (`## Formalization Notes`) for documentation of five
statement clarifications, explicit regularity guards, and algorithmic conventions for
`arXiv:2005.05965v3`, including compiling counterexamples for Eq. (6) and the Cholesky
Cauchy–Schwarz equality step after Eq. (40).
-/

public section

namespace Papers.arxiv_2005_05965

end Papers.arxiv_2005_05965
