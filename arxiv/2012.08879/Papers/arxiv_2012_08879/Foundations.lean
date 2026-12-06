module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's-Type Urysohn Integral Operators, Fréchet Derivatives, and Taylor Expansions

Foundational definitions, kernel classes, Urysohn integral operators, Fréchet derivatives, and
generalized Taylor expansions for G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation
for the iterated Galerkin solution of Urysohn integral equations with Green's kernels"*
(`arXiv:2012.08879v1`):

1. **Ambient spaces and norms on `[0, 1]`**: the Banach space $L^\infty([0, 1])$ realized as
   `MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))`, supremum norms
   `Papers.«arxiv-2012.08879».supNormIcc` and `Papers.«arxiv-2012.08879».supNormSubIcc`, and
   $C^\alpha([0, 1])$ norm
   `Papers.«arxiv-2012.08879».cAlphaNorm`.
2. **Green's-function-type kernels of class $\mathscr{G}_4(r, 0)$**:
   `Papers.«arxiv-2012.08879».GreenKernel2D` for two-variable kernels on $[0, 1]^2$ smooth of order
   $r$ on the
   lower and upper triangles and continuous across $s = t$, and
   `Papers.«arxiv-2012.08879».GreenUrysohnKernel` for $\kappa(s, t, u)$ of class $\mathscr{G}_4(r,
   0)$.
3. **Urysohn integral operator, Fréchet derivatives, and Taylor expansions**:
   `Papers.«arxiv-2012.08879».urysohnOp`, `Papers.«arxiv-2012.08879».urysohnDeriv1` through
   `Papers.«arxiv-2012.08879».urysohnDeriv4`,
   generalized Taylor expansions `Papers.«arxiv-2012.08879».urysohnOp_taylor_second` and
   `Papers.«arxiv-2012.08879».urysohnOp_taylor_fourth` with explicit integral remainders
   $\mathcal{R}_2$ and
   $\mathcal{R}_4$.

## Main declarations

* `Papers.«arxiv-2012.08879».unitIcc`, `Papers.«arxiv-2012.08879».unitMeasure`,
  `Papers.«arxiv-2012.08879».LInfUnit`,
  `Papers.«arxiv-2012.08879».supNormIcc`, `Papers.«arxiv-2012.08879».supNormSubIcc`,
  `Papers.«arxiv-2012.08879».cAlphaNorm`.
* `Papers.«arxiv-2012.08879».lowerTri2`, `Papers.«arxiv-2012.08879».upperTri2`,
  `Papers.«arxiv-2012.08879».omegaDom`,
  `Papers.«arxiv-2012.08879».GreenKernel2D`, `Papers.«arxiv-2012.08879».GreenUrysohnKernel`.
* `Papers.«arxiv-2012.08879».urysohnOp`, `Papers.«arxiv-2012.08879».urysohnDeriv1`,
  `Papers.«arxiv-2012.08879».urysohnDeriv2`,
  `Papers.«arxiv-2012.08879».urysohnDeriv3`, `Papers.«arxiv-2012.08879».urysohnDeriv4`,
  `Papers.«arxiv-2012.08879».taylorRem2`, `Papers.«arxiv-2012.08879».taylorRem4`,
  `Papers.«arxiv-2012.08879».scalar_taylor_second`,
  `Papers.«arxiv-2012.08879».scalar_taylor_fourth`,
  `Papers.«arxiv-2012.08879».urysohnOp_taylor_second`,
  `Papers.«arxiv-2012.08879».urysohnOp_taylor_fourth`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 1 (`eq:1.1`, `eq:1.2`, `eq:Gal`, `eq:It_Gal`).
  * Section 2 (`subsection:2.1`, `eq:2.1`, `new_op`, `eq:2.5`, `eq:2.9`).
  * Section 3 (`eq:3.4`, generalized Taylor expansions in Propositions 3.1–3.2).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Unit Interval, Norms, and Triangular Domains -/

/-- The closed unit interval `[0, 1] ⊆ ℝ`. -/
def unitIcc : Set ℝ := Set.Icc (0 : ℝ) 1

lemma unitIcc_def : unitIcc = Set.Icc (0 : ℝ) 1 := rfl

/-- Lebesgue measure restricted to `[0, 1]`. -/
def unitMeasure : Measure ℝ := volume.restrict unitIcc

lemma unitMeasure_def : unitMeasure = volume.restrict unitIcc := rfl

/-- The ambient Banach space $L^\infty([0, 1])$ of real-valued essentially bounded measurable
functions on `[0, 1]`. -/
abbrev LInfUnit : Type := Lp ℝ ⊤ unitMeasure

/-- The supremum norm $\sup_{t \in [0, 1]} |x(t)|$ of a real-valued function on `[0, 1]`. -/
def supNormIcc (x : ℝ → ℝ) : ℝ := sSup ((fun t ↦ |x t|) '' unitIcc)

lemma supNormIcc_def (x : ℝ → ℝ) : supNormIcc x = sSup ((fun t ↦ |x t|) '' unitIcc) := rfl

/-- The supremum norm $\sup_{t \in [a, b]} |x(t)|$ on an interval `[a, b]`. -/
def supNormSubIcc (a b : ℝ) (x : ℝ → ℝ) : ℝ := sSup ((fun t ↦ |x t|) '' Set.Icc a b)

lemma supNormSubIcc_def (a b : ℝ) (x : ℝ → ℝ) :
    supNormSubIcc a b x = sSup ((fun t ↦ |x t|) '' Set.Icc a b) := rfl

/-- Nonnegativity of `supNormSubIcc`. -/
theorem supNormSubIcc_nonneg (a b : ℝ) (x : ℝ → ℝ) :
    0 ≤ supNormSubIcc a b x := by
  rw [supNormSubIcc_def]
  exact Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨t, _, rfl⟩; exact abs_nonneg _

/-- Nonnegativity of `supNormIcc`. -/
theorem supNormIcc_nonneg (x : ℝ → ℝ) : 0 ≤ supNormIcc x :=
  supNormSubIcc_nonneg 0 1 x

/-- Pointwise bound `|x t| ≤ supNormSubIcc a b x` for `t ∈ [a, b]` when `|x|` is bounded above on
`[a, b]`. -/
theorem abs_le_supNormSubIcc {a b t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddAbove ((fun s ↦ |x s|) '' Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    |x t| ≤ supNormSubIcc a b x :=
  le_csSup hbdd ⟨t, ht, rfl⟩

/-- Pointwise bound `|x t| ≤ supNormIcc x` for `t ∈ [0, 1]` when `|x|` is bounded above on `[0, 1]`.
-/
theorem abs_le_supNormIcc {t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddAbove ((fun s ↦ |x s|) '' unitIcc)) (ht : t ∈ unitIcc) :
    |x t| ≤ supNormIcc x :=
  le_csSup hbdd ⟨t, ht, rfl⟩

/-- Upper bound `supNormSubIcc a b x ≤ M` from a pointwise bound `∀ t ∈ [a, b], |x t| ≤ M`. -/
theorem supNormSubIcc_le {a b M : ℝ} {x : ℝ → ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ∈ Set.Icc a b, |x t| ≤ M) : supNormSubIcc a b x ≤ M :=
  Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hx t ht) hM

/-- Upper bound `supNormIcc x ≤ M` from a pointwise bound `∀ t ∈ [0, 1], |x t| ≤ M`. -/
theorem supNormIcc_le {M : ℝ} {x : ℝ → ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ∈ unitIcc, |x t| ≤ M) : supNormIcc x ≤ M :=
  supNormSubIcc_le hM hx

/-- A continuous function on `[a, b]` has bounded absolute values on `[a, b]`. -/
theorem bddAbove_abs_image_of_continuousOn {a b : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) :
    BddAbove ((fun t ↦ |x t|) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hx.abs).bddAbove

/-- The $C^\alpha([0, 1])$ norm $\max_{0 \le j \le \alpha} \|x^{(j)}\|_\infty$. -/
def cAlphaNorm (α : ℕ) (x : ℝ → ℝ) : ℝ :=
  (Finset.range (α + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero α))
    fun j ↦ supNormIcc (iteratedDerivWithin j x unitIcc)

lemma cAlphaNorm_def (α : ℕ) (x : ℝ → ℝ) :
    cAlphaNorm α x =
      (Finset.range (α + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero α))
        fun j ↦ supNormIcc (iteratedDerivWithin j x unitIcc) := rfl

/-- The lower triangle $\{(s, t) : 0 \le t \le s \le 1\} \subseteq \mathbb{R}^2$. -/
def lowerTri2 : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

lemma lowerTri2_def : lowerTri2 = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

/-- The upper triangle $\{(s, t) : 0 \le s \le t \le 1\} \subseteq \mathbb{R}^2$. -/
def upperTri2 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

lemma upperTri2_def : upperTri2 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := rfl

/-- The product domain $\Omega = [0, 1] \times [0, 1] \times \mathbb{R}$. -/
def omegaDom : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ unitIcc ∧ p.2.1 ∈ unitIcc}

lemma omegaDom_def : omegaDom = {p : ℝ × ℝ × ℝ | p.1 ∈ unitIcc ∧ p.2.1 ∈ unitIcc} := rfl

/-- The lower triangle `lowerTri2` is compact. -/
theorem isCompact_lowerTri2 : IsCompact lowerTri2 := by
  have hsub : lowerTri2 ⊆ unitIcc ×ˢ unitIcc := fun p hp ↦
    ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
  have hclosed : IsClosed lowerTri2 := by
    have : lowerTri2 = {p : ℝ × ℝ | 0 ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 ≤ p.1} ∩
        {p : ℝ × ℝ | p.1 ≤ 1}) := by
      ext p; simp [lowerTri2, Set.mem_inter_iff]
    rw [this]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The upper triangle `upperTri2` is compact. -/
theorem isCompact_upperTri2 : IsCompact upperTri2 := by
  have hsub : upperTri2 ⊆ unitIcc ×ˢ unitIcc := fun p hp ↦
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hclosed : IsClosed upperTri2 := by
    have : upperTri2 = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ p.2} ∩
        {p : ℝ × ℝ | p.2 ≤ 1}) := by
      ext p; simp [upperTri2, Set.mem_inter_iff]
    rw [this]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Interval integrability from a.e. measurability and a uniform bound on `uIcc a b`. -/
theorem intervalIntegrable_of_aestronglyMeasurable_bounded {f : ℝ → ℝ} {a b M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (uIoc a b)))
    (hbdd : ∀ t ∈ uIcc a b, |f t| ≤ M) :
    IntervalIntegrable f volume a b := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (uIoc a b) volume :=
    (intervalIntegrable_const (c := M) (μ := volume) (a := a) (b := b)).1.mono_set
      (by rfl) |> fun _ ↦ (intervalIntegrable_iff (f := fun _ : ℝ ↦ M) (μ := volume)
        (a := a) (b := b)).mp intervalIntegrable_const
  rw [intervalIntegrable_iff]
  refine hconst.mono' hf ?_
  filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]
  exact hbdd t (Set.uIoc_subset_uIcc ht)

/-- Interval integrability of a bounded measurable function on `[a, b]`. -/
theorem intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {a b M : ℝ}
    (hf : Measurable f) (hbdd : ∀ t ∈ uIcc a b, |f t| ≤ M) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_of_aestronglyMeasurable_bounded hf.aestronglyMeasurable hbdd

/-- Interval integrability of a continuous-on-`[0, 1]` function multiplied by a bounded measurable
function on any `[a, b] ⊆ [0, 1]`. -/
theorem intervalIntegrable_continuousOn_mul_bounded {F v : ℝ → ℝ} {a b Mv : ℝ}
    (ha : a ∈ unitIcc) (hb : b ∈ unitIcc)
    (hF : ContinuousOn F unitIcc) (hv : Measurable v) (hvb : ∀ t ∈ unitIcc, |v t| ≤ Mv) :
    IntervalIntegrable (fun t ↦ F t * v t) volume a b := by
  have hsub : uIcc a b ⊆ unitIcc := fun t ht ↦ by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
  obtain ⟨MF, hMF⟩ := (isCompact_Icc.image_of_continuousOn hF.abs).bddAbove
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  refine intervalIntegrable_of_aestronglyMeasurable_bounded (M := MF * Mv) ?_ fun t ht ↦ ?_
  · exact ((hF.aestronglyMeasurable measurableSet_Icc).mono_set
      (Set.uIoc_subset_uIcc.trans hsub)).mul hv.aestronglyMeasurable
  · rw [abs_mul]
    exact mul_le_mul (hMF ⟨t, hsub ht, rfl⟩) (hvb t (hsub ht)) (abs_nonneg _) hMF_nn

/-! ### 2. Green's-Function-Type Kernels (Section 2.1, Class $\mathscr{G}_4(r, 0)$) -/

/-- A two-variable kernel $k : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ on $[0, 1]^2$ is of
Green's-function type of order `r` if it is jointly continuous on $[0, 1]^2$ and admits two $C^r$
extensions $k_1, k_2$ on the lower and upper triangles $\{(s, t) : 0 \le t \le s \le 1\}$ and
$\{(s, t) : 0 \le s \le t \le 1\}$ agreeing with $k$ on those triangles. -/
structure GreenKernel2D (r : ℕ) where
  /-- Kernel value $k(s, t)$. -/
  toFun : ℝ → ℝ → ℝ
  /-- Smooth lower-triangle branch $k_1$ on $0 \le t \le s \le 1$. -/
  lower : ℝ → ℝ → ℝ
  /-- Smooth upper-triangle branch $k_2$ on $0 \le s \le t \le 1$. -/
  upper : ℝ → ℝ → ℝ
  /-- Continuity of $k$ on $[0, 1]^2$. -/
  continuousOn_sq : ContinuousOn (fun p : ℝ × ℝ ↦ toFun p.1 p.2) (unitIcc ×ˢ unitIcc)
  /-- $C^r$ regularity of the lower branch $k_1$. -/
  contDiff_lower : ContDiff ℝ r (fun p : ℝ × ℝ ↦ lower p.1 p.2)
  /-- $C^r$ regularity of the upper branch $k_2$. -/
  contDiff_upper : ContDiff ℝ r (fun p : ℝ × ℝ ↦ upper p.1 p.2)
  /-- Agreement with $k_1$ on the lower triangle $0 \le t \le s \le 1$. -/
  eq_lower : ∀ ⦃s t : ℝ⦄, 0 ≤ t → t ≤ s → s ≤ 1 → toFun s t = lower s t
  /-- Agreement with $k_2$ on the upper triangle $0 \le s \le t \le 1$. -/
  eq_upper : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 → toFun s t = upper s t

namespace GreenKernel2D

/-- Diagonal agreement $k_1(s, s) = k_2(s, s)$ for $s \in [0, 1]$. -/
theorem lower_diag_eq_upper_diag {r : ℕ} (K : GreenKernel2D r) {s : ℝ} (hs : s ∈ unitIcc) :
    K.lower s s = K.upper s s := by
  rw [← K.eq_lower hs.1 le_rfl hs.2, K.eq_upper hs.1 le_rfl hs.2]

/-- Slice continuity of $t \mapsto k(s, t)$ on $[0, 1]$ for fixed $s \in [0, 1]$. -/
theorem continuousOn_slice_right {r : ℕ} (K : GreenKernel2D r) {s : ℝ} (hs : s ∈ unitIcc) :
    ContinuousOn (fun t ↦ K.toFun s t) unitIcc :=
  K.continuousOn_sq.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ ht ↦ ⟨hs, ht⟩

/-- Slice $C^r$ smoothness of $t \mapsto k(s, t)$ on any subinterval $[a, b] \subseteq [0, s]$. -/
theorem contDiffOn_slice_left_of_le {r : ℕ} (K : GreenKernel2D r) {s a b : ℝ}
    (hs : s ∈ unitIcc) (ha : 0 ≤ a) (hbs : b ≤ s) :
    ContDiffOn ℝ r (fun t ↦ K.toFun s t) (Set.Icc a b) := by
  have h1 : ContDiff ℝ r (fun t ↦ K.lower s t) :=
    K.contDiff_lower.comp (contDiff_const.prodMk contDiff_id)
  refine h1.contDiffOn.congr fun t ht ↦ ?_
  exact K.eq_lower (ha.trans ht.1) (ht.2.trans hbs) hs.2

/-- Slice $C^r$ smoothness of $t \mapsto k(s, t)$ on any subinterval $[a, b] \subseteq [s, 1]$. -/
theorem contDiffOn_slice_right_of_le {r : ℕ} (K : GreenKernel2D r) {s a b : ℝ}
    (hs : s ∈ unitIcc) (hsa : s ≤ a) (hb : b ≤ 1) :
    ContDiffOn ℝ r (fun t ↦ K.toFun s t) (Set.Icc a b) := by
  have h2 : ContDiff ℝ r (fun t ↦ K.upper s t) :=
    K.contDiff_upper.comp (contDiff_const.prodMk contDiff_id)
  refine h2.contDiffOn.congr fun t ht ↦ ?_
  exact K.eq_upper hs.1 (hsa.trans ht.1) (ht.2.trans hb)

/-- Bound constant $C_4(K) = \max\bigl(\sup_{\Omega_1} |\partial_s k_1|,
\sup_{\Omega_2} |\partial_s k_2|\bigr)$ for the first $s$-partial derivative. -/
def derivSBound {r : ℕ} (K : GreenKernel2D r) : ℝ :=
  max (sSup ((fun p : ℝ × ℝ ↦ |deriv (fun s ↦ K.lower s p.2) p.1|) '' lowerTri2))
      (sSup ((fun p : ℝ × ℝ ↦ |deriv (fun s ↦ K.upper s p.2) p.1|) '' upperTri2))

lemma derivSBound_def {r : ℕ} (K : GreenKernel2D r) :
    K.derivSBound =
      max (sSup ((fun p : ℝ × ℝ ↦ |deriv (fun s ↦ K.lower s p.2) p.1|) '' lowerTri2))
          (sSup ((fun p : ℝ × ℝ ↦ |deriv (fun s ↦ K.upper s p.2) p.1|) '' upperTri2)) := rfl

/-- Nonnegativity of `derivSBound`. -/
theorem derivSBound_nonneg {r : ℕ} (K : GreenKernel2D r) : 0 ≤ K.derivSBound := by
  rw [derivSBound_def]
  exact le_max_of_le_left <| Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Continuity of the partial derivative $(s, t) \mapsto \partial_s k_1(s, t)$ when $r \ge 1$. -/
theorem continuous_deriv_lower {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ K.lower s p.2) p.1) := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ K.lower p.1 p.2) :=
    K.contDiff_lower.of_le (by exact_mod_cast hr)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ K.lower q.1 q.2) p (1, 0)) :=
    (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine hcont.congr fun p ↦ ?_
  have hf := (hcd.differentiable one_ne_zero p).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ K.lower s p.2)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ K.lower q.1 q.2) p (1, 0)) p.1 := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [Function.comp_def] using hf.comp_hasDerivAt p.1 hpair
  exact hcomp.deriv.symm

/-- Continuity of the partial derivative $(s, t) \mapsto \partial_s k_2(s, t)$ when $r \ge 1$. -/
theorem continuous_deriv_upper {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ K.upper s p.2) p.1) := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ K.upper p.1 p.2) :=
    K.contDiff_upper.of_le (by exact_mod_cast hr)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ K.upper q.1 q.2) p (1, 0)) :=
    (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine hcont.congr fun p ↦ ?_
  have hf := (hcd.differentiable one_ne_zero p).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ K.upper s p.2)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ K.upper q.1 q.2) p (1, 0)) p.1 := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [Function.comp_def] using hf.comp_hasDerivAt p.1 hpair
  exact hcomp.deriv.symm

/-- Pointwise bound on $|\partial_s k_1(s, t)|$ on `lowerTri2` by `derivSBound`. -/
theorem abs_deriv_lower_le {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    |deriv (fun σ ↦ K.lower σ t) s| ≤ K.derivSBound := by
  rw [derivSBound_def]
  refine le_max_of_le_left ?_
  have hbdd := (isCompact_lowerTri2.image_of_continuousOn
    (K.continuous_deriv_lower hr).abs.continuousOn).bddAbove
  exact le_csSup hbdd ⟨(s, t), ⟨ht, hts, hs⟩, rfl⟩

/-- Pointwise bound on $|\partial_s k_2(s, t)|$ on `upperTri2` by `derivSBound`. -/
theorem abs_deriv_upper_le {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |deriv (fun σ ↦ K.upper σ t) s| ≤ K.derivSBound := by
  rw [derivSBound_def]
  refine le_max_of_le_right ?_
  have hbdd := (isCompact_upperTri2.image_of_continuousOn
    (K.continuous_deriv_upper hr).abs.continuousOn).bddAbove
  exact le_csSup hbdd ⟨(s, t), ⟨hs, hst, ht⟩, rfl⟩

/-- Uniform supremum bound of $|k(s, t)|$ on $[0, 1]^2$. -/
def supBound {r : ℕ} (K : GreenKernel2D r) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |K.toFun p.1 p.2|) '' (unitIcc ×ˢ unitIcc))

lemma supBound_def {r : ℕ} (K : GreenKernel2D r) :
    K.supBound = sSup ((fun p : ℝ × ℝ ↦ |K.toFun p.1 p.2|) '' (unitIcc ×ˢ unitIcc)) := rfl

theorem supBound_nonneg {r : ℕ} (K : GreenKernel2D r) : 0 ≤ K.supBound := by
  rw [supBound_def]; exact Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

theorem abs_toFun_le_supBound {r : ℕ} (K : GreenKernel2D r) {s t : ℝ}
    (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) : |K.toFun s t| ≤ K.supBound := by
  rw [supBound_def]
  have hbdd := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    K.continuousOn_sq.abs).bddAbove
  exact le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩

end GreenKernel2D

/-- A Urysohn kernel $\kappa : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ of Green's
function class $\mathscr{G}_4(r, 0)$ (Section 2.1 of `arXiv:2012.08879v1`, following
Atkinson–Potra 1987). -/
structure GreenUrysohnKernel (r : ℕ) where
  /-- Kernel function $\kappa(s, t, u)$. -/
  κ : ℝ → ℝ → ℝ → ℝ
  /-- Lower-triangle $C^r$ branch $\kappa_1$ on $0 \le t \le s \le 1$. -/
  κ₁ : ℝ → ℝ → ℝ → ℝ
  /-- Upper-triangle $C^r$ branch $\kappa_2$ on $0 \le s \le t \le 1$. -/
  κ₂ : ℝ → ℝ → ℝ → ℝ
  /-- Lower-triangle $C^r$ branch $\ell_1$ of $\partial_u \kappa$ on $0 \le t \le s \le 1$. -/
  ℓ₁ : ℝ → ℝ → ℝ → ℝ
  /-- Upper-triangle $C^r$ branch $\ell_2$ of $\partial_u \kappa$ on $0 \le s \le t \le 1$. -/
  ℓ₂ : ℝ → ℝ → ℝ → ℝ
  /-- Lower-triangle $C^r$ branch $q_1$ of $\partial_u^2 \kappa$ on $0 \le t \le s \le 1$. -/
  q₁ : ℝ → ℝ → ℝ → ℝ
  /-- Upper-triangle $C^r$ branch $q_2$ of $\partial_u^2 \kappa$ on $0 \le s \le t \le 1$. -/
  q₂ : ℝ → ℝ → ℝ → ℝ
  /-- Four-times continuous differentiability in $u$ for every $(s, t) \in [0, 1]^2$. -/
  contDiff_u : ∀ ⦃s t : ℝ⦄, s ∈ unitIcc → t ∈ unitIcc → ContDiff ℝ 4 (fun u ↦ κ s t u)
  /-- Joint continuity of $\partial_u^i \kappa$ on $\Omega = [0, 1]^2 \times \mathbb{R}$ for
  $0 \le i \le 4$. -/
  continuousOn_du : ∀ i ≤ 4, ContinuousOn
    (fun p : ℝ × ℝ × ℝ ↦ iteratedDeriv i (fun u ↦ κ p.1 p.2.1 u) p.2.2) omegaDom
  /-- $C^r$ regularity of the triangular branches of $\kappa$, $\ell$, and $q$. -/
  contDiff_κ₁ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ κ₁ p.1 p.2.1 p.2.2)
  contDiff_κ₂ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ κ₂ p.1 p.2.1 p.2.2)
  contDiff_ℓ₁ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ ℓ₁ p.1 p.2.1 p.2.2)
  contDiff_ℓ₂ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ ℓ₂ p.1 p.2.1 p.2.2)
  contDiff_q₁ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ q₁ p.1 p.2.1 p.2.2)
  contDiff_q₂ : ContDiff ℝ r (fun p : ℝ × ℝ × ℝ ↦ q₂ p.1 p.2.1 p.2.2)
  /-- Triangular agreement for $\kappa$. -/
  κ_eq_κ₁ : ∀ ⦃s t u : ℝ⦄, 0 ≤ t → t ≤ s → s ≤ 1 → κ s t u = κ₁ s t u
  κ_eq_κ₂ : ∀ ⦃s t u : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 → κ s t u = κ₂ s t u
  /-- Triangular agreement for $\ell = \partial_u \kappa$. -/
  ℓ_eq_ℓ₁ : ∀ ⦃s t u : ℝ⦄, 0 ≤ t → t ≤ s → s ≤ 1 →
    iteratedDeriv 1 (fun v ↦ κ s t v) u = ℓ₁ s t u
  ℓ_eq_ℓ₂ : ∀ ⦃s t u : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 →
    iteratedDeriv 1 (fun v ↦ κ s t v) u = ℓ₂ s t u
  /-- Triangular agreement for $q = \partial_u^2 \kappa$. -/
  q_eq_q₁ : ∀ ⦃s t u : ℝ⦄, 0 ≤ t → t ≤ s → s ≤ 1 →
    iteratedDeriv 2 (fun v ↦ κ s t v) u = q₁ s t u
  q_eq_q₂ : ∀ ⦃s t u : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 →
    iteratedDeriv 2 (fun v ↦ κ s t v) u = q₂ s t u

namespace GreenUrysohnKernel

/-- The $i$-th partial derivative $\partial_u^i \kappa(s, t, u)$ with respect to $u$. -/
def du {r : ℕ} (K : GreenUrysohnKernel r) (i : ℕ) (s t u : ℝ) : ℝ :=
  iteratedDeriv i (fun v ↦ K.κ s t v) u

lemma du_def {r : ℕ} (K : GreenUrysohnKernel r) (i : ℕ) (s t u : ℝ) :
    K.du i s t u = iteratedDeriv i (fun v ↦ K.κ s t v) u := rfl

@[simp, grind =]
lemma du_zero {r : ℕ} (K : GreenUrysohnKernel r) (s t u : ℝ) :
    K.du 0 s t u = K.κ s t u := by simp [du]

/-- $\ell(s, t, u) = \frac{\partial \kappa}{\partial u}(s, t, u)$. -/
def ell {r : ℕ} (K : GreenUrysohnKernel r) (s t u : ℝ) : ℝ := K.du 1 s t u

lemma ell_def {r : ℕ} (K : GreenUrysohnKernel r) (s t u : ℝ) :
    K.ell s t u = iteratedDeriv 1 (fun v ↦ K.κ s t v) u := rfl

/-- $q(s, t, u) = \frac{\partial^2 \kappa}{\partial u^2}(s, t, u)$. -/
def q {r : ℕ} (K : GreenUrysohnKernel r) (s t u : ℝ) : ℝ := K.du 2 s t u

lemma q_def {r : ℕ} (K : GreenUrysohnKernel r) (s t u : ℝ) :
    K.q s t u = iteratedDeriv 2 (fun v ↦ K.κ s t v) u := rfl

/-- Diagonal agreement $q_1(s, s, u) = q_2(s, s, u)$ for $s \in [0, 1]$ and $u \in \mathbb{R}$. -/
theorem q₁_diag_eq_q₂_diag {r : ℕ} (K : GreenUrysohnKernel r) {s : ℝ} (hs : s ∈ unitIcc)
    (u : ℝ) : K.q₁ s s u = K.q₂ s s u := by
  rw [← K.q_eq_q₁ hs.1 le_rfl hs.2, K.q_eq_q₂ hs.1 le_rfl hs.2]

/-- The linearized kernel $\ell_*(s, t) = \partial_u \kappa(s, t, \phi(t))$ at a $C^r$ function
$\phi$ is a two-variable Green's kernel of order `r`. -/
def ellStar {r : ℕ} (K : GreenUrysohnKernel r) (phi : ℝ → ℝ) (hphi : ContDiff ℝ r phi) :
    GreenKernel2D r where
  toFun s t := K.ell s t (phi t)
  lower s t := K.ℓ₁ s t (phi t)
  upper s t := K.ℓ₂ s t (phi t)
  continuousOn_sq := by
    have h1 := K.continuousOn_du 1 (by omega)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk (hphi.continuous.comp continuous_snd))
    have h3 : ContinuousOn
        ((fun p : ℝ × ℝ × ℝ ↦ iteratedDeriv 1 (fun u ↦ K.κ p.1 p.2.1 u) p.2.2) ∘
          (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2))) (unitIcc ×ˢ unitIcc) :=
      h1.comp h2.continuousOn fun _ hp ↦ ⟨hp.1, hp.2⟩
    exact h3.congr fun _ _ ↦ rfl
  contDiff_lower :=
    K.contDiff_ℓ₁.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hphi.comp contDiff_snd)))
  contDiff_upper :=
    K.contDiff_ℓ₂.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hphi.comp contDiff_snd)))
  eq_lower _ _ ht hts hs := K.ℓ_eq_ℓ₁ ht hts hs
  eq_upper _ _ hs hst ht := K.ℓ_eq_ℓ₂ hs hst ht

/-- The quadratic kernel $q_*(s, t) = \partial_u^2 \kappa(s, t, \phi(t))$ at a $C^r$ function
$\phi$ is a two-variable Green's kernel of order `r`. -/
def qStar {r : ℕ} (K : GreenUrysohnKernel r) (phi : ℝ → ℝ) (hphi : ContDiff ℝ r phi) :
    GreenKernel2D r where
  toFun s t := K.q s t (phi t)
  lower s t := K.q₁ s t (phi t)
  upper s t := K.q₂ s t (phi t)
  continuousOn_sq := by
    have h1 := K.continuousOn_du 2 (by omega)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk (hphi.continuous.comp continuous_snd))
    have h3 : ContinuousOn
        ((fun p : ℝ × ℝ × ℝ ↦ iteratedDeriv 2 (fun u ↦ K.κ p.1 p.2.1 u) p.2.2) ∘
          (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2))) (unitIcc ×ˢ unitIcc) :=
      h1.comp h2.continuousOn fun _ hp ↦ ⟨hp.1, hp.2⟩
    exact h3.congr fun _ _ ↦ rfl
  contDiff_lower :=
    K.contDiff_q₁.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hphi.comp contDiff_snd)))
  contDiff_upper :=
    K.contDiff_q₂.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hphi.comp contDiff_snd)))
  eq_lower _ _ ht hts hs := K.q_eq_q₁ ht hts hs
  eq_upper _ _ hs hst ht := K.q_eq_q₂ hs hst ht

/-- The constant $C_3(R) = \max\bigl(\sup_{0 \le t \le s \le 1,\,|u| \le R} |\partial_s q_1|,
\sup_{0 \le s \le t \le 1,\,|u| \le R} |\partial_s q_2|\bigr)$ (Section 2.3). -/
def derivSQBound {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) : ℝ :=
  max (sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |deriv (fun s ↦ K.q₁ s p.1.2 p.2) p.1.1|) ''
        (lowerTri2 ×ˢ Set.Icc (-R) R)))
      (sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |deriv (fun s ↦ K.q₂ s p.1.2 p.2) p.1.1|) ''
        (upperTri2 ×ˢ Set.Icc (-R) R)))

lemma derivSQBound_def {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) :
    K.derivSQBound R =
      max (sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |deriv (fun s ↦ K.q₁ s p.1.2 p.2) p.1.1|) ''
            (lowerTri2 ×ˢ Set.Icc (-R) R)))
          (sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |deriv (fun s ↦ K.q₂ s p.1.2 p.2) p.1.1|) ''
            (upperTri2 ×ˢ Set.Icc (-R) R))) := rfl

/-- Nonnegativity of `derivSQBound`. -/
theorem derivSQBound_nonneg {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) :
    0 ≤ K.derivSQBound R := by
  rw [derivSQBound_def]
  exact le_max_of_le_left <| Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Continuity of $(s, t, u) \mapsto \partial_s q_1(s, t, u)$ when $r \ge 1$. -/
theorem continuous_deriv_q₁ {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun s ↦ K.q₁ s p.1.2 p.2) p.1.1) := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ K.q₁ p.1 p.2.1 p.2.2) :=
    K.contDiff_q₁.of_le (by exact_mod_cast hr)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₁ q.1 q.2.1 q.2.2) (p.1.1, p.1.2, p.2) (1, 0, 0)) :=
    ((hcd.continuous_fderiv one_ne_zero).comp hmap).clm_apply continuous_const
  refine hcont.congr fun p ↦ ?_
  have hf := (hcd.differentiable one_ne_zero (p.1.1, p.1.2, p.2)).hasFDerivAt
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.1.2, p.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1.1 :=
    (hasDerivAt_id p.1.1).prodMk
      ((hasDerivAt_const p.1.1 p.1.2).prodMk (hasDerivAt_const p.1.1 p.2))
  exact (hf.comp_hasDerivAt p.1.1 hpair).deriv.symm

/-- Continuity of $(s, t, u) \mapsto \partial_s q_2(s, t, u)$ when $r \ge 1$. -/
theorem continuous_deriv_q₂ {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun s ↦ K.q₂ s p.1.2 p.2) p.1.1) := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ K.q₂ p.1 p.2.1 p.2.2) :=
    K.contDiff_q₂.of_le (by exact_mod_cast hr)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₂ q.1 q.2.1 q.2.2) (p.1.1, p.1.2, p.2) (1, 0, 0)) :=
    ((hcd.continuous_fderiv one_ne_zero).comp hmap).clm_apply continuous_const
  refine hcont.congr fun p ↦ ?_
  have hf := (hcd.differentiable one_ne_zero (p.1.1, p.1.2, p.2)).hasFDerivAt
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.1.2, p.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1.1 :=
    (hasDerivAt_id p.1.1).prodMk
      ((hasDerivAt_const p.1.1 p.1.2).prodMk (hasDerivAt_const p.1.1 p.2))
  exact (hf.comp_hasDerivAt p.1.1 hpair).deriv.symm

/-- Pointwise bound $|\partial_s q_1(s, t, u)| \le C_3(R)$ for $0 \le t \le s \le 1$, $|u| \le R$.
-/
theorem abs_deriv_q₁_le {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r)
    {R s t u : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (hu : |u| ≤ R) :
    |deriv (fun σ ↦ K.q₁ σ t u) s| ≤ K.derivSQBound R := by
  rw [derivSQBound_def]
  refine le_max_of_le_left ?_
  have hcomp : IsCompact (lowerTri2 ×ˢ Set.Icc (-R) R) := isCompact_lowerTri2.prod isCompact_Icc
  have hbdd := (hcomp.image_of_continuousOn
    (K.continuous_deriv_q₁ hr).abs.continuousOn).bddAbove
  exact le_csSup hbdd ⟨((s, t), u), ⟨⟨ht, hts, hs⟩, abs_le.mp hu⟩, rfl⟩

/-- Pointwise bound $|\partial_s q_2(s, t, u)| \le C_3(R)$ for $0 \le s \le t \le 1$, $|u| \le R$.
-/
theorem abs_deriv_q₂_le {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r)
    {R s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hu : |u| ≤ R) :
    |deriv (fun σ ↦ K.q₂ σ t u) s| ≤ K.derivSQBound R := by
  rw [derivSQBound_def]
  refine le_max_of_le_right ?_
  have hcomp : IsCompact (upperTri2 ×ˢ Set.Icc (-R) R) := isCompact_upperTri2.prod isCompact_Icc
  have hbdd := (hcomp.image_of_continuousOn
    (K.continuous_deriv_q₂ hr).abs.continuousOn).bddAbove
  exact le_csSup hbdd ⟨((s, t), u), ⟨⟨hs, hst, ht⟩, abs_le.mp hu⟩, rfl⟩

/-- The constant $C_5(R) = \max_{0 \le i \le 4} \sup_{s, t \in [0, 1],\,|u| \le R}
|\partial_u^i \kappa(s, t, u)|$ (Section 3). -/
def duBound {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) : ℝ :=
  (Finset.range 5).sup' (Finset.nonempty_range_iff.mpr (by decide)) fun i ↦
    sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |K.du i p.1.1 p.1.2 p.2|) ''
      ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R))

lemma duBound_def {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) :
    K.duBound R =
      (Finset.range 5).sup' (Finset.nonempty_range_iff.mpr (by decide)) fun i ↦
        sSup ((fun p : (ℝ × ℝ) × ℝ ↦ |K.du i p.1.1 p.1.2 p.2|) ''
          ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R)) := rfl

/-- Nonnegativity of `duBound`. -/
theorem duBound_nonneg {r : ℕ} (K : GreenUrysohnKernel r) (R : ℝ) : 0 ≤ K.duBound R := by
  rw [duBound_def]
  refine le_trans ?_ (Finset.le_sup' (f := fun i ↦ sSup ((fun p : (ℝ × ℝ) × ℝ ↦
    |K.du i p.1.1 p.1.2 p.2|) '' ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R)))
    (Finset.mem_range.mpr (by decide : 0 < 5)))
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Pointwise bound `|K.du i s t u| ≤ K.duBound R` for `i ≤ 4`, `s, t ∈ [0, 1]`, `|u| ≤ R`. -/
theorem abs_du_le_duBound {r : ℕ} (K : GreenUrysohnKernel r) {i : ℕ} (hi : i ≤ 4)
    {R s t u : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) (hu : |u| ≤ R) :
    |K.du i s t u| ≤ K.duBound R := by
  rw [duBound_def]
  refine le_trans ?_ (Finset.le_sup' (f := fun j ↦ sSup ((fun p : (ℝ × ℝ) × ℝ ↦
    |K.du j p.1.1 p.1.2 p.2|) '' ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R)))
    (Finset.mem_range.mpr (by omega : i < 5)))
  have hcomp : IsCompact ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ |K.du i p.1.1 p.1.2 p.2|)
      ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R) := by
    have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hmem : Set.MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2))
        ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R) omegaDom := fun p hp ↦
      ⟨hp.1.1, hp.1.2⟩
    exact ((K.continuousOn_du i hi).comp hmap.continuousOn hmem).abs
  exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove
    ⟨((s, t), u), ⟨⟨hs, ht⟩, abs_le.mp hu⟩, rfl⟩

/-- Measurability of $t \mapsto \partial_u^i \kappa(s, t, y(t))$ on $[a, b] \subseteq [0, 1]$ for
measurable $y$. -/
theorem aestronglyMeasurable_du_comp {r : ℕ} (K : GreenUrysohnKernel r) {i : ℕ} (hi : i ≤ 4)
    {s : ℝ} (hs : s ∈ unitIcc) {y : ℝ → ℝ} (hy : Measurable y) {a b : ℝ}
    (ha : a ∈ unitIcc) (hb : b ∈ unitIcc) :
    AEStronglyMeasurable (fun t ↦ K.du i s t (y t)) (volume.restrict (uIoc a b)) := by
  have hproj_cont : Continuous (fun q : ℝ × ℝ ↦
      K.du i s ((Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ)) q.2) := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦
        (s, ((Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ), q.2))) :=
      continuous_const.prodMk
        ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          continuous_snd)
    exact (K.continuousOn_du i hi).comp_continuous hmap fun q ↦
      ⟨hs, (Set.projIcc (0 : ℝ) 1 zero_le_one q.1).2⟩
  have hmeas : Measurable (fun t : ℝ ↦
      K.du i s ((Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) (y t)) :=
    hproj_cont.measurable.comp (measurable_id.prodMk hy)
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with t ht
  have ht_mem : t ∈ unitIcc := by
    have h1 := Set.uIoc_subset_uIcc ht
    rw [Set.mem_uIcc] at h1
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
  simp [Set.projIcc_of_mem zero_le_one ht_mem]

end GreenUrysohnKernel

/-! ### 3. Urysohn Integral Operator, Fréchet Derivatives, and Taylor Expansions -/

/-- The Urysohn integral operator $\mathcal{K}(x)(s) = \int_0^1 \kappa(s, t, x(t))\,dt$
(eq. (1.1)). -/
def urysohnOp (κ : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, κ s t (x t)

lemma urysohnOp_def (κ : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    urysohnOp κ x = fun s ↦ ∫ t in (0 : ℝ)..1, κ s t (x t) := rfl

@[simp, grind =]
lemma urysohnOp_apply (κ : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (s : ℝ) :
    urysohnOp κ x s = ∫ t in (0 : ℝ)..1, κ s t (x t) := rfl

/-- First Fréchet derivative
$\mathcal{K}'(x)(v_1)(s) = \int_0^1 \partial_u \kappa(s, t, x(t)) v_1(t)\,dt$
(eq. (2.1), $i = 1$). -/
def urysohnDeriv1 (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 1 (fun u ↦ κ s t u) (x t) * v₁ t

lemma urysohnDeriv1_def (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ : ℝ → ℝ) :
    urysohnDeriv1 κ x v₁ =
      fun s ↦ ∫ t in (0 : ℝ)..1, iteratedDeriv 1 (fun u ↦ κ s t u) (x t) * v₁ t := rfl

@[simp, grind =]
lemma urysohnDeriv1_apply (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ : ℝ → ℝ) (s : ℝ) :
    urysohnDeriv1 κ x v₁ s =
      ∫ t in (0 : ℝ)..1, iteratedDeriv 1 (fun u ↦ κ s t u) (x t) * v₁ t := rfl

/-- Second Fréchet derivative $\mathcal{K}''(x)(v_1, v_2)(s) =
\int_0^1 \partial_u^2 \kappa(s, t, x(t)) v_1(t) v_2(t)\,dt$ (eq. (2.1), $i = 2$). -/
def urysohnDeriv2 (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 2 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t

lemma urysohnDeriv2_def (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ : ℝ → ℝ) :
    urysohnDeriv2 κ x v₁ v₂ =
      fun s ↦ ∫ t in (0 : ℝ)..1, iteratedDeriv 2 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t := rfl

@[simp, grind =]
lemma urysohnDeriv2_apply (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ : ℝ → ℝ) (s : ℝ) :
    urysohnDeriv2 κ x v₁ v₂ s =
      ∫ t in (0 : ℝ)..1, iteratedDeriv 2 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t := rfl

/-- Third Fréchet derivative $\mathcal{K}^{(3)}(x)(v_1, v_2, v_3)(s) =
\int_0^1 \partial_u^3 \kappa(s, t, x(t)) v_1(t) v_2(t) v_3(t)\,dt$ (eq. (2.1), $i = 3$). -/
def urysohnDeriv3 (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 3 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t

lemma urysohnDeriv3_def (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ : ℝ → ℝ) :
    urysohnDeriv3 κ x v₁ v₂ v₃ = fun s ↦
      ∫ t in (0 : ℝ)..1, iteratedDeriv 3 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t := rfl

@[simp, grind =]
lemma urysohnDeriv3_apply (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ : ℝ → ℝ) (s : ℝ) :
    urysohnDeriv3 κ x v₁ v₂ v₃ s =
      ∫ t in (0 : ℝ)..1, iteratedDeriv 3 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t := rfl

/-- Fourth Fréchet derivative $\mathcal{K}^{(4)}(x)(v_1, v_2, v_3, v_4)(s) =
\int_0^1 \partial_u^4 \kappa(s, t, x(t)) v_1(t) v_2(t) v_3(t) v_4(t)\,dt$ (eq. (2.1), $i = 4$). -/
def urysohnDeriv4 (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ v₄ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 4 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t * v₄ t

lemma urysohnDeriv4_def (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ v₄ : ℝ → ℝ) :
    urysohnDeriv4 κ x v₁ v₂ v₃ v₄ = fun s ↦
      ∫ t in (0 : ℝ)..1,
        iteratedDeriv 4 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t * v₄ t := rfl

@[simp, grind =]
lemma urysohnDeriv4_apply (κ : ℝ → ℝ → ℝ → ℝ) (x v₁ v₂ v₃ v₄ : ℝ → ℝ) (s : ℝ) :
    urysohnDeriv4 κ x v₁ v₂ v₃ v₄ s =
      ∫ t in (0 : ℝ)..1,
        iteratedDeriv 4 (fun u ↦ κ s t u) (x t) * v₁ t * v₂ t * v₃ t * v₄ t := rfl

/-- Scalar Taylor formula with integral remainder of order 2: for $g \in C^2(\mathbb{R})$,
$g(a + d) - g(a) - g'(a) d = d^2 \int_0^1 g''(a + \theta d) (1 - \theta)\,d\theta$. -/
theorem scalar_taylor_second {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a d : ℝ) :
    g (a + d) - g a - iteratedDeriv 1 g a * d =
      d ^ 2 * ∫ θ in (0 : ℝ)..1, iteratedDeriv 2 g (a + θ * d) * (1 - θ) := by
  let F : ℝ → ℝ := fun θ ↦ g (a + θ * d) + (1 - θ) * d * iteratedDeriv 1 g (a + θ * d)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - θ) * d ^ 2 * iteratedDeriv 2 g (a + θ * d)) θ := by
    intro θ _
    have haff : HasDerivAt (fun τ ↦ a + τ * d) d θ := by
      simpa using ((hasDerivAt_id θ).mul_const d).const_add a
    have hg0 : HasDerivAt (fun τ ↦ g (a + τ * d)) (iteratedDeriv 1 g (a + θ * d) * d) θ := by
      have hd : HasDerivAt g (iteratedDeriv 1 g (a + θ * d)) (a + θ * d) := by
        rw [iteratedDeriv_one]
        exact (hg.differentiable (by norm_num) (a + θ * d)).hasDerivAt
      exact hd.comp θ haff
    have hg1 : HasDerivAt (fun τ ↦ iteratedDeriv 1 g (a + τ * d))
        (iteratedDeriv 2 g (a + θ * d) * d) θ := by
      have hd : HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g (a + θ * d)) (a + θ * d) := by
        have h2 : iteratedDeriv 2 g (a + θ * d) = deriv (iteratedDeriv 1 g) (a + θ * d) :=
          congrFun (iteratedDeriv_succ (n := 1) (f := g)) (a + θ * d)
        rw [h2]
        exact (hg.differentiable_iteratedDeriv 1 (by norm_num) (a + θ * d)).hasDerivAt
      exact hd.comp θ haff
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * d) (-d) θ := by
      have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := by
        simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
      simpa using hsub.mul_const d
    have hprod := hlin.mul hg1
    convert hg0.add hprod using 1
    ring
  have hint : IntervalIntegrable (fun θ ↦ (1 - θ) * d ^ 2 * iteratedDeriv 2 g (a + θ * d))
      volume 0 1 := by
    have hcont2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
    have hcont : Continuous (fun θ ↦ (1 - θ) * d ^ 2 * iteratedDeriv 2 g (a + θ * d)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).mul
        (hcont2.comp (continuous_const.add (continuous_id.mul continuous_const)))
    exact hcont.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hF1 : F 1 = g (a + d) := by simp [F]
  have hF0 : F 0 = g a + d * iteratedDeriv 1 g a := by simp [F]
  have hpull : ∫ θ in (0 : ℝ)..1, (1 - θ) * d ^ 2 * iteratedDeriv 2 g (a + θ * d) =
      d ^ 2 * ∫ θ in (0 : ℝ)..1, iteratedDeriv 2 g (a + θ * d) * (1 - θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hF1, hF0, hpull] at hftc
  linarith

/-- Scalar Taylor formula with integral remainder of order 4: for $g \in C^4(\mathbb{R})$,
$g(a + d) - g(a) - g'(a) d = \frac{1}{2} g''(a) d^2 + \frac{1}{6} g'''(a) d^3 +
\frac{1}{6} d^4 \int_0^1 g^{(4)}(a + \theta d) (1 - \theta)^3\,d\theta$. -/
theorem scalar_taylor_fourth {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (a d : ℝ) :
    g (a + d) - g a - iteratedDeriv 1 g a * d =
      (1 / 2 : ℝ) * iteratedDeriv 2 g a * d ^ 2 +
      (1 / 6 : ℝ) * iteratedDeriv 3 g a * d ^ 3 +
      (1 / 6 : ℝ) * d ^ 4 * ∫ θ in (0 : ℝ)..1, iteratedDeriv 4 g (a + θ * d) * (1 - θ) ^ 3 := by
  let F : ℝ → ℝ := fun θ ↦
    g (a + θ * d) + (1 - θ) * d * iteratedDeriv 1 g (a + θ * d) +
    ((1 - θ) ^ 2 / 2) * d ^ 2 * iteratedDeriv 2 g (a + θ * d) +
    ((1 - θ) ^ 3 / 6) * d ^ 3 * iteratedDeriv 3 g (a + θ * d)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - θ) ^ 3 / 6) * d ^ 4 * iteratedDeriv 4 g (a + θ * d)) θ := by
    intro θ _
    have haff : HasDerivAt (fun τ ↦ a + τ * d) d θ := by
      simpa using ((hasDerivAt_id θ).mul_const d).const_add a
    have hgk : ∀ k ≤ 3, HasDerivAt (fun τ ↦ iteratedDeriv k g (a + τ * d))
        (iteratedDeriv (k + 1) g (a + θ * d) * d) θ := fun k hk ↦ by
      have hd : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (a + θ * d))
          (a + θ * d) := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < 4))
          (a + θ * d)).hasDerivAt
      exact hd.comp θ haff
    have hg0 : HasDerivAt (fun τ ↦ g (a + τ * d)) (iteratedDeriv 1 g (a + θ * d) * d) θ := by
      simpa only [iteratedDeriv_zero] using hgk 0 (by omega)
    have h1m : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := by
      simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
    have ht1 : HasDerivAt (fun τ ↦ (1 - τ) * d * iteratedDeriv 1 g (a + τ * d))
        ((-1 * d) * iteratedDeriv 1 g (a + θ * d) +
          (1 - θ) * d * (iteratedDeriv 2 g (a + θ * d) * d)) θ :=
      (h1m.mul_const d).mul (hgk 1 (by omega))
    have ht2 : HasDerivAt (fun τ ↦ ((1 - τ) ^ 2 / 2) * d ^ 2 * iteratedDeriv 2 g (a + τ * d))
        ((((2 : ℝ) * (1 - θ) ^ (2 - 1) * (-1)) / 2 * d ^ 2) * iteratedDeriv 2 g (a + θ * d) +
          ((1 - θ) ^ 2 / 2) * d ^ 2 * (iteratedDeriv 3 g (a + θ * d) * d)) θ := by
      have hp2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 2) ((2 : ℝ) * (1 - θ) ^ (2 - 1) * (-1)) θ := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 - θ)).comp θ h1m
      exact ((hp2.div_const 2).mul_const (d ^ 2)).mul (hgk 2 (by omega))
    have ht3 : HasDerivAt (fun τ ↦ ((1 - τ) ^ 3 / 6) * d ^ 3 * iteratedDeriv 3 g (a + τ * d))
        ((((3 : ℝ) * (1 - θ) ^ (3 - 1) * (-1)) / 6 * d ^ 3) * iteratedDeriv 3 g (a + θ * d) +
          ((1 - θ) ^ 3 / 6) * d ^ 3 * (iteratedDeriv 4 g (a + θ * d) * d)) θ := by
      have hp3 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 3) ((3 : ℝ) * (1 - θ) ^ (3 - 1) * (-1)) θ := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (1 - θ)).comp θ h1m
      exact ((hp3.div_const 6).mul_const (d ^ 3)).mul (hgk 3 (by omega))
    convert ((hg0.add ht1).add ht2).add ht3 using 1
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ ((1 - θ) ^ 3 / 6) * d ^ 4 * iteratedDeriv 4 g (a + θ * d)) volume 0 1 := by
    have hcont4 : Continuous (iteratedDeriv 4 g) := hg.continuous_iteratedDeriv 4 le_rfl
    have hcont : Continuous
        (fun θ ↦ ((1 - θ) ^ 3 / 6) * d ^ 4 * iteratedDeriv 4 g (a + θ * d)) :=
      ((((continuous_const.sub continuous_id).pow 3).div_const 6).mul continuous_const).mul
        (hcont4.comp (continuous_const.add (continuous_id.mul continuous_const)))
    exact hcont.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hF1 : F 1 = g (a + d) := by simp [F]
  have hF0 : F 0 = g a + d * iteratedDeriv 1 g a + (1 / 2 : ℝ) * d ^ 2 * iteratedDeriv 2 g a +
      (1 / 6 : ℝ) * d ^ 3 * iteratedDeriv 3 g a := by
    simp only [F, zero_mul, add_zero, sub_zero, one_mul, one_pow]
  have hpull : ∫ θ in (0 : ℝ)..1, ((1 - θ) ^ 3 / 6) * d ^ 4 * iteratedDeriv 4 g (a + θ * d) =
      (1 / 6 : ℝ) * d ^ 4 * ∫ θ in (0 : ℝ)..1, iteratedDeriv 4 g (a + θ * d) * (1 - θ) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hF1, hF0, hpull] at hftc
  linarith

/-- Second-order Taylor remainder $\mathcal{R}_2(x, \phi)(s) =
\int_0^1 \mathcal{K}''(\phi + \theta (x - \phi))(x - \phi, x - \phi)(s) (1 - \theta)\,d\theta$
(eq. (3.4)). -/
def taylorRem2 (κ : ℝ → ℝ → ℝ → ℝ) (x phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    urysohnDeriv2 κ (fun t ↦ phi t + θ * (x t - phi t)) (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
      s * (1 - θ)

lemma taylorRem2_def (κ : ℝ → ℝ → ℝ → ℝ) (x phi : ℝ → ℝ) (s : ℝ) :
    taylorRem2 κ x phi s =
      ∫ θ in (0 : ℝ)..1,
        urysohnDeriv2 κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s * (1 - θ) := rfl

/-- Fourth-order Taylor remainder $\mathcal{R}_4(x, \phi)(s) =
\frac{1}{6} \int_0^1 \mathcal{K}^{(4)}(\phi + \theta (x - \phi))(x - \phi)^4(s)
(1 - \theta)^3\,d\theta$ (Proposition 3.1). -/
def taylorRem4 (κ : ℝ → ℝ → ℝ → ℝ) (x phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∫ θ in (0 : ℝ)..1,
    urysohnDeriv4 κ (fun t ↦ phi t + θ * (x t - phi t))
      (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s *
      (1 - θ) ^ 3

lemma taylorRem4_def (κ : ℝ → ℝ → ℝ → ℝ) (x phi : ℝ → ℝ) (s : ℝ) :
    taylorRem4 κ x phi s =
      (1 / 6 : ℝ) * ∫ θ in (0 : ℝ)..1,
        urysohnDeriv4 κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
          s * (1 - θ) ^ 3 := rfl

/-- Helper: product integrability on `(Ioc 0 1) × (Ioc 0 1)` from a.e. measurability and a uniform
bound. -/
private lemma integrable_prod_unit {F : ℝ → ℝ → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, |F θ t| ≤ M) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  refine (integrable_const (c := M)).mono' hmeas ?_
  have h1 : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact self_mem_ae_restrict (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [h1] with p hp
  rw [Real.norm_eq_abs]
  exact hbound p.1 hp.1 p.2 hp.2

/-- Helper: Fubini swap on $[0, 1] \times [0, 1]$ for an a.e.-bounded measurable integrand. -/
private lemma intervalIntegral_swap_unit {F : ℝ → ℝ → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1, |F θ t| ≤ M) :
    ∫ t in (0 : ℝ)..1, (∫ θ in (0 : ℝ)..1, F θ t) =
      ∫ θ in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, F θ t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (MeasureTheory.integral_integral_swap (integrable_prod_unit hmeas hbound)).symm

/-- Helper: convex combination bound `|phi t + θ * (x t - phi t)| ≤ R` for `θ ∈ [0, 1]`. -/
private lemma abs_convex_comb_le {a b θ R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hθ : θ ∈ unitIcc) : |a + θ * (b - a)| ≤ R := by
  rw [show a + θ * (b - a) = (1 - θ) * a + θ * b by ring]
  calc |(1 - θ) * a + θ * b|
      ≤ |(1 - θ) * a| + |θ * b| := abs_add_le _ _
    _ = (1 - θ) * |a| + θ * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * R + θ * R :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [hθ.2]))
          (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = R := by ring

/-- Helper: `AEStronglyMeasurable` of `(θ, t) ↦ K.du i s t (phi t + θ * (x t - phi t)) * ...` on
`Ioc 0 1 × Ioc 0 1`. -/
private lemma aestronglyMeasurable_taylor_kernel {r : ℕ} (K : GreenUrysohnKernel r)
    {i : ℕ} (hi : i ≤ 4) {x phi : ℝ → ℝ} (hx_meas : Measurable x) (hphi_meas : Measurable phi)
    {s : ℝ} (hs : s ∈ unitIcc) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ K.du i s p.2 (phi p.2 + p.1 * (x p.2 - phi p.2)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  have hproj_cont : Continuous (fun q : ℝ × ℝ ↦
      K.du i s ((Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ)) q.2) := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦
        (s, ((Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ), q.2))) :=
      continuous_const.prodMk
        ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          continuous_snd)
    exact (K.continuousOn_du i hi).comp_continuous hmap fun q ↦
      ⟨hs, (Set.projIcc (0 : ℝ) 1 zero_le_one q.1).2⟩
  have hu : Measurable (fun p : ℝ × ℝ ↦ phi p.2 + p.1 * (x p.2 - phi p.2)) :=
    (hphi_meas.comp measurable_snd).add
      (measurable_fst.mul ((hx_meas.comp measurable_snd).sub (hphi_meas.comp measurable_snd)))
  have hm : Measurable (fun p : ℝ × ℝ ↦
      K.du i s ((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ))
        (phi p.2 + p.1 * (x p.2 - phi p.2))) :=
    hproj_cont.measurable.comp (measurable_snd.prodMk hu)
  refine hm.aestronglyMeasurable.congr ?_
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact self_mem_ae_restrict (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  simp only [Set.projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hp.2)]

/-- **Generalized second-order Taylor expansion** for the Urysohn integral operator:
$\mathcal{K}(x)(s) - \mathcal{K}(\phi)(s) - \mathcal{K}'(\phi)(x - \phi)(s) =
\mathcal{R}_2(x, \phi)(s)$ for every $s \in [0, 1]$ and bounded measurable $x, \phi$ on
$[0, 1]$. -/
theorem urysohnOp_taylor_second {r : ℕ} (K : GreenUrysohnKernel r)
    {x phi : ℝ → ℝ} {R : ℝ}
    (hx_meas : Measurable x) (hphi_meas : Measurable phi)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R) (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ R)
    {s : ℝ} (hs : s ∈ unitIcc) :
    urysohnOp K.κ x s - urysohnOp K.κ phi s - urysohnDeriv1 K.κ phi (fun t ↦ x t - phi t) s =
      taylorRem2 K.κ x phi s := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
  have hR_nn : 0 ≤ R := (abs_nonneg (x 0)).trans (hx_bdd 0 h0m)
  have hint_x : IntervalIntegrable (fun t ↦ K.κ s t (x t)) volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bounded
      (K.aestronglyMeasurable_du_comp (i := 0) (by omega) hs hx_meas h0m h1m)
      (M := K.duBound R) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        simpa [GreenUrysohnKernel.du_zero] using
          K.abs_du_le_duBound (i := 0) (by omega) hs ht (hx_bdd t ht)
  have hint_phi : IntervalIntegrable (fun t ↦ K.κ s t (phi t)) volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bounded
      (K.aestronglyMeasurable_du_comp (i := 0) (by omega) hs hphi_meas h0m h1m)
      (M := K.duBound R) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        simpa [GreenUrysohnKernel.du_zero] using
          K.abs_du_le_duBound (i := 0) (by omega) hs ht (hphi_bdd t ht)
  have hint_d1 : IntervalIntegrable
      (fun t ↦ iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) * (x t - phi t)) volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bounded
      ((K.aestronglyMeasurable_du_comp (i := 1) (by omega) hs hphi_meas h0m h1m).mul
        (hx_meas.sub hphi_meas).aestronglyMeasurable)
      (M := K.duBound R * (2 * R)) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
        exact mul_le_mul (K.abs_du_le_duBound (i := 1) (by omega) hs ht (hphi_bdd t ht))
          ((abs_sub _ _).trans (by linarith [hx_bdd t ht, hphi_bdd t ht]))
          (abs_nonneg _) (K.duBound_nonneg R)
  rw [urysohnOp_apply, urysohnOp_apply, urysohnDeriv1_apply,
    ← intervalIntegral.integral_sub hint_x hint_phi,
    ← intervalIntegral.integral_sub (hint_x.sub hint_phi) hint_d1]
  let F : ℝ → ℝ → ℝ := fun θ t ↦
    K.du 2 s t (phi t + θ * (x t - phi t)) * (x t - phi t) * (x t - phi t) * (1 - θ)
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1,
      K.κ s t (x t) - K.κ s t (phi t) -
        iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) * (x t - phi t) =
      ∫ θ in (0 : ℝ)..1, F θ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hcd2 : ContDiff ℝ 2 (fun u ↦ K.κ s t u) := (K.contDiff_u hs ht).of_le (by norm_num)
    have hst := scalar_taylor_second hcd2 (phi t) (x t - phi t)
    rw [add_sub_cancel] at hst
    rw [hst, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [F, GreenUrysohnKernel.du_def]; ring
  rw [intervalIntegral.integral_congr hpt]
  have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hd : Measurable (fun p : ℝ × ℝ ↦ x p.2 - phi p.2) :=
      (hx_meas.comp measurable_snd).sub (hphi_meas.comp measurable_snd)
    exact (((aestronglyMeasurable_taylor_kernel K (i := 2) (by omega) hx_meas hphi_meas hs).mul
      hd.aestronglyMeasurable).mul hd.aestronglyMeasurable).mul
      (measurable_const.sub measurable_fst).aestronglyMeasurable
  have hbound_F : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |F θ t| ≤ K.duBound R * (2 * R) ^ 2 := by
    intro θ hθ t ht
    have ht' := Ioc_subset_Icc_self ht
    have hθ' := Ioc_subset_Icc_self hθ
    have hconv := abs_convex_comb_le (hphi_bdd t ht') (hx_bdd t ht') hθ'
    have hd_bd : |x t - phi t| ≤ 2 * R :=
      (abs_sub _ _).trans (by linarith [hx_bdd t ht', hphi_bdd t ht'])
    have h1m : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hθ'.2])]; linarith [hθ'.1]
    have hdu_nn : 0 ≤ K.duBound R := K.duBound_nonneg R
    have hdu_le := K.abs_du_le_duBound (i := 2) (by omega) hs ht' hconv
    simp only [F, abs_mul]
    calc |K.du 2 s t (phi t + θ * (x t - phi t))| * |x t - phi t| * |x t - phi t| * |1 - θ|
        ≤ K.duBound R * (2 * R) * (2 * R) * 1 := by
          gcongr
      _ = K.duBound R * (2 * R) ^ 2 := by ring
  rw [intervalIntegral_swap_unit hmeas_F hbound_F, taylorRem2_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [urysohnDeriv2_apply, ← intervalIntegral.integral_mul_const]
  rfl

/-- **Generalized fourth-order Taylor expansion** for the Urysohn integral operator:
$\mathcal{K}(x)(s) - \mathcal{K}(\phi)(s) - \mathcal{K}'(\phi)(x - \phi)(s) =
\frac{1}{2}\mathcal{K}''(\phi)(x - \phi)^2(s) + \frac{1}{6}\mathcal{K}^{(3)}(\phi)(x - \phi)^3(s)
+ \mathcal{R}_4(x, \phi)(s)$ for every $s \in [0, 1]$ and bounded measurable $x, \phi$ on
$[0, 1]$ (Proposition 3.1). -/
theorem urysohnOp_taylor_fourth {r : ℕ} (K : GreenUrysohnKernel r)
    {x phi : ℝ → ℝ} {R : ℝ}
    (hx_meas : Measurable x) (hphi_meas : Measurable phi)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R) (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ R)
    {s : ℝ} (hs : s ∈ unitIcc) :
    urysohnOp K.κ x s - urysohnOp K.κ phi s - urysohnDeriv1 K.κ phi (fun t ↦ x t - phi t) s =
      (1 / 2 : ℝ) * urysohnDeriv2 K.κ phi (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s +
      (1 / 6 : ℝ) * urysohnDeriv3 K.κ phi (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
        (fun t ↦ x t - phi t) s +
      taylorRem4 K.κ x phi s := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
  have hR_nn : 0 ≤ R := (abs_nonneg (x 0)).trans (hx_bdd 0 h0m)
  have hint_pow : ∀ (i k : ℕ), i ≤ 4 → ∀ (y : ℝ → ℝ), Measurable y →
      (∀ t ∈ unitIcc, |y t| ≤ R) →
      IntervalIntegrable (fun t ↦ K.du i s t (y t) * (x t - phi t) ^ k) volume 0 1 := by
    intro i k hi y hy hyb
    refine intervalIntegrable_of_aestronglyMeasurable_bounded
      ((K.aestronglyMeasurable_du_comp hi hs hy h0m h1m).mul
        ((hx_meas.sub hphi_meas).pow_const k).aestronglyMeasurable)
      (M := K.duBound R * (2 * R) ^ k) fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul, abs_pow]
    exact mul_le_mul (K.abs_du_le_duBound hi hs ht (hyb t ht))
      (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hx_bdd t ht, hphi_bdd t ht])) k)
      (by positivity) (K.duBound_nonneg R)
  have hint_x : IntervalIntegrable (fun t ↦ K.κ s t (x t)) volume 0 1 := by
    simpa [GreenUrysohnKernel.du_zero] using hint_pow 0 0 (by omega) x hx_meas hx_bdd
  have hint_phi : IntervalIntegrable (fun t ↦ K.κ s t (phi t)) volume 0 1 := by
    simpa [GreenUrysohnKernel.du_zero] using hint_pow 0 0 (by omega) phi hphi_meas hphi_bdd
  have hint_d1 : IntervalIntegrable
      (fun t ↦ iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) * (x t - phi t)) volume 0 1 := by
    simpa [GreenUrysohnKernel.du_def] using hint_pow 1 1 (by omega) phi hphi_meas hphi_bdd
  have hint_d2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * (iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) *
        (x t - phi t) * (x t - phi t))) volume 0 1 := by
    have h := (hint_pow 2 2 (by omega) phi hphi_meas hphi_bdd).const_mul (1 / 2 : ℝ)
    exact h.congr fun t _ ↦ by simp [GreenUrysohnKernel.du_def]; ring
  have hint_d3 : IntervalIntegrable
      (fun t ↦ (1 / 6 : ℝ) * (iteratedDeriv 3 (fun u ↦ K.κ s t u) (phi t) *
        (x t - phi t) * (x t - phi t) * (x t - phi t))) volume 0 1 := by
    have h := (hint_pow 3 3 (by omega) phi hphi_meas hphi_bdd).const_mul (1 / 6 : ℝ)
    exact h.congr fun t _ ↦ by simp [GreenUrysohnKernel.du_def]; ring
  let F : ℝ → ℝ → ℝ := fun θ t ↦
    K.du 4 s t (phi t + θ * (x t - phi t)) * (x t - phi t) * (x t - phi t) *
      (x t - phi t) * (x t - phi t) * (1 - θ) ^ 3
  have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hd : Measurable (fun p : ℝ × ℝ ↦ x p.2 - phi p.2) :=
      (hx_meas.comp measurable_snd).sub (hphi_meas.comp measurable_snd)
    exact (((((aestronglyMeasurable_taylor_kernel K (i := 4) (by omega) hx_meas hphi_meas hs).mul
      hd.aestronglyMeasurable).mul hd.aestronglyMeasurable).mul
      hd.aestronglyMeasurable).mul hd.aestronglyMeasurable).mul
      ((measurable_const.sub measurable_fst).pow_const 3).aestronglyMeasurable
  have hbound_F : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |F θ t| ≤ K.duBound R * (2 * R) ^ 4 := by
    intro θ hθ t ht
    have ht' := Ioc_subset_Icc_self ht
    have hθ' := Ioc_subset_Icc_self hθ
    have hconv := abs_convex_comb_le (hphi_bdd t ht') (hx_bdd t ht') hθ'
    have hd_bd : |x t - phi t| ≤ 2 * R :=
      (abs_sub _ _).trans (by linarith [hx_bdd t ht', hphi_bdd t ht'])
    have h1m : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hθ'.2])]; linarith [hθ'.1]
    have hdu_nn : 0 ≤ K.duBound R := K.duBound_nonneg R
    have hdu_le := K.abs_du_le_duBound (i := 4) (by omega) hs ht' hconv
    simp only [F, abs_mul, abs_pow]
    calc |K.du 4 s t (phi t + θ * (x t - phi t))| * |x t - phi t| * |x t - phi t| *
          |x t - phi t| * |x t - phi t| * |1 - θ| ^ 3
        ≤ K.duBound R * (2 * R) * (2 * R) * (2 * R) * (2 * R) * 1 ^ 3 := by
          gcongr
      _ = K.duBound R * (2 * R) ^ 4 := by ring
  have hint_rem : IntervalIntegrable (fun t ↦ (1 / 6 : ℝ) * ∫ θ in (0 : ℝ)..1, F θ t)
      volume 0 1 := by
    have hi_t := (integrable_prod_unit hmeas_F hbound_F).integral_prod_right
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hi_t.const_mul (1 / 6 : ℝ)).congr (.of_forall fun t ↦ by
      simp only [intervalIntegral.integral_of_le zero_le_one, Function.uncurry])
  rw [urysohnOp_apply, urysohnOp_apply, urysohnDeriv1_apply, urysohnDeriv2_apply,
    urysohnDeriv3_apply, ← intervalIntegral.integral_sub hint_x hint_phi,
    ← intervalIntegral.integral_sub (hint_x.sub hint_phi) hint_d1,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1,
      K.κ s t (x t) - K.κ s t (phi t) -
        iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) * (x t - phi t) =
      (1 / 2 : ℝ) * (iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) *
        (x t - phi t) * (x t - phi t)) +
      (1 / 6 : ℝ) * (iteratedDeriv 3 (fun u ↦ K.κ s t u) (phi t) *
        (x t - phi t) * (x t - phi t) * (x t - phi t)) +
      (1 / 6 : ℝ) * ∫ θ in (0 : ℝ)..1, F θ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst := scalar_taylor_fourth (K.contDiff_u hs ht) (phi t) (x t - phi t)
    rw [add_sub_cancel] at hst
    rw [hst]
    have hpull : (1 / 6 : ℝ) * (x t - phi t) ^ 4 *
        ∫ θ in (0 : ℝ)..1, iteratedDeriv 4 (fun u ↦ K.κ s t u)
          (phi t + θ * (x t - phi t)) * (1 - θ) ^ 3 =
        (1 / 6 : ℝ) * ∫ θ in (0 : ℝ)..1, F θ t := by
      rw [mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [F, GreenUrysohnKernel.du_def]; ring
    rw [hpull]; ring
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add (hint_d2.add hint_d3) hint_rem,
    intervalIntegral.integral_add hint_d2 hint_d3]
  congr 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral_swap_unit hmeas_F hbound_F,
    taylorRem4_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [urysohnDeriv4_apply, ← intervalIntegral.integral_mul_const]
  rfl

end Papers.arxiv_2012_08879
