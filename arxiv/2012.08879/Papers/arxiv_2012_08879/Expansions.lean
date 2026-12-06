module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Asymptotics

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Asymptotic Expansion and Exact Coefficient Functionals

Proves from first principles under standard Lean axioms the local Taylor expansion of
$(\pi_n\phi - \phi)((j + \tau)/n)$ and the linear resolvent asymptotic expansion at partition
points (eq. `asy_exp1` of Section 2.3) of G. Rakshit, A. S. Rane, and K. Patil, *"Richardson
extrapolation for the iterated Galerkin solution of Urysohn integral equations with Green's
kernels"* (`arXiv:2012.08879v1`), together with the exact asymptotic coefficient functionals
$\mathcal{A}_{2r}$, $\mathcal{V}_1$, and $\mathcal{V}_2$:

* **Linear resolvent operator expansion at partition points (eq. `asy_exp1`, Rakshit–Rane 2020)**:
  for a Green's kernel $m$ of order $2r + 2$ and $\phi \in C^{2r + 2}(\mathbb{R})$,
  $$\mathcal{M}\phi(t_i) - \mathcal{M}(\pi_n \phi)(t_i) =
    (\mathcal{A}_{2r}\phi)(t_i)\,h^{2r} + O(h^{2r + 2}),$$
  uniformly over $i = 0, 1, \ldots, n$, where
  $(\mathcal{A}_{2r}\phi)(s) = -\bar{b}_{2r, 2r} \int_0^1 m(s, t) \phi^{(2r)}(t)\,dt -
  \sum_{p=1}^{2r - 1} \bar{b}_{2r, p} \bigl\{[\partial_t^{2r - p - 1}(m(s, t)\phi^{(p)}(t))]_0^1 -
  [\partial_t^{2r - p - 1}(m(s, t)\phi^{(p)}(t))]_{s^-}^{s^+}\bigr\}$.

## Main declarations

* `Papers.«arxiv-2012.08879».coeffA2r`, `Papers.«arxiv-2012.08879».coeffV1`,
  `Papers.«arxiv-2012.08879».coeffV2`,
  `Papers.«arxiv-2012.08879».coeffV2_r1_eq_zero`: exact coefficient functionals of Section 2.3.
* `Papers.«arxiv-2012.08879».abs_cellProj_sub_taylor_le`: exact local Taylor expansion of
  $(\pi_{n, j+1}\phi - \phi)((j + \tau)/n)$ with uniform remainder bound.
* `Papers.«arxiv-2012.08879».asymptotic_M_sub_proj_partition`: proof of eq. `asy_exp1` uniformly
  over
  $i = 0, \ldots, n$.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (Eq. (2.10), definitions of $\mathcal{A}_{2r}$, $\mathcal{V}_1$, $\mathcal{V}_2$).

## Formalization notes

* In `main.tex:412-415`, the displayed formula for $\mathcal{A}_{2r}\phi(s)$ omits the overall minus
  sign required when passing from $(\pi_n\phi - \phi)$ (`main.tex:405-416`) to
  $\mathcal{M}(\phi - \pi_n\phi)$ (Eq. (2.10), `main.tex:408`) and inserts an extraneous $(t)$
  factor in $\int_0^1 m(s, t)\phi^{(2r)}(t)\,dt$. `coeffA2r` records the exact signed formula
  satisfying Eq. (2.10); both literal slips are formally refuted in
  `Papers.«arxiv-2012.08879».erratum_5_coeffA2r_sign_and_spurious_factor` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Exact Coefficient Functionals $\mathcal{A}_{2r}$, $\mathcal{V}_1$, and $\mathcal{V}_2$ -/

/-- Exact asymptotic coefficient $(\mathcal{A}_{2r}\phi)(s)$ in the expansion
$\mathcal{M}\phi(t_i) - \mathcal{M}(\pi_n\phi)(t_i) = (\mathcal{A}_{2r}\phi)(t_i) h^{2r} +
O(h^{2r+2})$ at partition points $s = t_i$ (Section 2.3, eq. `asy_exp1`).
Here the lower/upper branches $m_1, m_2$ of $m$ provide the one-sided $t$-derivatives at
$t = s^-$ and $t = s^+$ cleanly for all $s \in [0, 1]$ (including $s = 0$ and $s = 1$).
Note that `main.tex:412-415` omits the outer minus sign relative to `main.tex:408` and prints a
typographical $(t)$ factor in the volume integral; see `README.md#formalization-notes` Item 5. -/
def coeffA2r {d : ℕ} (r : ℕ) (M : GreenKernel2D d) (phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(bernoulliKernelCoeff r (2 * r) (2 * r) *
      (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t) +
    ∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
      ((iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) 1 -
          iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) 0) -
        (iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) s -
          iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) s)))

lemma coeffA2r_def {d : ℕ} (r : ℕ) (M : GreenKernel2D d) (phi : ℝ → ℝ) (s : ℝ) :
    coeffA2r r M phi s =
      -(bernoulliKernelCoeff r (2 * r) (2 * r) *
          (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t) +
        ∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
          ((iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) 1 -
              iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) 0) -
            (iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) s -
              iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) s))) :=
  rfl

/-- Leading quadratic coefficient $\mathcal{V}_1(\phi)(s) =
\bigl(\int_0^1 [\chi_r(\tau)]^2\,d\tau\bigr) \int_0^1 w_2(s, t) (\phi^{(r)}(t))^2\,dt$
(Section 2.3, eq. `asy_exp2`). -/
def coeffV1 (r : ℕ) (w₂ : ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2) *
    ∫ t in (0 : ℝ)..1, w₂ s t * (iteratedDeriv r phi t) ^ 2

lemma coeffV1_def (r : ℕ) (w₂ : ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (s : ℝ) :
    coeffV1 r w₂ phi s =
      (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2) *
        ∫ t in (0 : ℝ)..1, w₂ s t * (iteratedDeriv r phi t) ^ 2 := rfl

/-- Leading cubic coefficient $\mathcal{V}_2(\phi)(s) =
\bigl(\int_0^1 [\chi_r(\tau)]^3\,d\tau\bigr) \int_0^1 w_3(s, t) (\phi^{(r)}(t))^3\,dt$
(Section 2.3, eq. `asy_exp3`). -/
def coeffV2 (r : ℕ) (w₃ : ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 3) *
    ∫ t in (0 : ℝ)..1, w₃ s t * (iteratedDeriv r phi t) ^ 3

lemma coeffV2_def (r : ℕ) (w₃ : ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (s : ℝ) :
    coeffV2 r w₃ phi s =
      (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 3) *
        ∫ t in (0 : ℝ)..1, w₃ s t * (iteratedDeriv r phi t) ^ 3 := rfl

/-- For $r = 1$, $\mathcal{V}_2(\phi)(s) = 0$ identically (Section 2.3). -/
@[simp]
theorem coeffV2_r1_eq_zero (w₃ : ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (s : ℝ) :
    coeffV2 1 w₃ phi s = 0 := by
  rw [coeffV2_def, integral_chiFun_one_cube, zero_mul]

/-! ### 2. Local Taylor Expansion of $(\pi_n \phi - \phi)((j + \tau)/n)$ -/

/-- On `[a, b]` with `a < b`, `iteratedDerivWithin k f (Icc a b) x = iteratedDeriv k f x`
for globally `C^k` functions `f`. -/
lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ), ContDiff ℝ k f → ∀ x ∈ Set.Icc a b,
      iteratedDerivWithin k f (Set.Icc a b) x = iteratedDeriv k f x
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | k + 1, hf, x, hx => by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have hdeq : EqOn (derivWithin f (Set.Icc a b)) (deriv f) (Set.Icc a b) := fun y hy ↦
      (hf1.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hab y hy)
    have hfk : ContDiff ℝ k (deriv f) := by
      have hf' : ContDiff ℝ ((k : ℕ∞) + 1) f := by exact_mod_cast hf
      exact (contDiff_succ_iff_deriv.mp hf').2.2
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdeq hx,
      iteratedDerivWithin_Icc_eq_iteratedDeriv hab k hfk x hx, ← iteratedDeriv_succ']

/-- If `f` is `C^{d + k}` on `ℝ`, then `iteratedDeriv k f` is `C^d` on `ℝ`. -/
lemma contDiff_iteratedDeriv_of_add {d k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((d + k : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (d : WithTop ℕ∞) (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hf' : ContDiff ℝ (((d + k : ℕ) : ℕ∞) + 1) f :=
      hf.of_le (by norm_cast)
    have hd : ContDiff ℝ ((d + k : ℕ) : WithTop ℕ∞) (deriv f) :=
      (contDiff_succ_iff_deriv.mp hf').2.2
    rw [iteratedDeriv_succ']
    exact ih hd

/-- Uniform bound on the shifted Legendre reproducing kernel: `|Λ_r(σ, τ)| ≤ r^2` on `[0, 1]²`. -/
lemma abs_legendreKernel_le (r : ℕ) {σ τ : ℝ} (hσ : σ ∈ unitIcc) (hτ : τ ∈ unitIcc) :
    |legendreKernel r σ τ| ≤ (r : ℝ) ^ 2 := by
  have hsum_odd : ∀ m : ℕ, ∑ q ∈ Finset.range m, (2 * (q : ℝ) + 1) = (m : ℝ) ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [legendreKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q ∈ Finset.range r, |Polynomial.shiftedLegendreOrthonormal q σ *
          Polynomial.shiftedLegendreOrthonormal q τ|
      ≤ ∑ q ∈ Finset.range r, (2 * (q : ℝ) + 1) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]
        calc |Polynomial.shiftedLegendreOrthonormal q σ| *
              |Polynomial.shiftedLegendreOrthonormal q τ|
            ≤ Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) + 1) :=
              mul_le_mul (Polynomial.abs_shiftedLegendreOrthonormal_le q hσ)
                (Polynomial.abs_shiftedLegendreOrthonormal_le q hτ) (abs_nonneg _)
                (Real.sqrt_nonneg _)
          _ = 2 * (q : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    _ = (r : ℝ) ^ 2 := hsum_odd r

/-- Exact scalar Taylor expansion of order $N$ around $a$ for $g \in C^N(\mathbb{R})$:
$g(a + d) = \sum_{p=0}^{N-1} \frac{g^{(p)}(a)}{p!} d^p + R_N(a, d)$ with
$|R_N(a, d)| \le \frac{M_N}{(N - 1)!} |d|^N$ when $|g^{(N)}| \le M_N$ on $[a, a+d]$ / $[a+d, a]$. -/
private lemma scalar_taylor_bound {g : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) {M : ℝ}
    (hg : ContDiff ℝ N g) (hM : ∀ y ∈ unitIcc, |iteratedDeriv N g y| ≤ M)
    {a b : ℝ} (ha : a ∈ unitIcc) (hb : b ∈ unitIcc) :
    |g b - ∑ p ∈ Finset.range N, iteratedDeriv p g a / (p ! : ℝ) * (b - a) ^ p| ≤
      M / ((N - 1)! : ℝ) * |b - a| ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel]
  have hcase_le : ∀ {f : ℝ → ℝ}, ContDiff ℝ (k + 1) f →
      ∀ {c d : ℝ}, c ≤ d → (∀ y ∈ Set.Icc c d, |iteratedDeriv (k + 1) f y| ≤ M) →
      |f d - ∑ p ∈ Finset.range (k + 1), iteratedDeriv p f c / (p ! : ℝ) * (d - c) ^ p| ≤
        M / (k ! : ℝ) * (d - c) ^ (k + 1) := by
    intro f hf c d hcd hMb
    rcases hcd.eq_or_lt with rfl | hlt
    · simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero]
      rw [Finset.sum_eq_single 0 (fun p _ hp ↦ by simp [zero_pow hp])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h)]
      simp [iteratedDeriv_zero]
    · have htb := taylor_mean_remainder_bound (a := c) (b := d) (n := k) (C := M)
        (f := f) (x := d) hf.contDiffOn ⟨hcd, le_rfl⟩ fun y hy ↦ by
          rw [Real.norm_eq_abs, iteratedDerivWithin_Icc_eq_iteratedDeriv hlt (k + 1) hf y hy]
          exact hMb y hy
      rw [Real.norm_eq_abs, taylor_within_apply] at htb
      have hsum_eq : ∑ p ∈ Finset.range (k + 1),
            ((p ! : ℝ)⁻¹ * (d - c) ^ p) • iteratedDerivWithin p f (Set.Icc c d) c =
          ∑ p ∈ Finset.range (k + 1), iteratedDeriv p f c / (p ! : ℝ) * (d - c) ^ p :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp_le : p ≤ k + 1 := by have := Finset.mem_range.mp hp; omega
          rw [smul_eq_mul, iteratedDerivWithin_Icc_eq_iteratedDeriv hlt p
            (hf.of_le (by exact_mod_cast hp_le)) c ⟨le_rfl, hcd⟩]
          ring
      rw [hsum_eq] at htb
      calc |f d - ∑ p ∈ Finset.range (k + 1), iteratedDeriv p f c / (p ! : ℝ) * (d - c) ^ p|
          ≤ M * (d - c) ^ (k + 1) / (k ! : ℝ) := htb
        _ = M / (k ! : ℝ) * (d - c) ^ (k + 1) := by ring
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hcase_le hg hab fun y hy ↦ hM y ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
  · let f : ℝ → ℝ := fun y ↦ g (-y)
    have hf_cd : ContDiff ℝ (k + 1) f := hg.comp contDiff_neg
    have hderiv_f : ∀ p (y : ℝ), iteratedDeriv p f y = (-1 : ℝ) ^ p * iteratedDeriv p g (-y) := by
      intro p
      induction p with
      | zero => intro y; simp [f, iteratedDeriv_zero]
      | succ m ih =>
        intro y
        rw [iteratedDeriv_succ, show iteratedDeriv m f = fun z ↦ (-1 : ℝ) ^ m *
            iteratedDeriv m g (-z) from funext ih, deriv_const_mul_field]
        have hcomp : deriv (fun z ↦ iteratedDeriv m g (-z)) y =
            -deriv (iteratedDeriv m g) (-y) := deriv_comp_neg (iteratedDeriv m g) y
        rw [hcomp, ← iteratedDeriv_succ, pow_succ]; ring
    have hbd := hcase_le hf_cd (neg_le_neg hba) fun y hy ↦ by
      rw [hderiv_f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hM (-y) ⟨by linarith [hb.1, hy.2], by linarith [ha.2, hy.1]⟩
    have hsum_eq : ∑ p ∈ Finset.range (k + 1),
          iteratedDeriv p f (-a) / (p ! : ℝ) * (-b - -a) ^ p =
        ∑ p ∈ Finset.range (k + 1), iteratedDeriv p g a / (p ! : ℝ) * (b - a) ^ p :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [hderiv_f, neg_neg, show -b - -a = (-1 : ℝ) * (b - a) by ring, mul_pow]
        have hsq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ p * iteratedDeriv p g a / (p ! : ℝ) * ((-1 : ℝ) ^ p * (b - a) ^ p)
            = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) *
              (iteratedDeriv p g a / (p ! : ℝ) * (b - a) ^ p) := by ring
          _ = iteratedDeriv p g a / (p ! : ℝ) * (b - a) ^ p := by rw [hsq, one_mul]
    rw [show f (-b) = g b by simp [f], hsum_eq,
      show -b - -a = -(b - a) by ring, ← abs_of_nonpos (sub_nonpos.mpr hba)] at hbd
    exact hbd

/-- **Exact Taylor expansion of `((π_n φ - φ) ∘ cellMap n j) τ`**:
for $r \ge 1$, $N \ge 1$, $\phi \in C^N(\mathbb{R})$, $n \ge 1$, $j < n$, and $\tau \in [0, 1]$,
$$(\pi_{n, j+1} \phi - \phi)\Bigl(\frac{j + \tau}{n}\Bigr) =
  \sum_{p = r}^{N - 1} \Bigl(\int_0^1 \Lambda_r(\sigma, \tau)
    \frac{(\sigma - \tau)^p}{p!}\,d\sigma\Bigr)
    \phi^{(p)}\Bigl(\frac{j + \tau}{n}\Bigr) h^p + E_{N, j}(\tau),$$
where $|E_{N, j}(\tau)| \le \frac{r^2}{(N - 1)!} M_N h^N$ when $|\phi^{(N)}| \le M_N$ on
$[0, 1]$. -/
theorem abs_cellProj_sub_taylor_le {r N n j : ℕ} (hr : 1 ≤ r) (hN : r ≤ N) (hn : 0 < n)
    (hj : j < n) {phi : ℝ → ℝ} {MN : ℝ} (hphi : ContDiff ℝ N phi)
    (hMN : ∀ y ∈ unitIcc, |iteratedDeriv N phi y| ≤ MN)
    {τ : ℝ} (hτ : τ ∈ unitIcc) :
    |(cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
      ∑ p ∈ Finset.Ico r N,
        (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
          iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p| ≤
      ((r : ℝ) ^ 2 / ((N - 1)! : ℝ)) * MN * (gridStep n) ^ N := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hMN_nn : 0 ≤ MN := (abs_nonneg _).trans (hMN 0 ⟨le_rfl, zero_le_one⟩)
  have hN1 : 1 ≤ N := hr.trans hN
  have hcell_proj : cellLegendreProj r n j phi (cellMap n j τ) =
      ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * phi (cellMap n j σ) := by
    rw [cellLegendreProj_def, cellMap_def, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
    exact legendreProj_eq_integral_kernel r
      ((hphi.continuous.comp ((continuous_const.add continuous_id).div_const _)).intervalIntegrable
        0 1) τ
  have hphi_eq : phi (cellMap n j τ) =
      ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * phi (cellMap n j τ) := by
    rw [intervalIntegral.integral_mul_const]
    have h0 := integral_legendreKernel_mul_sub_pow (r := r) (p := 0) hr τ
    simp only [pow_zero, mul_one, ↓reduceIte] at h0
    rw [h0, one_mul]
  have hpoly_zero : ∀ p ∈ Finset.Ico 1 r,
      (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
        iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p = 0 := by
    intro p hp
    rw [Finset.mem_Ico] at hp
    have h0 := integral_legendreKernel_mul_sub_pow hp.2 τ
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h0
    have hdiv : ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) = 0 := by
      rw [show (fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) =
          fun σ ↦ (legendreKernel r σ τ * (σ - τ) ^ p) / (p ! : ℝ) by ext σ; ring,
        intervalIntegral.integral_div, h0, zero_div]
    rw [hdiv, zero_mul, zero_mul]
  have hsum_full :
      phi (cellMap n j τ) +
        ∑ p ∈ Finset.Ico r N,
          (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
            iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p =
      ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ *
        (∑ p ∈ Finset.range N,
          iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p) := by
    have hterm_eq : ∀ p ∈ Finset.range N,
        ∫ σ in (0 : ℝ)..1,
          legendreKernel r σ τ *
            (iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
              (cellMap n j σ - cellMap n j τ) ^ p) =
        (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
          iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p := by
      intro p _
      have hdiff : ∀ σ : ℝ, cellMap n j σ - cellMap n j τ = (σ - τ) * gridStep n := fun σ ↦ by
        rw [cellMap_def, cellMap_def, gridStep_def]; ring
      have heq : (fun σ ↦ legendreKernel r σ τ *
            (iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
              (cellMap n j σ - cellMap n j τ) ^ p)) =
          fun σ ↦ (legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
            (iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p) := by
        ext σ; rw [hdiff σ, mul_pow]; ring
      rw [heq, intervalIntegral.integral_mul_const]; ring
    have hint_p : ∀ p ∈ Finset.range N, IntervalIntegrable
        (fun σ ↦ legendreKernel r σ τ *
          (iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p)) volume 0 1 := fun p _ ↦
      (((continuous_legendreKernel r).comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul ((((continuous_const.add continuous_id).div_const _).sub
          continuous_const).pow p))).intervalIntegrable 0 1
    rw [show (fun σ ↦ legendreKernel r σ τ *
          ∑ p ∈ Finset.range N, iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p) =
        fun σ ↦ ∑ p ∈ Finset.range N, legendreKernel r σ τ *
          (iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p) by ext σ; rw [Finset.mul_sum],
      intervalIntegral.integral_finsetSum hint_p, Finset.sum_congr rfl hterm_eq]
    have hsplit_range : Finset.range N = insert 0 (Finset.Ico 1 r ∪ Finset.Ico r N) := by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      omega
    have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 r ∪ Finset.Ico r N := by
      simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_ico : Disjoint (Finset.Ico 1 r) (Finset.Ico r N) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rw [Finset.mem_Ico] at hp1 hp2; omega
    rw [hsplit_range, Finset.sum_insert h0_notin, Finset.sum_union hdisj_ico,
      Finset.sum_eq_zero hpoly_zero, zero_add]
    have hp0 : (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ 0 / (0 ! : ℝ))) *
        iteratedDeriv 0 phi (cellMap n j τ) * (gridStep n) ^ 0 = phi (cellMap n j τ) := by
      have h0 := integral_legendreKernel_mul_sub_pow (r := r) (p := 0) hr τ
      simp only [pow_zero, mul_one, ↓reduceIte] at h0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, h0, one_mul,
        iteratedDeriv_zero]
    rw [hp0]
  have hdiff_eq :
      (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
        ∑ p ∈ Finset.Ico r N,
          (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
            iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p =
      ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ *
        (phi (cellMap n j σ) - ∑ p ∈ Finset.range N,
          iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p) := by
    have hsub1 : (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
          ∑ p ∈ Finset.Ico r N,
            (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
              iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p =
        cellLegendreProj r n j phi (cellMap n j τ) -
          (phi (cellMap n j τ) +
            ∑ p ∈ Finset.Ico r N,
              (∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) *
                iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p) := by ring
    have hint_a : IntervalIntegrable
        (fun σ ↦ legendreKernel r σ τ * phi (cellMap n j σ)) volume 0 1 :=
      (((continuous_legendreKernel r).comp (continuous_id.prodMk continuous_const)).mul
        (hphi.continuous.comp
          ((continuous_const.add continuous_id).div_const (n : ℝ)))).intervalIntegrable 0 1
    have hint_b : IntervalIntegrable
        (fun σ ↦ legendreKernel r σ τ * ∑ p ∈ Finset.range N,
          iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
            (cellMap n j σ - cellMap n j τ) ^ p) volume 0 1 :=
      (((continuous_legendreKernel r).comp (continuous_id.prodMk continuous_const)).mul
        (continuous_finsetSum _ fun p _ ↦ continuous_const.mul
          ((((continuous_const.add continuous_id).div_const (n : ℝ)).sub
            continuous_const).pow p))).intervalIntegrable 0 1
    rw [hsub1, hcell_proj, hsum_full, ← intervalIntegral.integral_sub hint_a hint_b]
    exact intervalIntegral.integral_congr fun σ _ ↦ by ring
  rw [hdiff_eq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun σ ↦ legendreKernel r σ τ *
      (phi (cellMap n j σ) - ∑ p ∈ Finset.range N,
        iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
          (cellMap n j σ - cellMap n j τ) ^ p))
    (a := 0) (b := 1)
    (C := (r : ℝ) ^ 2 * (MN / ((N - 1)! : ℝ) * (gridStep n) ^ N)) fun σ hσ ↦ by
      rw [uIoc_of_le zero_le_one] at hσ
      have hσ' := Ioc_subset_Icc_self hσ
      rw [Real.norm_eq_abs, abs_mul]
      have htb := scalar_taylor_bound hN1 hphi hMN
        (cellMap_mem_unitIcc hj hτ) (cellMap_mem_unitIcc hj hσ')
      have hdist : |cellMap n j σ - cellMap n j τ| ≤ gridStep n := by
        rw [cellMap_def, cellMap_def, show ((j : ℝ) + σ) / (n : ℝ) - ((j : ℝ) + τ) / (n : ℝ) =
            (σ - τ) * gridStep n by rw [gridStep_def]; ring,
          abs_mul, abs_of_nonneg (gridStep_nonneg n)]
        have h1 : |σ - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hσ'.1, hτ.2], by linarith [hσ'.2, hτ.1]⟩
        nlinarith [gridStep_nonneg n]
      have hrem : |phi (cellMap n j σ) - ∑ p ∈ Finset.range N,
            iteratedDeriv p phi (cellMap n j τ) / (p ! : ℝ) *
              (cellMap n j σ - cellMap n j τ) ^ p| ≤
          MN / ((N - 1)! : ℝ) * (gridStep n) ^ N :=
        htb.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hdist N) (div_nonneg hMN_nn (Nat.cast_nonneg _)))
      exact mul_le_mul (abs_legendreKernel_le r hσ' hτ) hrem (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbd
  exact hbd.trans_eq (by ring)

/-! ### 3. Linear Asymptotic Expansion at Partition Points (`asy_exp1`) -/

/-- Uniform supremum bound on `|iteratedDeriv k (fun t ↦ F (s, t)) t|` over `s, t ∈ [0, 1]`
for `F ∈ C^d(ℝ × ℝ, ℝ)` and `k ≤ d`. -/
lemma exists_bound_iteratedDeriv_prod {d k : ℕ} (hkd : k ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ d F) :
    ∃ B ≥ 0, ∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
      |iteratedDeriv k (fun u ↦ F (s, u)) t| ≤ B := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun u ↦ F (p.1, u)) p.2) := by
    induction k generalizing F d with
    | zero => simpa [iteratedDeriv_zero] using hF.continuous
    | succ k ih =>
      have hd1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast (by omega : 1 ≤ d))
      let G : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 1)
      have hG_cd : ContDiff ℝ ((d - 1 : ℕ) : ℕ∞) G := by
        have hfd : ContDiff ℝ ((d - 1 : ℕ) : ℕ∞) (fderiv ℝ F) :=
          hF.fderiv_right (by norm_cast; omega)
        exact hfd.clm_apply contDiff_const
      have hderiv_eq : ∀ s : ℝ, deriv (fun t ↦ F (s, t)) = fun t ↦ G (s, t) := fun s ↦ by
        ext t
        have hf := (hd1.differentiable one_ne_zero (s, t)).hasFDerivAt
        have hp : HasDerivAt (fun z : ℝ ↦ (s, z)) ((0 : ℝ), (1 : ℝ)) t :=
          (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
        exact (hf.comp_hasDerivAt t hp).deriv
      have hcongr : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun u ↦ F (p.1, u)) p.2) =
          fun p : ℝ × ℝ ↦ iteratedDeriv k (fun u ↦ G (p.1, u)) p.2 := by
        ext p; rw [iteratedDeriv_succ', hderiv_eq p.1]
      rw [hcongr]
      exact ih (by omega) hG_cd
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hcont.abs.continuousOn).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun s hs t ht ↦
    (hB ⟨(s, t), ⟨hs, ht⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- The shifted Euler–Maclaurin formula for globally `C^m` branches `u₁, u₂` split at a partition
point `t_i = i / n`, handling boundary cases `i = 0` and `i = n` uniformly. -/
lemma extendedEulerMaclaurin_partition_global {u₁ u₂ : ℝ → ℝ} {m n i : ℕ}
    (hm : 1 ≤ m) (hn : 0 < n) (hi : i ≤ n) {τ : ℝ} (hτ : τ ∈ unitIcc)
    (hu₁ : ContDiff ℝ m u₁) (hu₂ : ContDiff ℝ m u₂) :
    gridStep n * ((∑ j ∈ Finset.Ico 0 i, u₁ (cellMap n j τ)) +
        (∑ j ∈ Finset.Ico i n, u₂ (cellMap n j τ))) =
      ((∫ t in (0 : ℝ)..gridPt n i, u₁ t) + (∫ t in gridPt n i..1, u₂ t)) +
      (∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          ((iteratedDeriv (k - 1) u₂ 1 - iteratedDeriv (k - 1) u₁ 0) -
            (iteratedDeriv (k - 1) u₂ (gridPt n i) - iteratedDeriv (k - 1) u₁ (gridPt n i))) *
          (gridStep n) ^ k) +
      ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
        ((∫ t in (0 : ℝ)..gridPt n i,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m u₁ t) +
          (∫ t in gridPt n i..1,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m u₂ t)) := by
  have hmain := extendedEulerMaclaurin_partition hm hn hi hτ hu₁.contDiffOn hu₂.contDiffOn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_eq : ∀ k ∈ Finset.Icc 1 m,
      iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) (gridPt n i) -
        iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) 0 =
      iteratedDeriv (k - 1) u₁ (gridPt n i) - iteratedDeriv (k - 1) u₁ 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hlt : (0 : ℝ) < gridPt n i := by rw [gridPt_def]; positivity
      have hkm : k - 1 ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
      have hcd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) u₁ := hu₁.of_le (Nat.cast_le.mpr hkm)
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt (k - 1) hcd (gridPt n i) ⟨hlt.le, le_rfl⟩,
        iteratedDerivWithin_Icc_eq_iteratedDeriv hlt (k - 1) hcd 0 ⟨le_rfl, hlt.le⟩]
  have h2_eq : ∀ k ∈ Finset.Icc 1 m,
      iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) 1 -
        iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) (gridPt n i) =
      iteratedDeriv (k - 1) u₂ 1 - iteratedDeriv (k - 1) u₂ (gridPt n i) := by
    intro k hk
    rcases hi.eq_or_lt with rfl | hi_lt
    · rw [gridPt_self (Nat.ne_of_gt hn)]; simp
    · have hlt : gridPt n i < 1 := by
        rw [gridPt_def, div_lt_one hn_pos]; exact_mod_cast hi_lt
      have hkm : k - 1 ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
      have hcd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) u₂ := hu₂.of_le (Nat.cast_le.mpr hkm)
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt (k - 1) hcd 1 ⟨hlt.le, le_rfl⟩,
        iteratedDerivWithin_Icc_eq_iteratedDeriv hlt (k - 1) hcd (gridPt n i) ⟨le_rfl, hlt.le⟩]
  have hint1 : ∫ t in (0 : ℝ)..gridPt n i,
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
          iteratedDerivWithin m u₁ (Set.Icc 0 (gridPt n i)) t =
      ∫ t in (0 : ℝ)..gridPt n i,
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m u₁ t := by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hlt : (0 : ℝ) < gridPt n i := by rw [gridPt_def]; positivity
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hlt.le] at ht
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt m hu₁ t ht]
  have hint2 : ∫ t in gridPt n i..1,
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
          iteratedDerivWithin m u₂ (Set.Icc (gridPt n i) 1) t =
      ∫ t in gridPt n i..1,
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m u₂ t := by
    rcases hi.eq_or_lt with rfl | hi_lt
    · rw [gridPt_self (Nat.ne_of_gt hn)]; simp
    · have hlt : gridPt n i < 1 := by rw [gridPt_def, div_lt_one hn_pos]; exact_mod_cast hi_lt
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hlt.le] at ht
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt m hu₂ t ht]
  rw [hmain, hint1, hint2]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h1 := h1_eq k hk
  have h2 := h2_eq k hk
  have hcomb : (iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) 1 -
        iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) 0) -
      (iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) (gridPt n i) -
        iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) (gridPt n i)) =
      (iteratedDeriv (k - 1) u₂ 1 - iteratedDeriv (k - 1) u₁ 0) -
      (iteratedDeriv (k - 1) u₂ (gridPt n i) - iteratedDeriv (k - 1) u₁ (gridPt n i)) := by
    linarith
  rw [hcomb]

/-- **Equation `asy_exp1` (Rakshit–Rane 2020, proved directly under standard Lean axioms)**:
for $r \ge 1$, a Green's kernel $M$ of order $2r + 2$, and $\phi \in C^{2r + 2}(\mathbb{R})$,
there exists $C \ge 0$ independent of $n$ and $i$ such that for all $n \ge 1$ and $i \le n$,
$$\Bigl|\bigl(\mathcal{M}\phi(t_i) - \mathcal{M}(\pi_n\phi)(t_i)\bigr) -
  (\mathcal{A}_{2r}\phi)(t_i)\,h^{2r}\Bigr| \le C\, h^{2r + 2}.$$ -/
theorem asymptotic_M_sub_proj_partition {r : ℕ} (hr : 1 ≤ r) (M : GreenKernel2D (2 * r + 2))
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ (2 * r + 2) phi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ (i : ℕ), i ≤ n →
      |((∫ t in (0 : ℝ)..1, M.toFun (gridPt n i) t * phi t) -
          (∫ t in (0 : ℝ)..1, M.toFun (gridPt n i) t * piecewiseLegendreProj r n phi t)) -
        coeffA2r r M phi (gridPt n i) * (gridStep n) ^ (2 * r)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  obtain ⟨Mphi_top, hMphi_top⟩ := (isCompact_Icc.image_of_continuousOn
    (hphi.continuous_iteratedDeriv (2 * r + 2) le_rfl).abs.continuousOn).bddAbove
  set Mtop : ℝ := max Mphi_top 0
  have hMtop_nn : 0 ≤ Mtop := le_max_right _ _
  have hMtop : ∀ y ∈ unitIcc, |iteratedDeriv (2 * r + 2) phi y| ≤ Mtop := fun y hy ↦
    (hMphi_top ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hB_exists : ∀ p ∈ Finset.Ico r (2 * r + 2),
      ∃ B ≥ 0, ∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
        |iteratedDeriv (2 * r + 2 - p) (fun u ↦ M.lower s u * iteratedDeriv p phi u) t| ≤ B ∧
        |iteratedDeriv (2 * r + 2 - p) (fun u ↦ M.upper s u * iteratedDeriv p phi u) t| ≤ B ∧
        |iteratedDeriv (2 * r + 1 - p) (fun u ↦ M.lower s u * iteratedDeriv p phi u) t| ≤ B ∧
        |iteratedDeriv (2 * r + 1 - p) (fun u ↦ M.upper s u * iteratedDeriv p phi u) t| ≤ B := by
    intro p hp
    have hpr := (Finset.mem_Ico.mp hp).1
    have hp_lt := (Finset.mem_Ico.mp hp).2
    let F₁ : ℝ × ℝ → ℝ := fun q ↦ M.lower q.1 q.2 * iteratedDeriv p phi q.2
    let F₂ : ℝ × ℝ → ℝ := fun q ↦ M.upper q.1 q.2 * iteratedDeriv p phi q.2
    have hphi_p : ContDiff ℝ ((2 * r + 2 - p : ℕ) : WithTop ℕ∞) (iteratedDeriv p phi) :=
      contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
    have hF₁ : ContDiff ℝ ((2 * r + 2 - p : ℕ) : ℕ∞) F₁ :=
      (M.contDiff_lower.of_le (Nat.cast_le.mpr (by omega : 2 * r + 2 - p ≤ 2 * r + 2))).mul
        (hphi_p.comp contDiff_snd)
    have hF₂ : ContDiff ℝ ((2 * r + 2 - p : ℕ) : ℕ∞) F₂ :=
      (M.contDiff_upper.of_le (Nat.cast_le.mpr (by omega : 2 * r + 2 - p ≤ 2 * r + 2))).mul
        (hphi_p.comp contDiff_snd)
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_iteratedDeriv_prod (le_refl _) hF₁
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_iteratedDeriv_prod (le_refl _) hF₂
    obtain ⟨B₃, hB₃_nn, hB₃⟩ :=
      exists_bound_iteratedDeriv_prod (by omega : 2 * r + 1 - p ≤ 2 * r + 2 - p) hF₁
    obtain ⟨B₄, hB₄_nn, hB₄⟩ :=
      exists_bound_iteratedDeriv_prod (by omega : 2 * r + 1 - p ≤ 2 * r + 2 - p) hF₂
    refine ⟨max (max B₁ B₂) (max B₃ B₄), le_max_of_le_left (le_max_of_le_left hB₁_nn),
      fun s hs t ht ↦ ?_⟩
    exact ⟨(hB₁ s hs t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hB₂ s hs t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hB₃ s hs t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB₄ s hs t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  classical
  choose B hB_nn hB using hB_exists
  have hW_bd : ∀ (p : ℕ) (τ : ℝ), τ ∈ unitIcc →
      |∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))| ≤
        (r : ℝ) ^ 2 / (p ! : ℝ) := by
    intro p τ hτ
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) (a := 0) (b := 1)
      (C := (r : ℝ) ^ 2 / (p ! : ℝ)) fun σ hσ ↦ by
        rw [uIoc_of_le zero_le_one] at hσ
        have hσ' := Ioc_subset_Icc_self hσ
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
        have hd : |σ - τ| ^ p ≤ 1 :=
          pow_le_one₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hσ'.1, hτ.2], by linarith [hσ'.2, hτ.1]⟩)
        calc |legendreKernel r σ τ| * (|σ - τ| ^ p / (p ! : ℝ))
            ≤ (r : ℝ) ^ 2 * (1 / (p ! : ℝ)) :=
              mul_le_mul (abs_legendreKernel_le r hσ' hτ)
                (div_le_div_of_nonneg_right hd (Nat.cast_nonneg _))
                (by positivity) (by positivity)
          _ = (r : ℝ) ^ 2 / (p ! : ℝ) := by ring
    simpa [Real.norm_eq_abs] using hbd
  -- Constant `C`: Taylor remainder + Euler-Maclaurin remainders (including `k = m` boundary term)
  set C_tay : ℝ := M.supBound * (((r : ℝ) ^ 2 / ((2 * r + 1)! : ℝ)) * Mtop)
  set C_em : ℝ := ∑ p ∈ (Finset.Ico r (2 * r + 2)).attach,
    (4 * |bernoulliKernelCoeff r (2 * r + 2) p.1| * B p.1 p.2 +
      ((r : ℝ) ^ 2 / (p.1 ! : ℝ)) *
        (Asymptotics.bernoulliPolyBound (2 * r + 2 - p.1) / ((2 * r + 2 - p.1)! : ℝ)) *
        B p.1 p.2)
  have hC_tay_nn : 0 ≤ C_tay := mul_nonneg M.supBound_nonneg (mul_nonneg (by positivity) hMtop_nn)
  have hC_em_nn : 0 ≤ C_em := Finset.sum_nonneg fun p _ ↦
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hB_nn p.1 p.2))
      (mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg _) (Nat.cast_nonneg _)))
        (hB_nn p.1 p.2))
  refine ⟨C_tay + C_em, add_nonneg hC_tay_nn hC_em_nn, fun n hn i hi ↦ ?_⟩
  set s : ℝ := gridPt n i
  have hs : s ∈ unitIcc := gridPt_mem_unitIcc hi
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc.image_of_continuousOn hphi.continuous.abs.continuousOn).bddAbove
  have hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0 := fun t ht ↦ hM0 ⟨t, ht, rfl⟩
  have hint_phi : IntervalIntegrable (fun t ↦ M.toFun s t * phi t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (M.continuousOn_slice_right hs) hphi.continuous.measurable hphi_bdd
  have hint_proj : IntervalIntegrable (fun t ↦ M.toFun s t * piecewiseLegendreProj r n phi t)
      volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (M.continuousOn_slice_right hs) (measurable_piecewiseLegendreProj r n phi)
      fun t ht ↦ abs_piecewiseLegendreProj_le r n hphi_bdd ht
  have hneg_diff :
      (∫ t in (0 : ℝ)..1, M.toFun s t * phi t) -
        (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n phi t) =
      -(∫ t in (0 : ℝ)..1, M.toFun s t * (piecewiseLegendreProj r n phi t - phi t)) := by
    rw [← intervalIntegral.integral_sub hint_phi hint_proj, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hint_sub : IntervalIntegrable
      (fun t ↦ M.toFun s t * (piecewiseLegendreProj r n phi t - phi t)) volume 0 1 := by
    refine (hint_proj.sub hint_phi).congr fun t _ ↦ by ring
  have hcells_sum :
      ∫ t in (0 : ℝ)..1, M.toFun s t * (piecewiseLegendreProj r n phi t - phi t) =
      ∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
        M.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) := by
    rw [integral_unit_eq_sum_cells hn hint_sub]
    have hcell_eq : ∀ j ∈ Finset.range n,
        ∫ t in gridPt n j..gridPt n (j + 1),
          M.toFun s t * (piecewiseLegendreProj r n phi t - phi t) =
        ∫ τ in (0 : ℝ)..1, gridStep n * (M.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
            rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht],
        integral_cell_eq_scaled hn, ← intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl hcell_eq, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun τ _ ↦ by rw [Finset.mul_sum]
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      have hcm_cont : Continuous (cellMap n j) :=
        (continuous_const.add continuous_id).div_const (n : ℝ)
      have hM_c : ContinuousOn (fun τ ↦ M.toFun s (cellMap n j τ)) unitIcc :=
        (M.continuousOn_slice_right hs).comp hcm_cont.continuousOn
          fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
      have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
        ((Polynomial.continuous_legendreProj r _).comp
          ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
      exact (continuousOn_const.mul (hM_c.mul (hP_c.continuousOn.sub
        (hphi.continuous.comp hcm_cont).continuousOn))).intervalIntegrable_of_Icc zero_le_one
  let w : ℕ → ℝ → ℝ := fun p τ ↦
    ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))
  have hw_cont : ∀ p : ℕ, Continuous (w p) := fun p ↦ by
    have hfun : w p = fun τ ↦ ∑ q ∈ Finset.range r,
        Polynomial.shiftedLegendreOrthonormal q τ *
          ∑ k ∈ Finset.range (p + 1),
            ((p.choose k : ℝ) * (-τ) ^ (p - k) / (p ! : ℝ)) *
              (∫ σ in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := by
      ext τ
      dsimp only [w]
      have hexp : (fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ))) =
          fun σ ↦ ∑ q ∈ Finset.range r,
            Polynomial.shiftedLegendreOrthonormal q τ *
              (Polynomial.shiftedLegendreOrthonormal q σ * ((σ - τ) ^ p / (p ! : ℝ))) := by
        ext σ; rw [legendreKernel_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint1 : ∀ q ∈ Finset.range r, IntervalIntegrable
          (fun σ ↦ Polynomial.shiftedLegendreOrthonormal q τ *
            (Polynomial.shiftedLegendreOrthonormal q σ * ((σ - τ) ^ p / (p ! : ℝ)))) volume 0 1 :=
        fun q _ ↦ (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
          (((continuous_id.sub continuous_const).pow p).div_const _))).intervalIntegrable 0 1
      rw [hexp, intervalIntegral.integral_finsetSum hint1]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hbin : ∀ σ : ℝ, Polynomial.shiftedLegendreOrthonormal q σ * ((σ - τ) ^ p / (p ! : ℝ)) =
          ∑ k ∈ Finset.range (p + 1),
            ((p.choose k : ℝ) * (-τ) ^ (p - k) / (p ! : ℝ)) *
              (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := fun σ ↦ by
        rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hbin]
      have hint2 : ∀ k ∈ Finset.range (p + 1), IntervalIntegrable
          (fun σ ↦ ((p.choose k : ℝ) * (-τ) ^ (p - k) / (p ! : ℝ)) *
            (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k)) volume 0 1 := fun k _ ↦
        (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
          (continuous_pow k))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum hint2]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hfun]
    exact continuous_finsetSum _ fun q _ ↦
      (Polynomial.continuous_shiftedLegendreOrthonormal q).mul <|
        continuous_finsetSum _ fun k _ ↦
          (((continuous_const.mul (continuous_neg.pow (p - k))).div_const _).mul continuous_const)
  let T_main : ℝ → ℝ := fun τ ↦
    ∑ p ∈ Finset.Ico r (2 * r + 2),
      w p τ * (gridStep n) ^ p *
        (gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ))
  have hT_main_cont : ContinuousOn T_main unitIcc := by
    refine continuousOn_finsetSum _ fun p hp ↦ ?_
    refine (((hw_cont p).continuousOn.mul continuousOn_const).mul (continuousOn_const.mul ?_))
    refine continuousOn_finsetSum _ fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    exact ((M.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ).mul
        ((hphi.continuous_iteratedDeriv p (by
          have := (Finset.mem_Ico.mp hp).2; exact_mod_cast (by omega : p ≤ 2 * r + 2))).comp
            hcm_cont).continuousOn
  have hA_cont : ContinuousOn (fun τ ↦ gridStep n * ∑ j ∈ Finset.range n,
        M.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) unitIcc := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ ?_)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hM_c := (M.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
    have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
      ((Polynomial.continuous_legendreProj r _).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
    exact hM_c.mul (hP_c.continuousOn.sub (hphi.continuous.comp hcm_cont).continuousOn)
  have h_tay_err :
      |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) -
        (∫ τ in (0 : ℝ)..1, T_main τ)| ≤ C_tay * (gridStep n) ^ (2 * r + 2) := by
    rw [← intervalIntegral.integral_sub (hA_cont.intervalIntegrable_of_Icc zero_le_one)
      (hT_main_cont.intervalIntegrable_of_Icc zero_le_one)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ gridStep n * ∑ j ∈ Finset.range n,
        M.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) - T_main τ)
      (a := 0) (b := 1) (C := C_tay * (gridStep n) ^ (2 * r + 2)) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ' := Ioc_subset_Icc_self hτ
        rw [Real.norm_eq_abs]
        have hrewrite :
            gridStep n * (∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) *
              (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) - T_main τ =
            gridStep n * ∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
                ∑ p ∈ Finset.Ico r (2 * r + 2),
                  w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p) := by
          dsimp only [T_main]
          have hT_swap : ∑ p ∈ Finset.Ico r (2 * r + 2), w p τ * (gridStep n) ^ p *
                (gridStep n * ∑ j ∈ Finset.range n,
                  M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ)) =
              gridStep n * ∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) *
                ∑ p ∈ Finset.Ico r (2 * r + 2),
                  w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hT_swap, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrewrite, abs_mul, abs_of_nonneg (gridStep_nonneg n)]
        have hsum_le : |∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
                ∑ p ∈ Finset.Ico r (2 * r + 2),
                  w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p)| ≤
            (n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.range n, |M.toFun s (cellMap n j τ) *
                ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
                  ∑ p ∈ Finset.Ico r (2 * r + 2),
                    w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p)|
              ≤ ∑ _j ∈ Finset.range n, C_tay * (gridStep n) ^ (2 * r + 2) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_lt := Finset.mem_range.mp hj
                rw [abs_mul]
                have h1 := M.abs_toFun_le_supBound hs (cellMap_mem_unitIcc hj_lt hτ')
                have h2 := abs_cellProj_sub_taylor_le hr (by omega : r ≤ 2 * r + 2) hn hj_lt
                  hphi hMtop hτ'
                simp only [show 2 * r + 2 - 1 = 2 * r + 1 by omega] at h2
                calc |M.toFun s (cellMap n j τ)| *
                      |(cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
                        ∑ p ∈ Finset.Ico r (2 * r + 2),
                          w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p|
                    ≤ M.supBound * (((r : ℝ) ^ 2 / ((2 * r + 1)! : ℝ)) * Mtop *
                        (gridStep n) ^ (2 * r + 2)) :=
                      mul_le_mul h1 h2 (abs_nonneg _) M.supBound_nonneg
                  _ = C_tay * (gridStep n) ^ (2 * r + 2) := by dsimp only [C_tay]; ring
            _ = (n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc gridStep n * |∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) -
                ∑ p ∈ Finset.Ico r (2 * r + 2),
                  w p τ * iteratedDeriv p phi (cellMap n j τ) * (gridStep n) ^ p)|
            ≤ gridStep n * ((n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2))) :=
              mul_le_mul_of_nonneg_left hsum_le (gridStep_nonneg n)
          _ = (gridStep n * (n : ℝ)) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by ring
          _ = C_tay * (gridStep n) ^ (2 * r + 2) := by
              rw [gridStep_def, one_div_mul_cancel hn0, one_mul]
    simpa [Real.norm_eq_abs] using hbd
  have hT_main_eval :
      |(∫ τ in (0 : ℝ)..1, T_main τ) - (-coeffA2r r M phi s * (gridStep n) ^ (2 * r))| ≤
        C_em * (gridStep n) ^ (2 * r + 2) := by
    have hint_p : ∀ p ∈ Finset.Ico r (2 * r + 2), IntervalIntegrable
        (fun τ ↦ w p τ * (gridStep n) ^ p *
          (gridStep n * ∑ j ∈ Finset.range n,
            M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ))) volume 0 1 := by
      intro p hp
      refine (((hw_cont p).continuousOn.mul continuousOn_const).mul
        (continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ ?_))).intervalIntegrable_of_Icc
          zero_le_one
      have hj_lt := Finset.mem_range.mp hj
      have hcm_cont : Continuous (cellMap n j) :=
        (continuous_const.add continuous_id).div_const (n : ℝ)
      exact ((M.continuousOn_slice_right hs).comp hcm_cont.continuousOn
        fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ).mul
          ((hphi.continuous_iteratedDeriv p (by
            have := (Finset.mem_Ico.mp hp).2; exact_mod_cast (by omega : p ≤ 2 * r + 2))).comp
              hcm_cont).continuousOn
    rw [show ∫ τ in (0 : ℝ)..1, T_main τ =
        ∑ p ∈ Finset.Ico r (2 * r + 2), ∫ τ in (0 : ℝ)..1,
          w p τ * (gridStep n) ^ p *
            (gridStep n * ∑ j ∈ Finset.range n,
              M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ)) from
      intervalIntegral.integral_finsetSum hint_p]
    let u₁ : ℕ → ℝ → ℝ := fun p t ↦ M.lower s t * iteratedDeriv p phi t
    let u₂ : ℕ → ℝ → ℝ := fun p t ↦ M.upper s t * iteratedDeriv p phi t
    let Lead : ℕ → ℝ := fun p ↦
      if p < 2 * r then
        bernoulliKernelCoeff r (2 * r) p *
          ((iteratedDeriv (2 * r - p - 1) (u₂ p) 1 - iteratedDeriv (2 * r - p - 1) (u₁ p) 0) -
            (iteratedDeriv (2 * r - p - 1) (u₂ p) s - iteratedDeriv (2 * r - p - 1) (u₁ p) s)) *
          (gridStep n) ^ (2 * r)
      else if p = 2 * r then
        bernoulliKernelCoeff r (2 * r) (2 * r) *
          (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t) *
          (gridStep n) ^ (2 * r)
      else 0
    have hLead_sum : ∑ p ∈ Finset.Ico r (2 * r + 2), Lead p =
        -coeffA2r r M phi s * (gridStep n) ^ (2 * r) := by
      have h_low_zero : ∀ p ∈ Finset.Ico 1 r, bernoulliKernelCoeff r (2 * r) p = 0 := by
        intro p hp
        rw [Finset.mem_Ico] at hp
        rw [bernoulliKernelCoeff_def]
        have hinner : ∀ τ : ℝ,
            ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
              (bernoulliFun (2 * r - p) τ / ((2 * r - p)! : ℝ)) = 0 := fun τ ↦ by
          have heq : (fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
                (bernoulliFun (2 * r - p) τ / ((2 * r - p)! : ℝ))) =
              fun σ ↦ (legendreKernel r σ τ * (σ - τ) ^ p) *
                ((bernoulliFun (2 * r - p) τ / ((2 * r - p)! : ℝ)) / (p ! : ℝ)) := by ext σ; ring
          rw [heq, intervalIntegral.integral_mul_const, integral_legendreKernel_mul_sub_pow hp.2 τ,
            ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
        simp_rw [hinner, intervalIntegral.integral_zero]
      have hsplit1 : Finset.Ico r (2 * r + 2) =
          insert (2 * r + 1) (insert (2 * r) (Finset.Ico r (2 * r))) := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      have h2r1 : Lead (2 * r + 1) = 0 := by
        dsimp only [Lead]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have h2r : Lead (2 * r) =
          bernoulliKernelCoeff r (2 * r) (2 * r) *
            (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t) *
            (gridStep n) ^ (2 * r) := by
        dsimp only [Lead]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by simp)]
      have hmid : ∑ p ∈ Finset.Ico r (2 * r), Lead p =
          (∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
            ((iteratedDeriv (2 * r - p - 1) (u₂ p) 1 - iteratedDeriv (2 * r - p - 1) (u₁ p) 0) -
              (iteratedDeriv (2 * r - p - 1) (u₂ p) s - iteratedDeriv (2 * r - p - 1) (u₁ p) s))) *
            (gridStep n) ^ (2 * r) := by
        have hIcc_split : Finset.Icc 1 (2 * r - 1) = Finset.Ico 1 r ∪ Finset.Ico r (2 * r) := by
          ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico 1 r) (Finset.Ico r (2 * r)) := by
          rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
        have hlow_sum : ∑ p ∈ Finset.Ico 1 r, bernoulliKernelCoeff r (2 * r) p *
              ((iteratedDeriv (2 * r - p - 1) (u₂ p) 1 - iteratedDeriv (2 * r - p - 1) (u₁ p) 0) -
                (iteratedDeriv (2 * r - p - 1) (u₂ p) s -
                  iteratedDeriv (2 * r - p - 1) (u₁ p) s)) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by rw [h_low_zero p hp, zero_mul]
        rw [hIcc_split, Finset.sum_union hdisj, hlow_sum, zero_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_lt := (Finset.mem_Ico.mp hp).2
        dsimp only [Lead]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h]
      rw [h2r1, zero_add, h2r, hmid, coeffA2r_def]
      dsimp only [u₁, u₂]; ring
    rw [← hLead_sum, ← Finset.sum_sub_distrib, ← Finset.sum_attach (Finset.Ico r (2 * r + 2))]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ⟨p, hp⟩ _ ↦ ?_)
    have hpr := (Finset.mem_Ico.mp hp).1
    have hp_lt := (Finset.mem_Ico.mp hp).2
    set m : ℕ := 2 * r + 2 - p
    have hm1 : 1 ≤ m := by omega
    have hphi_p : ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv p phi) :=
      contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
    have hu₁_cd : ContDiff ℝ m (u₁ p) :=
      ((M.contDiff_lower.of_le (Nat.cast_le.mpr (by omega : m ≤ 2 * r + 2))).comp
        (contDiff_const.prodMk contDiff_id)).mul hphi_p
    have hu₂_cd : ContDiff ℝ m (u₂ p) :=
      ((M.contDiff_upper.of_le (Nat.cast_le.mpr (by omega : m ≤ 2 * r + 2))).comp
        (contDiff_const.prodMk contDiff_id)).mul hphi_p
    have hsum_split : ∀ τ ∈ unitIcc,
        ∑ j ∈ Finset.range n, M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ) =
        (∑ j ∈ Finset.Ico 0 i, u₁ p (cellMap n j τ)) +
          (∑ j ∈ Finset.Ico i n, u₂ p (cellMap n j τ)) := by
      intro τ hτ
      have hrange : Finset.range n = Finset.Ico 0 i ∪ Finset.Ico i n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 0 i) (Finset.Ico i n) := by
        rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
      rw [hrange, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hcm := cellMap_mem_cellIcc (j := j) hn hτ
        have hle : cellMap n j τ ≤ s := hcm.2.trans (gridPt_mono n (Nat.succ_le_of_lt hj.2))
        have h0 : 0 ≤ cellMap n j τ := (cellMap_mem_unitIcc (by omega) hτ).1
        dsimp only [u₁]; rw [M.eq_lower h0 hle hs.2]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hcm := cellMap_mem_cellIcc (j := j) hn hτ
        have hge : s ≤ cellMap n j τ := (gridPt_mono n hj.1).trans hcm.1
        have h1 : cellMap n j τ ≤ 1 := (cellMap_mem_unitIcc hj.2 hτ).2
        dsimp only [u₂]; rw [M.eq_upper hs.1 hge h1]
    let Rem : ℝ → ℝ := fun τ ↦
      ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
        ((∫ t in (0 : ℝ)..s,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m (u₁ p) t) +
          (∫ t in s..1,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * iteratedDeriv m (u₂ p) t))
    have hpt_em : ∀ τ ∈ unitIcc,
        w p τ * (gridStep n) ^ p *
          (gridStep n * ∑ j ∈ Finset.range n,
            M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ)) =
        w p τ * (gridStep n) ^ p * (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv p phi t) +
        (∑ k ∈ Finset.Icc 1 m,
          (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
            ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
              (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
            (gridStep n) ^ (p + k)) +
        w p τ * (gridStep n) ^ p * Rem τ := by
      intro τ hτ
      rw [hsum_split τ hτ, extendedEulerMaclaurin_partition_global hm1 hn hi hτ hu₁_cd hu₂_cd]
      have hint_M : (∫ t in (0 : ℝ)..s, u₁ p t) + (∫ t in s..1, u₂ p t) =
          ∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv p phi t := by
        have hcd_p : Continuous (iteratedDeriv p phi) :=
          hphi.continuous_iteratedDeriv p (by exact_mod_cast (by omega : p ≤ 2 * r + 2))
        have hiL : IntervalIntegrable (fun t ↦ M.toFun s t * iteratedDeriv p phi t) volume 0 s :=
          (((M.continuousOn_slice_right hs).mul hcd_p.continuousOn).mono
            (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
        have hiR : IntervalIntegrable (fun t ↦ M.toFun s t * iteratedDeriv p phi t) volume s 1 :=
          (((M.continuousOn_slice_right hs).mul hcd_p.continuousOn).mono
            (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
        rw [← integral_add_adjacent_intervals hiL hiR]
        congr 1
        · refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hs.1] at ht; dsimp only [u₁]; rw [M.eq_lower ht.1 ht.2 hs.2]
        · refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hs.2] at ht; dsimp only [u₂]; rw [M.eq_upper hs.1 ht.1 ht.2]
      rw [hint_M]
      have hmul_sum :
          w p τ * (gridStep n) ^ p *
            ∑ k ∈ Finset.Icc 1 m, (bernoulliFun k τ / (k ! : ℝ)) *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ k =
          ∑ k ∈ Finset.Icc 1 m,
            (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ (p + k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      dsimp only [Rem, s] at *
      linear_combination hmul_sum
    have hcoeff_0 : ∫ τ in (0 : ℝ)..1, w p τ = bernoulliKernelCoeff r p p := by
      rw [bernoulliKernelCoeff_def]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [w]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp [bernoulliFun_zero]
    have hcoeff_k : ∀ k : ℕ, ∫ τ in (0 : ℝ)..1, w p τ * (bernoulliFun k τ / (k ! : ℝ)) =
        bernoulliKernelCoeff r (p + k) p := fun k ↦ by
      rw [bernoulliKernelCoeff_def]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [w]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [Nat.add_sub_cancel_left]
    let BdyTop : ℝ :=
      bernoulliKernelCoeff r (2 * r + 2) p *
        ((iteratedDeriv (m - 1) (u₂ p) 1 - iteratedDeriv (m - 1) (u₁ p) 0) -
          (iteratedDeriv (m - 1) (u₂ p) s - iteratedDeriv (m - 1) (u₁ p) s)) *
        (gridStep n) ^ (2 * r + 2)
    have hrem_eq :
        (∫ τ in (0 : ℝ)..1, w p τ * (gridStep n) ^ p *
          (gridStep n * ∑ j ∈ Finset.range n,
            M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ))) - Lead p =
        BdyTop + ∫ τ in (0 : ℝ)..1, w p τ * (gridStep n) ^ p * Rem τ := by
      have hi1 : IntervalIntegrable
          (fun τ ↦ w p τ * (gridStep n) ^ p *
            (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv p phi t)) volume 0 1 :=
        (((hw_cont p).mul continuous_const).mul continuous_const).intervalIntegrable 0 1
      have hi2_k : ∀ k ∈ Finset.Icc 1 m, IntervalIntegrable
          (fun τ ↦ (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
            ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
              (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
            (gridStep n) ^ (p + k)) volume 0 1 := fun k _ ↦
        ((((hw_cont p).mul ((continuous_bernoulliFun k).div_const _)).mul continuous_const).mul
          continuous_const).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun τ ↦ ∑ k ∈ Finset.Icc 1 m,
            (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ (p + k)) volume 0 1 :=
        (continuous_finsetSum _ fun k _ ↦
          (((hw_cont p).mul ((continuous_bernoulliFun k).div_const _)).mul
            continuous_const).mul continuous_const).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable (fun τ ↦ w p τ * (gridStep n) ^ p * Rem τ) volume 0 1 := by
        have heq_rem : ∀ τ ∈ unitIcc,
            w p τ * (gridStep n) ^ p * Rem τ =
            (w p τ * (gridStep n) ^ p *
              (gridStep n * ∑ j ∈ Finset.range n,
                M.toFun s (cellMap n j τ) * iteratedDeriv p phi (cellMap n j τ))) -
            (w p τ * (gridStep n) ^ p * (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv p phi t) +
              ∑ k ∈ Finset.Icc 1 m,
                (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
                  ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                    (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
                  (gridStep n) ^ (p + k)) := fun τ hτ ↦ by linarith [hpt_em τ hτ]
        exact ((hint_p p hp).sub (hi1.add hi2)).congr fun τ hτ ↦
          (heq_rem τ (by rw [uIoc_of_le zero_le_one] at hτ; exact Ioc_subset_Icc_self hτ)).symm
      rw [intervalIntegral.integral_congr fun τ hτ ↦
            hpt_em τ (by rwa [uIcc_of_le zero_le_one] at hτ),
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hcoeff_0,
        intervalIntegral.integral_finsetSum hi2_k]
      have hsum_simp :
          ∑ k ∈ Finset.Icc 1 m, ∫ τ in (0 : ℝ)..1,
            (w p τ * (bernoulliFun k τ / (k ! : ℝ))) *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ (p + k) =
          BdyTop + ∑ k ∈ Finset.Ico 1 m,
            bernoulliKernelCoeff r (p + k) p *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ (p + k) := by
        have hIcc_m : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        congr 1
        · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
            hcoeff_k m, show p + m = 2 * r + 2 by omega]
        · refine Finset.sum_congr rfl fun k _ ↦ by
            rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
              hcoeff_k k]
      rw [hsum_simp]
      have hlead_match :
          bernoulliKernelCoeff r p p * (gridStep n) ^ p *
            (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv p phi t) +
          ∑ k ∈ Finset.Ico 1 m,
            bernoulliKernelCoeff r (p + k) p *
              ((iteratedDeriv (k - 1) (u₂ p) 1 - iteratedDeriv (k - 1) (u₁ p) 0) -
                (iteratedDeriv (k - 1) (u₂ p) s - iteratedDeriv (k - 1) (u₁ p) s)) *
              (gridStep n) ^ (p + k) = Lead p := by
        by_cases hp2r : p < 2 * r
        · have h0_zero : bernoulliKernelCoeff r p p = 0 :=
            bernoulliKernelCoeff_eq_zero_of_lt_two_mul (by omega) hp2r le_rfl
          rw [h0_zero, zero_mul, zero_mul, zero_add]
          have hmem : 2 * r - p ∈ Finset.Ico 1 m := by rw [Finset.mem_Ico]; omega
          rw [Finset.sum_eq_single (2 * r - p)]
          · have hpm : p + (2 * r - p) = 2 * r := by omega
            rw [hpm]; dsimp only [Lead]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hp2r h]
          · intro k hk hne
            rw [Finset.mem_Ico] at hk
            have hcoeff0 : bernoulliKernelCoeff r (p + k) p = 0 := by
              by_cases hlt : p + k < 2 * r
              · exact bernoulliKernelCoeff_eq_zero_of_lt_two_mul (by omega) hlt (by omega)
              · have hodd : Odd (p + k) := ⟨r, by omega⟩
                exact bernoulliKernelCoeff_eq_zero_of_odd r (p + k) p (by omega) hodd
            rw [hcoeff0, zero_mul, zero_mul]
          · intro h; exact absurd hmem h
        · by_cases hpeq : p = 2 * r
          · subst hpeq
            have hIco_eq : Finset.Ico 1 m = {1} := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
            rw [hIco_eq, Finset.sum_singleton]
            have hodd : bernoulliKernelCoeff r (2 * r + 1) (2 * r) = 0 :=
              bernoulliKernelCoeff_eq_zero_of_odd r (2 * r + 1) (2 * r) (by omega) ⟨r, by omega⟩
            rw [hodd, zero_mul, zero_mul, add_zero]
            dsimp only [Lead]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by simp)]
            ring
          · have hp_val : p = 2 * r + 1 := by omega
            subst hp_val
            have hm_eq : m = 1 := by omega
            rw [hm_eq, Finset.Ico_self, Finset.sum_empty, add_zero]
            have hodd : bernoulliKernelCoeff r (2 * r + 1) (2 * r + 1) = 0 :=
              bernoulliKernelCoeff_eq_zero_of_odd r (2 * r + 1) (2 * r + 1) le_rfl ⟨r, by omega⟩
            rw [hodd, zero_mul, zero_mul]
            dsimp only [Lead]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      linarith
    rw [hrem_eq]
    have hBdyTop_le : |BdyTop| ≤
        4 * |bernoulliKernelCoeff r (2 * r + 2) p| * B p hp * (gridStep n) ^ (2 * r + 2) := by
      dsimp only [BdyTop]
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
      have hbd1 := (hB p hp s hs 1 ⟨zero_le_one, le_rfl⟩).2.2.2
      have hbd2 := (hB p hp s hs 0 ⟨le_rfl, zero_le_one⟩).2.2.1
      have hbd3 := (hB p hp s hs s hs).2.2.2
      have hbd4 := (hB p hp s hs s hs).2.2.1
      have hm_sub : m - 1 = 2 * r + 1 - p := by omega
      have hcomb_bd : |(iteratedDeriv (m - 1) (u₂ p) 1 - iteratedDeriv (m - 1) (u₁ p) 0) -
          (iteratedDeriv (m - 1) (u₂ p) s - iteratedDeriv (m - 1) (u₁ p) s)| ≤ 4 * B p hp := by
        rw [hm_sub]
        have h1 := abs_sub (iteratedDeriv (2 * r + 1 - p) (u₂ p) 1 -
          iteratedDeriv (2 * r + 1 - p) (u₁ p) 0)
          (iteratedDeriv (2 * r + 1 - p) (u₂ p) s - iteratedDeriv (2 * r + 1 - p) (u₁ p) s)
        have h2 := abs_sub (iteratedDeriv (2 * r + 1 - p) (u₂ p) 1)
          (iteratedDeriv (2 * r + 1 - p) (u₁ p) 0)
        have h3 := abs_sub (iteratedDeriv (2 * r + 1 - p) (u₂ p) s)
          (iteratedDeriv (2 * r + 1 - p) (u₁ p) s)
        dsimp only [u₁, u₂] at *
        linarith
      calc |bernoulliKernelCoeff r (2 * r + 2) p| *
            |(iteratedDeriv (m - 1) (u₂ p) 1 - iteratedDeriv (m - 1) (u₁ p) 0) -
              (iteratedDeriv (m - 1) (u₂ p) s - iteratedDeriv (m - 1) (u₁ p) s)| *
            (gridStep n) ^ (2 * r + 2)
          ≤ |bernoulliKernelCoeff r (2 * r + 2) p| * (4 * B p hp) * (gridStep n) ^ (2 * r + 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcomb_bd (abs_nonneg _))
              (pow_nonneg (gridStep_nonneg n) _)
        _ = 4 * |bernoulliKernelCoeff r (2 * r + 2) p| * B p hp * (gridStep n) ^ (2 * r + 2) := by
            ring
    have hRemInt_le : |∫ τ in (0 : ℝ)..1, w p τ * (gridStep n) ^ p * Rem τ| ≤
        ((r : ℝ) ^ 2 / (p ! : ℝ)) *
          (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (gridStep n) ^ (2 * r + 2) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ ↦ w p τ * (gridStep n) ^ p * Rem τ) (a := 0) (b := 1)
        (C := ((r : ℝ) ^ 2 / (p ! : ℝ)) * (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) *
          B p hp * (gridStep n) ^ (2 * r + 2)) fun τ hτ ↦ by
          rw [uIoc_of_le zero_le_one] at hτ
          have hτ' := Ioc_subset_Icc_self hτ
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
          have hRem_bd : |Rem τ| ≤
              (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (gridStep n) ^ m := by
            dsimp only [Rem]
            rw [mul_add]
            have hL := abs_shiftedEulerMaclaurin_remainder_le (m := m) (n := n) (M := B p hp)
              hs.1 τ fun t ht ↦ (hB p hp s hs t ⟨ht.1, ht.2.trans hs.2⟩).1
            have hR := abs_shiftedEulerMaclaurin_remainder_le (m := m) (n := n) (M := B p hp)
              hs.2 τ fun t ht ↦ (hB p hp s hs t ⟨hs.1.trans ht.1, ht.2⟩).2.1
            calc |((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
                    (∫ t in (0 : ℝ)..s, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
                      iteratedDeriv m (u₁ p) t) +
                  ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
                    (∫ t in s..1, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
                      iteratedDeriv m (u₂ p) t)|
                ≤ |((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
                    (∫ t in (0 : ℝ)..s, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
                      iteratedDeriv m (u₁ p) t)| +
                  |((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
                    (∫ t in s..1, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
                      iteratedDeriv m (u₂ p) t)| := abs_add_le _ _
              _ ≤ (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (s - 0) *
                    (gridStep n) ^ m +
                  (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (1 - s) *
                    (gridStep n) ^ m := add_le_add hL hR
              _ = (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (gridStep n) ^ m := by
                  ring
          have hpow : (gridStep n) ^ p * (gridStep n) ^ m = (gridStep n) ^ (2 * r + 2) := by
            rw [← pow_add, show p + m = 2 * r + 2 by omega]
          calc |w p τ| * (gridStep n) ^ p * |Rem τ|
              ≤ ((r : ℝ) ^ 2 / (p ! : ℝ)) * (gridStep n) ^ p *
                ((Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * B p hp * (gridStep n) ^ m) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hW_bd p τ hτ')
                    (pow_nonneg (gridStep_nonneg n) p))
                  hRem_bd (abs_nonneg _) (mul_nonneg (by positivity)
                    (pow_nonneg (gridStep_nonneg n) p))
            _ = ((r : ℝ) ^ 2 / (p ! : ℝ)) * (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) *
                  B p hp * ((gridStep n) ^ p * (gridStep n) ^ m) := by ring
            _ = ((r : ℝ) ^ 2 / (p ! : ℝ)) * (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) *
                  B p hp * (gridStep n) ^ (2 * r + 2) := by rw [hpow]
      simpa [Real.norm_eq_abs] using hbd
    calc |BdyTop + ∫ τ in (0 : ℝ)..1, w p τ * (gridStep n) ^ p * Rem τ|
        ≤ |BdyTop| + |∫ τ in (0 : ℝ)..1, w p τ * (gridStep n) ^ p * Rem τ| := abs_add_le _ _
      _ ≤ 4 * |bernoulliKernelCoeff r (2 * r + 2) p| * B p hp * (gridStep n) ^ (2 * r + 2) +
          ((r : ℝ) ^ 2 / (p ! : ℝ)) * (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) *
            B p hp * (gridStep n) ^ (2 * r + 2) := add_le_add hBdyTop_le hRemInt_le
      _ = (4 * |bernoulliKernelCoeff r (2 * r + 2) p| * B p hp +
          ((r : ℝ) ^ 2 / (p ! : ℝ)) * (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) *
            B p hp) * (gridStep n) ^ (2 * r + 2) := by ring
  -- Combine `hneg_diff`, `hcells_sum`, `h_tay_err`, and `hT_main_eval`!
  rw [hneg_diff, hcells_sum]
  have hneg_abs :
      |-(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) -
        coeffA2r r M phi s * (gridStep n) ^ (2 * r)| =
      |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) -
        (-coeffA2r r M phi s * (gridStep n) ^ (2 * r))| := by
    rw [← abs_neg]; congr 1; ring
  rw [hneg_abs]
  calc |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) -
        (-coeffA2r r M phi s * (gridStep n) ^ (2 * r))|
      ≤ |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          M.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ))) -
          (∫ τ in (0 : ℝ)..1, T_main τ)| +
        |(∫ τ in (0 : ℝ)..1, T_main τ) - (-coeffA2r r M phi s * (gridStep n) ^ (2 * r))| :=
        abs_sub_le _ _ _
    _ ≤ C_tay * (gridStep n) ^ (2 * r + 2) + C_em * (gridStep n) ^ (2 * r + 2) :=
        add_le_add h_tay_err hT_main_eval
    _ = (C_tay + C_em) * (gridStep n) ^ (2 * r + 2) := by ring

end Papers.arxiv_2012_08879

