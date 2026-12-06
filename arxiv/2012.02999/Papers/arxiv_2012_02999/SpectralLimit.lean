module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Desmond J. Higham, Vanni
   Noferini, "A Theory for Backtrack-Downweighted Walks", arXiv:2012.02999v1,
   https://arxiv.org/abs/2012.02999v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Papers.arxiv_2012_02999.StarKatz

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Block Companion Spectral Radius and Star-Graph Sharpness Threshold

This module formalizes the first half of Section 6 (lines 1023–1101) of
Francesca Arrigo, Desmond J. Higham, and Vanni Noferini, *A Theory for Backtrack-Downweighted
Walks* (`btdws_arxiv.tex`, `arXiv:2012.02999v1`), covering:

1. **The $3n \times 3n$ block companion matrix and state-column recurrence**:
   `Papers.arxiv_2012_02999.btdwBlockMatrix` defines the `Fin 3 × V` block companion matrix
   $Z(\theta)$ over any commutative ring `R`, with `_def`, `@[simp, grind =]` entry evaluation,
   ring-homomorphism functoriality `Papers.arxiv_2012_02999.map_btdwBlockMatrix`, boundary
   specializations at $\theta = 1$ and $\theta = 0$, and blockwise matrix-vector action.
   `btdwStateCol` packages consecutive walk matrices $[Q_k; Q_{k+1}; Q_{k+2}]$
   into a `(Fin 3 × V) × V` matrix satisfying
   `btdwBlockMatrix D θ * btdwStateCol D θ k = btdwStateCol D θ (k + 1)` and
   `btdwStateCol D θ k = btdwBlockMatrix D θ ^ k * btdwStateCol D θ 0`.
2. **Spectral-radius convergence bound (Theorem 6.1)**:
   using Gelfand's $\ell^1$ operator-norm power decay on `btdwBlockMatrix D θ`,
   `Papers.arxiv_2012_02999.summable_btdw_of_abs_mul_realSpectralRadius_lt_one` establishes
   summability of `∑ k, α ^ k • Q_k(D; θ)` whenever `|α| * ρ(Z) < 1`, yielding both the
   positive-radius attenuation bound `0 ≤ α < ρ(Z)⁻¹` and the universal radius inequality
   `(ENNReal.ofReal ρ(Z))⁻¹ ≤ btdwRadius D θ`.
3. **Star-graph radius of convergence and spectral sharpness threshold (Remark 6.2)**:
   on any symmetric digraph `D`, `[1, 1 - θ, (1 - θ)^2]` is an eigenvector of `Z(θ)` with
   eigenvalue `1 - θ`, forcing `|1 - θ| ≤ ρ(Z)`. On `SimpleGraph.starGraph (0 : Fin (m + 1))`
   with `m ≥ 1` and `θ ∈ [0, 1]`, `Papers.arxiv_2012_02999.btdwRadius_starGraph` gives the exact
   convergence radius `(ENNReal.ofReal (Real.sqrt (θ * (θ + m - 1))))⁻¹`, and
   `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph` proves
   `ρ(Z) = max (1 - θ) (Real.sqrt (θ * (θ + m - 1)))`. Consequently,
   `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph` establishes
   strict spectral non-sharpness for `0 ≤ θ < 1 / (m + 1)`,
   `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le` proves
   sharpness for `1 / (m + 1) ≤ θ ≤ 1`, and
   `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_iff` gives the
   complete equivalence `(ENNReal.ofReal ρ(Z))⁻¹ = btdwRadius ↔ 1 / (m + 1) ≤ θ`, paired with
   concrete `Fin 4` non-sharp (`θ = 1 / 10`) and sharp (`θ = 1 / 2`) witnesses.

## Main declarations

- `Papers.arxiv_2012_02999.btdwBlockMatrix`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_apply`,
  `Papers.arxiv_2012_02999.map_btdwBlockMatrix`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_one_left`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_zero_left`
- `Papers.arxiv_2012_02999.btdwStateCol`, `Papers.arxiv_2012_02999.btdwStateCol_apply`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_mul_btdwStateCol`,
  `Papers.arxiv_2012_02999.btdwStateCol_eq_pow_mul`,
  `Papers.arxiv_2012_02999.pow_smul_btdwStateCol`
- `Papers.arxiv_2012_02999.summable_btdw_of_abs_mul_realSpectralRadius_lt_one`,
  `Papers.arxiv_2012_02999.summable_btdw_of_lt_inv_realSpectralRadius`,
  `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_le_btdwRadius`
- `Papers.arxiv_2012_02999.btdwBlockMatrix_mulVec_one_sub_const`,
  `Papers.arxiv_2012_02999.abs_one_sub_le_realSpectralRadius_of_isSymmetric`,
  `Papers.arxiv_2012_02999.btdwRadius_starGraph`,
  `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph`,
  `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph`,
  `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph_le_sqrt_eta`,
  `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta`,
  `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le`,
  `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_iff`,
  `Papers.arxiv_2012_02999.starGraph_fin4_one_tenth_nonSharp`,
  `Papers.arxiv_2012_02999.starGraph_fin4_one_half_sharp`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 6 (lines 1023–1101):
    - Block companion matrix (Eq. (18), lines 1026–1043) and state-column iteration
      (lines 1057–1073): `Papers.arxiv_2012_02999.btdwBlockMatrix`,
      `Papers.arxiv_2012_02999.btdwStateCol`,
      `Papers.arxiv_2012_02999.btdwBlockMatrix_mul_btdwStateCol`,
      `Papers.arxiv_2012_02999.btdwStateCol_eq_pow_mul`,
      `Papers.arxiv_2012_02999.pow_smul_btdwStateCol`.
    - Spectral convergence bound (Theorem 6.1, lines 1046–1082):
      `Papers.arxiv_2012_02999.summable_btdw_of_abs_mul_realSpectralRadius_lt_one`,
      `Papers.arxiv_2012_02999.summable_btdw_of_lt_inv_realSpectralRadius`,
      `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_le_btdwRadius`.
    - Star-graph radius and spectral sharpness threshold (Remark 6.2, lines 1084–1101):
      `Papers.arxiv_2012_02999.btdwBlockMatrix_mulVec_one_sub_const`,
      `Papers.arxiv_2012_02999.abs_one_sub_le_realSpectralRadius_of_isSymmetric`,
      `Papers.arxiv_2012_02999.btdwRadius_starGraph`,
      `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph`,
      `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph`,
      `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph_le_sqrt_eta`,
      `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta`,
      `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le`,
      `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_iff`,
      `Papers.arxiv_2012_02999.starGraph_fin4_one_tenth_nonSharp`,
      `Papers.arxiv_2012_02999.starGraph_fin4_one_half_sharp`.

## Source clarifications

1. **Cross-reference typo in Remark 6.2 (line 1088)**:
   Line 1088 writes "although the bound $1/\rho(Z)$ in Theorem 6.3 will generally be
   sharp, there exist cases where this is not so", citing Theorem 6.3 instead
   of Theorem 6.1, where the bound $\alpha < 1/\rho(Z)$ is established.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### 1. Block Companion Matrix `btdwBlockMatrix` and Walk State Column `btdwStateCol` -/

section MapHelpers

private lemma map_one_apply_aux {V : Type*} [DecidableEq V] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : V) :
    f ((1 : Matrix V V R) u v) = (1 : Matrix V V S) u v := by
  simp only [Matrix.one_apply]
  split_ifs <;> simp

private lemma map_adjMatrix_apply_aux {V : Type*} (D : Digraph V) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (u v : V) :
    f (D.adjMatrix R u v) = D.adjMatrix S u v := by
  classical
  simp only [Digraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma map_recipAdjMatrix_apply_aux {V : Type*} (D : Digraph V) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (u v : V) :
    f (D.recipAdjMatrix R u v) = D.recipAdjMatrix S u v := by
  classical
  simp only [Digraph.recipAdjMatrix_apply]
  split_ifs <;> simp

private lemma map_returnDegMatrix_apply_aux {V : Type*} [Fintype V] (D : Digraph V) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (u v : V) :
    f (D.returnDegMatrix R u v) = D.returnDegMatrix S u v := by
  by_cases huv : u = v
  · subst huv
    rw [Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse,
      Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse, map_natCast]
  · rw [D.returnDegMatrix_apply_of_ne _ huv, D.returnDegMatrix_apply_of_ne _ huv, map_zero]

end MapHelpers

section BlockMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `3n × 3n` block companion matrix `Z(θ)` indexed by `Fin 3 × V` over a commutative ring `R`,
with superdiagonal identity blocks `(0, 1) = 1` and `(1, 2) = 1`, bottom row blocks
`(2, 0) = -((1 - θ) ^ 2) • (A - S)`, `(2, 1) = (1 - θ) • ((1 - θ) • 1 - Δ)`, and `(2, 2) = A`,
and zero blocks elsewhere. -/
noncomputable def btdwBlockMatrix (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    Matrix (Fin 3 × V) (Fin 3 × V) R :=
  Matrix.of fun p q ↦
    match p.1.1, q.1.1 with
    | 0, 1 => (1 : Matrix V V R) p.2 q.2
    | 1, 2 => (1 : Matrix V V R) p.2 q.2
    | 2, 0 => (-((1 - θ) ^ 2) • (D.adjMatrix R - D.recipAdjMatrix R)) p.2 q.2
    | 2, 1 => ((1 - θ) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) p.2 q.2
    | 2, 2 => D.adjMatrix R p.2 q.2
    | _, _ => 0

/-- Definitional unfolding of `BTDW.btdwBlockMatrix`. -/
lemma btdwBlockMatrix_def (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwBlockMatrix D θ =
      Matrix.of fun p q ↦
        match p.1.1, q.1.1 with
        | 0, 1 => (1 : Matrix V V R) p.2 q.2
        | 1, 2 => (1 : Matrix V V R) p.2 q.2
        | 2, 0 => (-((1 - θ) ^ 2) • (D.adjMatrix R - D.recipAdjMatrix R)) p.2 q.2
        | 2, 1 => ((1 - θ) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) p.2 q.2
        | 2, 2 => D.adjMatrix R p.2 q.2
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `BTDW.btdwBlockMatrix` across all `Fin 3 × V` block coordinates. -/
@[simp, grind =] theorem btdwBlockMatrix_apply (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (p q : Fin 3 × V) :
    btdwBlockMatrix D θ p q =
      match p.1.1, q.1.1 with
      | 0, 1 => (1 : Matrix V V R) p.2 q.2
      | 1, 2 => (1 : Matrix V V R) p.2 q.2
      | 2, 0 => (-((1 - θ) ^ 2) • (D.adjMatrix R - D.recipAdjMatrix R)) p.2 q.2
      | 2, 1 => ((1 - θ) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) p.2 q.2
      | 2, 2 => D.adjMatrix R p.2 q.2
      | _, _ => 0 := rfl

/-- Ring homomorphisms commute entrywise with `BTDW.btdwBlockMatrix`. -/
theorem map_btdwBlockMatrix (D : Digraph V) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (θ : R) :
    (btdwBlockMatrix D θ).map f = btdwBlockMatrix D (f θ) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.map_apply, btdwBlockMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, map_zero, map_neg, map_mul, map_sub, map_pow, map_one,
      map_one_apply_aux f, map_adjMatrix_apply_aux D f, map_recipAdjMatrix_apply_aux D f,
      map_returnDegMatrix_apply_aux D f]

/-- At `θ = 1`, the `(2, 0)` and `(2, 1)` penalty blocks of `btdwBlockMatrix` vanish. -/
theorem btdwBlockMatrix_one_left (D : Digraph V) (R : Type*) [CommRing R] :
    btdwBlockMatrix D (1 : R) =
      Matrix.of fun p q ↦
        match p.1.1, q.1.1 with
        | 0, 1 => (1 : Matrix V V R) p.2 q.2
        | 1, 2 => (1 : Matrix V V R) p.2 q.2
        | 2, 2 => D.adjMatrix R p.2 q.2
        | _, _ => 0 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  fin_cases a <;> fin_cases b <;> simp

/-- At `θ = 0`, `btdwBlockMatrix` specializes to the nonbacktracking Bowen–Lanford block companion
matrix with bottom blocks `-(A - S)`, `1 - Δ`, and `A`. -/
theorem btdwBlockMatrix_zero_left (D : Digraph V) (R : Type*) [CommRing R] :
    btdwBlockMatrix D (0 : R) =
      Matrix.of fun p q ↦
        match p.1.1, q.1.1 with
        | 0, 1 => (1 : Matrix V V R) p.2 q.2
        | 1, 2 => (1 : Matrix V V R) p.2 q.2
        | 2, 0 => (-(D.adjMatrix R - D.recipAdjMatrix R)) p.2 q.2
        | 2, 1 => (1 - D.returnDegMatrix R) p.2 q.2
        | 2, 2 => D.adjMatrix R p.2 q.2
        | _, _ => 0 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  fin_cases a <;> fin_cases b <;> simp

/-- Action of `btdwBlockMatrix D θ` on block `0` of a vector `v : Fin 3 × V → R`. -/
@[simp] theorem btdwBlockMatrix_mulVec_zero (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (v : Fin 3 × V → R) (u : V) :
    (btdwBlockMatrix D θ *ᵥ v) (0, u) = v (1, u) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply]

/-- Action of `btdwBlockMatrix D θ` on block `1` of a vector `v : Fin 3 × V → R`. -/
@[simp] theorem btdwBlockMatrix_mulVec_one (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (v : Fin 3 × V → R) (u : V) :
    (btdwBlockMatrix D θ *ᵥ v) (1, u) = v (2, u) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply]

/-- Action of `btdwBlockMatrix D θ` on block `2` of a vector `v : Fin 3 × V → R`. -/
theorem btdwBlockMatrix_mulVec_two (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (v : Fin 3 × V → R) (u : V) :
    (btdwBlockMatrix D θ *ᵥ v) (2, u) =
      (-((1 - θ) ^ 2) • ((D.adjMatrix R - D.recipAdjMatrix R) *ᵥ fun w ↦ v (0, w)) +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *ᵥ fun w ↦ v (1, w)) +
        D.adjMatrix R *ᵥ fun w ↦ v (2, w)) u := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue,
    btdwBlockMatrix_apply, Fin.val_two, Fin.val_zero, Fin.val_one, Matrix.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, mul_sum, neg_mul, mul_assoc]

end BlockMatrix

section StateColDef
variable {V : Type*} [Fintype V]

/-- The `3n × n` vertical state-column block matrix stacking `Q_k(D; θ)`, `Q_{k+1}(D; θ)`, and
`Q_{k+2}(D; θ)` along `Fin 3 × V`. -/
noncomputable def btdwStateCol (D : Digraph V) {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    Matrix (Fin 3 × V) V R :=
  Matrix.of fun p v ↦ D.backtrackWalkMatrix θ (k + p.1.1) p.2 v

/-- Definitional unfolding of `BTDW.btdwStateCol`. -/
lemma btdwStateCol_def (D : Digraph V) {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    btdwStateCol D θ k = Matrix.of fun p v ↦ D.backtrackWalkMatrix θ (k + p.1.1) p.2 v := rfl

/-- Entrywise evaluation of `BTDW.btdwStateCol`. -/
@[simp, grind =] theorem btdwStateCol_apply (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (k : ℕ) (p : Fin 3 × V) (v : V) :
    btdwStateCol D θ k p v = D.backtrackWalkMatrix θ (k + p.1.1) p.2 v := rfl

end StateColDef

section StateColRecurrence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-step block companion transition: left-multiplying `btdwStateCol D θ k` by
`btdwBlockMatrix D θ` advances the walk-matrix triple from `k` to `k + 1`. -/
theorem btdwBlockMatrix_mul_btdwStateCol (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (k : ℕ) :
    btdwBlockMatrix D θ * btdwStateCol D θ k = btdwStateCol D θ (k + 1) := by
  ext ⟨a, u⟩ v
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases a
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, show k + 1 + 1 = k + 2 by omega]
  · have hrec := congrArg (fun M : Matrix V V R ↦ M u v) (D.backtrackWalkMatrix_add_three_left θ k)
    simp only [Fin.isValue, Fin.val_two, Fin.val_zero, Fin.val_one, btdwBlockMatrix_apply,
      btdwStateCol_apply, Nat.add_zero, show k + 1 + 2 = k + 3 by omega]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, mul_sum, neg_mul, mul_assoc] at hrec ⊢
    rw [sum_neg_distrib, hrec]
    abel

/-- Iterated block companion identity: `btdwStateCol D θ k` equals `btdwBlockMatrix D θ ^ k`
multiplied on the right by the initial state matrix `btdwStateCol D θ 0`. -/
theorem btdwStateCol_eq_pow_mul (D : Digraph V) {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    btdwStateCol D θ k = btdwBlockMatrix D θ ^ k * btdwStateCol D θ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← btdwBlockMatrix_mul_btdwStateCol D θ k, ih, ← Matrix.mul_assoc, ← pow_succ']

/-- Attenuation-scaled block companion power identity:
`α ^ k • btdwStateCol D θ k = (α • btdwBlockMatrix D θ) ^ k * btdwStateCol D θ 0`. -/
theorem pow_smul_btdwStateCol (D : Digraph V) {R : Type*} [CommRing R] (θ α : R) (k : ℕ) :
    α ^ k • btdwStateCol D θ k = (α • btdwBlockMatrix D θ) ^ k * btdwStateCol D θ 0 := by
  rw [smul_pow, Matrix.smul_mul, ← btdwStateCol_eq_pow_mul]

end StateColRecurrence

/-! ### 2. Spectral-Radius Convergence Bound (Theorem 6.1) -/

section SpectralRadiusBound
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma abs_apply_le_l1OpNorm_rect {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    |M i j| ≤ M.l1OpNorm := by
  rw [M.l1OpNorm_eq_sup_sum]
  have h1 : ‖M i j‖₊ ≤ ∑ x : m, ‖M x j‖₊ :=
    Finset.single_le_sum (f := fun x : m ↦ ‖M x j‖₊) (fun _ _ ↦ zero_le) (mem_univ i)
  have h2 : (∑ x : m, ‖M x j‖₊) ≤ univ.sup fun c : n ↦ ∑ x : m, ‖M x c‖₊ :=
    Finset.le_sup (f := fun c : n ↦ ∑ x : m, ‖M x c‖₊) (mem_univ j)
  exact (Real.norm_eq_abs (M i j)).symm.trans_le (NNReal.coe_le_coe.mpr (h1.trans h2))

/-- Entrywise bound on `D.backtrackWalkMatrix θ k` via the `ℓ¹` operator norm of
`btdwBlockMatrix D θ ^ k` and `btdwStateCol D θ 0`. -/
theorem abs_backtrackWalkMatrix_le_l1OpNorm_pow (D : Digraph V) (θ : ℝ) (k : ℕ) (u v : V) :
    |D.backtrackWalkMatrix θ k u v| ≤
      (btdwBlockMatrix D θ ^ k).l1OpNorm * (btdwStateCol D θ 0).l1OpNorm := by
  have hentry : |D.backtrackWalkMatrix θ k u v| ≤ (btdwStateCol D θ k).l1OpNorm := by
    simpa only [btdwStateCol_apply, Fin.val_zero, Nat.add_zero] using
      abs_apply_le_l1OpNorm_rect (btdwStateCol D θ k) (0, u) v
  refine hentry.trans ?_
  rw [btdwStateCol_eq_pow_mul D θ k]
  exact Matrix.l1OpNorm_mul_le (btdwBlockMatrix D θ ^ k) (btdwStateCol D θ 0)

/-- **Spectral convergence bound**: whenever `|α| * (btdwBlockMatrix D θ).realSpectralRadius < 1`,
the backtrack-downweighted walk generating series `∑ k, α ^ k • D.backtrackWalkMatrix θ k` is
summable in `Matrix V V ℝ`. -/
theorem summable_btdw_of_abs_mul_realSpectralRadius_lt_one {D : Digraph V} {θ α : ℝ}
    (hα : |α| * (btdwBlockMatrix D θ).realSpectralRadius < 1) :
    Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k := by
  let Z := btdwBlockMatrix D θ
  let r : ℝ := Z.realSpectralRadius
  have hr0 : 0 ≤ r := Z.realSpectralRadius_nonneg
  have hden : 0 < |α| + 1 := by positivity
  let δ : ℝ := (1 - |α| * r) / (|α| + 1)
  have hδ : 0 < δ := div_pos (by linarith) hden
  let p : ℝ := r + δ
  have hp_gt : r < p := by dsimp only [p]; linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := Z.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hp_gt
  let q : ℝ := |α| * p
  have hq0 : 0 ≤ q := mul_nonneg (abs_nonneg α) hp0
  have hmul_δ : (|α| + 1) * δ = 1 - |α| * r := mul_div_cancel₀ (1 - |α| * r) hden.ne'
  have hq1 : q < 1 := by
    have hsub : 1 - q = δ := by dsimp only [q, p]; linarith
    linarith
  let C : ℝ := (btdwStateCol D θ 0).l1OpNorm
  have hC0 : 0 ≤ C := (btdwStateCol D θ 0).l1OpNorm_nonneg
  rw [summable_btdw_iff_forall_entry]
  intro u v
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C) ?_
  filter_upwards [eventually_ge_atTop N₀] with k hk
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |α| ^ k * |D.backtrackWalkMatrix θ k u v|
      ≤ |α| ^ k * ((Z ^ k).l1OpNorm * C) :=
        mul_le_mul_of_nonneg_left (abs_backtrackWalkMatrix_le_l1OpNorm_pow D θ k u v)
          (pow_nonneg (abs_nonneg α) k)
    _ ≤ |α| ^ k * (p ^ k * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hN₀ k hk) hC0)
          (pow_nonneg (abs_nonneg α) k)
    _ = C * q ^ k := by
        dsimp only [q]
        rw [mul_pow]
        ring

/-- Nonnegative-attenuation specialization of the spectral convergence bound: when `0 ≤ α`,
`0 < (btdwBlockMatrix D θ).realSpectralRadius`, and
`α < ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹`, the series
`∑ k, α ^ k • D.backtrackWalkMatrix θ k` is summable. -/
theorem summable_btdw_of_lt_inv_realSpectralRadius {D : Digraph V} {θ α : ℝ}
    (hα0 : 0 ≤ α) (hρ : 0 < (btdwBlockMatrix D θ).realSpectralRadius)
    (hα : α < ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹) :
    Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k := by
  refine summable_btdw_of_abs_mul_realSpectralRadius_lt_one ?_
  rw [abs_of_nonneg hα0]
  calc α * (btdwBlockMatrix D θ).realSpectralRadius
      < ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ *
          (btdwBlockMatrix D θ).realSpectralRadius := mul_lt_mul_of_pos_right hα hρ
    _ = 1 := inv_mul_cancel₀ hρ.ne'

/-- **Spectral lower bound on the radius of convergence**: for every finite digraph `D` and real
parameter `θ`, `(ENNReal.ofReal (btdwBlockMatrix D θ).realSpectralRadius)⁻¹ ≤ btdwRadius D θ`. -/
theorem inv_ofReal_realSpectralRadius_le_btdwRadius (D : Digraph V) (θ : ℝ) :
    (ENNReal.ofReal (btdwBlockMatrix D θ).realSpectralRadius)⁻¹ ≤ btdwRadius D θ := by
  rw [le_btdwRadius_iff_forall_lt_summable_entry]
  intro α hα
  let ρ := (btdwBlockMatrix D θ).realSpectralRadius
  have hρ0 : 0 ≤ ρ := (btdwBlockMatrix D θ).realSpectralRadius_nonneg
  have hlt : |α| * ρ < 1 := by
    rcases hρ0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact zero_lt_one
    · rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hpos)] at hα
      calc |α| * ρ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_right hα hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
  exact (summable_btdw_iff_forall_entry D θ α).mp
    (summable_btdw_of_abs_mul_realSpectralRadius_lt_one hlt)

end SpectralRadiusBound

/-! ### 3. Star-Graph Spectral Sharpness Threshold (Remark 6.2) -/

section StarGraphSharpness

/-- For any symmetric digraph `D` and any `θ` in a commutative ring `R`, the block vector
`[1, (1 - θ) • 1, (1 - θ)^2 • 1]` is a `(1 - θ)`-eigenvector of `btdwBlockMatrix D θ`. -/
theorem btdwBlockMatrix_mulVec_one_sub_const {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) {R : Type*} [CommRing R] (θ : R) :
    let v : Fin 3 × V → R := fun p ↦ (1 - θ) ^ p.1.1
    btdwBlockMatrix D θ *ᵥ v = (1 - θ) • v := by
  intro v
  ext ⟨a, u⟩
  fin_cases a
  · simp [v]
  · simp [v, pow_two]
  · change (btdwBlockMatrix D θ *ᵥ v) (2, u) = ((1 - θ) • v) (2, u)
    rw [btdwBlockMatrix_mulVec_two]
    have hret :
        (D.returnDegMatrix R *ᵥ fun _ : V ↦ (1 : R)) u = (D.adjMatrix R *ᵥ fun _ ↦ 1) u := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have hdiag : ∀ w : V, D.returnDegMatrix R u w * (1 : R) =
           if w = u then D.returnDegMatrix R u u else 0 := fun w ↦ by
        by_cases hwu : w = u
        · subst hwu; simp
        · simp [hwu, Ne.symm hwu]
      simp_rw [hdiag, sum_ite_eq']
      simp only [mem_univ, ↓reduceIte, mul_one,
        Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse,
        Digraph.isSymmetric_iff_reverse_eq.mp hD, inf_idem, Digraph.sum_adjMatrix_row]
    have hrecip : D.adjMatrix R - D.recipAdjMatrix R = 0 := by
      rw [hD.recipAdjMatrix_eq_adjMatrix, sub_self]
    have hv0 : (fun w ↦ v (0, w)) = fun _ ↦ (1 : R) := by ext w; simp [v]
    have hv1 : (fun w ↦ v (1, w)) = (1 - θ) • fun _ : V ↦ (1 : R) := by ext w; simp [v]
    have hv2 : (fun w ↦ v (2, w)) = (1 - θ) ^ 2 • fun _ : V ↦ (1 : R) := by ext w; simp [v]
    rw [hv0, hv1, hv2, hrecip, Matrix.zero_mulVec, smul_zero, zero_add]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hret, v, Fin.val_two]
    ring

/-- On any nonempty symmetric digraph `D`, `|1 - θ| ≤ (btdwBlockMatrix D θ).realSpectralRadius`. -/
theorem abs_one_sub_le_realSpectralRadius_of_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} (hD : D.IsSymmetric) (θ : ℝ) :
    |1 - θ| ≤ (btdwBlockMatrix D θ).realSpectralRadius := by
  let v : Fin 3 × V → ℝ := fun p ↦ (1 - θ) ^ p.1.1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 (0, Classical.arbitrary V)
    simp [v] at h0
  exact Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne
    (btdwBlockMatrix_mulVec_one_sub_const hD θ)

/-- **Exact star-graph convergence radius**: for every `m ≥ 1` and `θ ∈ [0, 1]`, the
backtrack-downweighted walk generating series on `SimpleGraph.starGraph (0 : Fin (m + 1))` has
radius of convergence `(ENNReal.ofReal (Real.sqrt (θ * (θ + m - 1))))⁻¹`. -/
theorem btdwRadius_starGraph {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    btdwRadius (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ =
      (ENNReal.ofReal (Real.sqrt (θ * (θ + (m : ℝ) - 1))))⁻¹ := by
  let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
  rcases hθ0.eq_or_lt with rfl | hθpos
  · have htop : (ENNReal.ofReal (Real.sqrt (0 * (0 + (m : ℝ) - 1))))⁻¹ = ⊤ := by simp
    rw [htop, eq_top_iff, le_btdwRadius_iff_forall_lt_summable_entry]
    intro α _ i j
    refine summable_of_ne_finset_zero (s := Finset.range 3) fun k hk ↦ ?_
    have hk3 : 3 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    have hz : D.backtrackWalkMatrix (0 : ℝ) k = 0 := by
      rw [Digraph.backtrackWalkMatrix_zero_weight]
      exact nonbacktrackingWalkMatrix_starGraph_eq_zero_of_three_le (0 : Fin (m + 1))
        (Fintype.card_fin (m + 1)) ℝ hk3
    rw [hz, Matrix.zero_apply, mul_zero]
  · have hη_pos : 0 < starEta m θ := starEta_pos hm hθpos
    have hsqrt_pos : 0 < Real.sqrt (starEta m θ) := Real.sqrt_pos.mpr hη_pos
    rw [btdwRadius_starGraph_fin m hm hθpos hθ1, Real.sqrt_inv,
      ENNReal.ofReal_inv_of_pos hsqrt_pos, starEta_def]

/-- **Star-graph spectral non-sharpness**: for every `m ≥ 1` and `0 ≤ θ < 1 / (m + 1)`, the
spectral-radius lower bound `(ENNReal.ofReal ρ(Z))⁻¹` is strictly smaller than `btdwRadius` on
`SimpleGraph.starGraph (0 : Fin (m + 1))`. -/
theorem inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / ((m : ℝ) + 1)) :
    (ENNReal.ofReal
        (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
          θ).realSpectralRadius)⁻¹ <
      btdwRadius (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ := by
  let G := SimpleGraph.starGraph (0 : Fin (m + 1))
  let D := G.toDigraph
  let ρ := (btdwBlockMatrix D θ).realSpectralRadius
  let η : ℝ := θ * (θ + (m : ℝ) - 1)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmul_lt : ((m : ℝ) + 1) * θ < 1 := (lt_div_iff₀' hm_pos).mp hθ
  have hθ_lt_one : θ < 1 := by nlinarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  have hη0 : 0 ≤ η := mul_nonneg hθ0 (by linarith)
  have hη_lt_sq : η < (1 - θ) ^ 2 := by
    have hdiff : (1 - θ) ^ 2 - η = 1 - ((m : ℝ) + 1) * θ := by dsimp only [η]; ring
    linarith
  have hle_ρ : 1 - θ ≤ ρ := by
    simpa [abs_of_pos h1θ_pos] using
      abs_one_sub_le_realSpectralRadius_of_isSymmetric G.isSymmetric_toDigraph θ
  have hinv_le : (ENNReal.ofReal ρ)⁻¹ ≤ ENNReal.ofReal (1 - θ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos h1θ_pos]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle_ρ)
  rw [btdwRadius_starGraph hm hθ0 hθ_lt_one.le]
  change (ENNReal.ofReal ρ)⁻¹ < (ENNReal.ofReal (Real.sqrt η))⁻¹
  refine hinv_le.trans_lt ?_
  rcases hη0.eq_or_lt with h0 | hpos
  · have htop : (ENNReal.ofReal (Real.sqrt η))⁻¹ = ⊤ := by rw [← h0]; simp
    rw [htop]; exact ENNReal.ofReal_lt_top
  · have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hpos
    rw [← ENNReal.ofReal_inv_of_pos hsqrt_pos]
    refine (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hsqrt_pos)).mpr
      ((inv_lt_inv₀ h1θ_pos hsqrt_pos).mpr ?_)
    exact (Real.sqrt_lt_sqrt hpos.le hη_lt_sq).trans_eq (Real.sqrt_sq h1θ_pos.le)

private lemma norm_le_of_mem_spectrum_starGraph_aux {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ
      (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph (θ : ℂ))) :
    ‖lam‖ ≤ max (1 - θ) (Real.sqrt (θ * (θ + (m : ℝ) - 1))) := by
  let G := SimpleGraph.starGraph (0 : Fin (m + 1))
  let D := G.toDigraph
  let η : ℝ := θ * (θ + (m : ℝ) - 1)
  let M : ℝ := max (1 - θ) (Real.sqrt η)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hη0 : 0 ≤ η := mul_nonneg hθ0 (by linarith)
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hM0 : 0 ≤ M := h1θ0.trans (le_max_left _ _)
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp
  · obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    let v₀ : Fin (m + 1) → ℂ := fun i ↦ v (0, i)
    have hv1 : ∀ i : Fin (m + 1), v (1, i) = lam * v₀ i := fun i ↦ by
      simpa [btdwBlockMatrix_mulVec_zero, v₀] using congrFun hv_eig (0, i)
    have hv2 : ∀ i : Fin (m + 1), v (2, i) = lam ^ 2 * v₀ i := fun i ↦ by
      have h := congrFun hv_eig (1, i)
      rw [btdwBlockMatrix_mulVec_one, Pi.smul_apply, smul_eq_mul, hv1 i] at h
      linear_combination h
    have hv0_ne : v₀ ≠ 0 := by
      intro hv0
      apply hv_ne
      ext ⟨a, i⟩
      have hi : v₀ i = 0 := congrFun hv0 i
      fin_cases a
      · exact hi
      · simp [hv1 i, hi]
      · simp [hv2 i, hi]
    have hpencil : ∀ u : Fin (m + 1),
        (lam ^ 2 - (1 - (θ : ℂ)) * (1 - (θ : ℂ) - (G.degree u : ℂ))) * v₀ u =
          lam * (G.adjMatrix ℂ *ᵥ v₀) u := fun u ↦ by
      have h := congrFun hv_eig (2, u)
      rw [btdwBlockMatrix_mulVec_two, Pi.smul_apply, smul_eq_mul, hv2 u] at h
      have hrecip : D.adjMatrix ℂ - D.recipAdjMatrix ℂ = 0 := by
        rw [G.isSymmetric_toDigraph.recipAdjMatrix_eq_adjMatrix, sub_self]
      have hv1_fn : (fun w ↦ v (1, w)) = lam • v₀ := funext hv1
      have hv2_fn : (fun w ↦ v (2, w)) = (lam ^ 2) • v₀ := funext hv2
      rw [hrecip, Matrix.zero_mulVec, smul_zero, zero_add, hv1_fn, hv2_fn, G.adjMatrix_toDigraph,
        Digraph.returnDegMatrix_toDigraph, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_diagonal] at h
      apply mul_left_cancel₀ hlam0
      linear_combination -h
    let S_leaf : ℂ := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), v₀ i
    have hhub : (lam ^ 2 - (1 - (θ : ℂ)) * (1 - (θ : ℂ) - (m : ℂ))) * v₀ 0 = lam * S_leaf := by
      have h0 := hpencil 0
      have hdeg0 : G.degree 0 = m := by
        rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
      have hA0 : (G.adjMatrix ℂ *ᵥ v₀) 0 = S_leaf := by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        have h00 : G.adjMatrix ℂ 0 0 * v₀ 0 = 0 := by simp [G, SimpleGraph.adjMatrix_apply]
        rw [h00, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hi0.symm]
      rwa [hdeg0, hA0] at h0
    have hleaf : ∀ i : Fin (m + 1), i ≠ 0 →
        (lam ^ 2 + (θ : ℂ) * (1 - (θ : ℂ))) * v₀ i = lam * v₀ 0 := fun i hi0 ↦ by
      have hi := hpencil i
      rw [SimpleGraph.degree_starGraph_of_ne_center hi0, Nat.cast_one] at hi
      have hAi : (G.adjMatrix ℂ *ᵥ v₀) i = v₀ 0 := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hi0]
        · intro j _ hj0
          simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hi0, hj0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [hAi] at hi
      linear_combination hi
    have hsum_leaf :
        (lam ^ 2 + (θ : ℂ) * (1 - (θ : ℂ))) * S_leaf = (m : ℂ) * (lam * v₀ 0) := by
      dsimp only [S_leaf]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i hi ↦ hleaf i (Finset.ne_of_mem_erase hi),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hM_1θ : (1 - θ) ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [le_max_left (1 - θ) (Real.sqrt η)]) (le_max_left _ _)
    have hM_η : η ≤ M ^ 2 := by
      rw [← Real.sq_sqrt hη0]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg η, le_max_right (1 - θ) (Real.sqrt η)])
        (le_max_right _ _)
    have hM_prod : θ * (1 - θ) ≤ M ^ 2 := by
      rcases le_total θ (1 - θ) with hle | hle
      · exact (mul_le_mul_of_nonneg_right hle h1θ0).trans (by simpa [sq] using hM_1θ)
      · exact (by nlinarith : θ * (1 - θ) ≤ η).trans hM_η
    have hsq_le : ‖lam‖ ^ 2 ≤ M ^ 2 := by
      by_cases hv00 : v₀ 0 = 0
      · obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hv0_ne
        have hi0 : i ≠ 0 := fun h0 ↦ hi_ne (h0 ▸ hv00)
        have hli := hleaf i hi0
        rw [hv00, mul_zero] at hli
        have hlam2 : lam ^ 2 = -(((θ * (1 - θ) : ℝ) : ℂ)) := by
          rcases mul_eq_zero.mp hli with hfac | hvi
          · push_cast; linear_combination hfac
          · exact absurd hvi hi_ne
        have hnorm2 : ‖lam‖ ^ 2 = θ * (1 - θ) := by
          rw [← norm_pow, hlam2, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hθ0 h1θ0)]
        exact hnorm2.trans_le hM_prod
      · have hquartic :
            ((lam ^ 2 - (((1 - θ) ^ 2 : ℝ) : ℂ)) * (lam ^ 2 - (η : ℂ))) * v₀ 0 = 0 := by
          dsimp only [η]
          push_cast
          linear_combination (lam ^ 2 + (θ : ℂ) * (1 - (θ : ℂ))) * hhub + lam * hsum_leaf
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hquartic).resolve_right hv00) with h1 | h2
        · have hlam2 : lam ^ 2 = (((1 - θ) ^ 2 : ℝ) : ℂ) := sub_eq_zero.mp h1
          have hnorm2 : ‖lam‖ ^ 2 = (1 - θ) ^ 2 := by
            rw [← norm_pow, hlam2, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _)]
          exact hnorm2.trans_le hM_1θ
        · have hlam2 : lam ^ 2 = (η : ℂ) := sub_eq_zero.mp h2
          have hnorm2 : ‖lam‖ ^ 2 = η := by
            rw [← norm_pow, hlam2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
          exact hnorm2.trans_le hM_η
    nlinarith [norm_nonneg lam, hM0]

/-- **Exact block-companion spectral radius on star graphs**: for every `m ≥ 1` and `θ ∈ [0, 1]`,
`(btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ).realSpectralRadius`
equals `max (1 - θ) (Real.sqrt (θ * (θ + m - 1)))`. -/
theorem realSpectralRadius_btdwBlockMatrix_starGraph {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
      θ).realSpectralRadius =
      max (1 - θ) (Real.sqrt (θ * (θ + (m : ℝ) - 1))) := by
  let G := SimpleGraph.starGraph (0 : Fin (m + 1))
  let D := G.toDigraph
  let ρ := (btdwBlockMatrix D θ).realSpectralRadius
  let η : ℝ := θ * (θ + (m : ℝ) - 1)
  let M : ℝ := max (1 - θ) (Real.sqrt η)
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hM0 : 0 ≤ M := h1θ0.trans (le_max_left _ _)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have hof : ENNReal.ofReal ρ ≤ ENNReal.ofReal M := by
      rw [(btdwBlockMatrix D θ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
      refine iSup₂_le fun lam hlam ↦ ?_
      rw [map_btdwBlockMatrix D Complex.ofRealHom θ, Complex.ofRealHom_eq_coe] at hlam
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (norm_le_of_mem_spectrum_starGraph_aux hm hθ0 hθ1 hlam)
    exact (ENNReal.ofReal_le_ofReal_iff hM0).mp hof
  · simpa [abs_of_nonneg h1θ0] using
      abs_one_sub_le_realSpectralRadius_of_isSymmetric G.isSymmetric_toDigraph θ
  · have hinv := inv_ofReal_realSpectralRadius_le_btdwRadius D θ
    rw [btdwRadius_starGraph hm hθ0 hθ1] at hinv
    exact (ENNReal.ofReal_le_ofReal_iff (btdwBlockMatrix D θ).realSpectralRadius_nonneg).mp
      (ENNReal.inv_le_inv.mp hinv)

/-- For `m ≥ 1` and `1 / (m + 1) ≤ θ ≤ 1`, the block-companion spectral radius on
`SimpleGraph.starGraph (0 : Fin (m + 1))` equals `Real.sqrt (θ * (θ + m - 1))`. -/
theorem realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 1 / ((m : ℝ) + 1) ≤ θ) (hθ1 : θ ≤ 1) :
    (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
      θ).realSpectralRadius =
      Real.sqrt (θ * (θ + (m : ℝ) - 1)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hθ0 : 0 ≤ θ := (div_pos zero_lt_one hm_pos).le.trans hθ
  have hmul_ge : 1 ≤ ((m : ℝ) + 1) * θ := (div_le_iff₀' hm_pos).mp hθ
  have hsq_le : (1 - θ) ^ 2 ≤ θ * (θ + (m : ℝ) - 1) := by
    have hdiff : θ * (θ + (m : ℝ) - 1) - (1 - θ) ^ 2 = ((m : ℝ) + 1) * θ - 1 := by ring
    linarith
  rw [realSpectralRadius_btdwBlockMatrix_starGraph hm hθ0 hθ1, max_eq_right_iff]
  exact (Real.sqrt_sq (sub_nonneg.mpr hθ1)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

/-- Upper bound `ρ(Z) ≤ Real.sqrt (θ * (θ + m - 1))` on `SimpleGraph.starGraph (0 : Fin (m + 1))`
for `m ≥ 1` and `1 / (m + 1) ≤ θ ≤ 1`. -/
theorem realSpectralRadius_btdwBlockMatrix_starGraph_le_sqrt_eta {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 1 / ((m : ℝ) + 1) ≤ θ) (hθ1 : θ ≤ 1) :
    (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
      θ).realSpectralRadius ≤
      Real.sqrt (θ * (θ + (m : ℝ) - 1)) :=
  (realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta hm hθ hθ1).le

/-- **Star-graph spectral sharpness above threshold**: for every `m ≥ 1` and
`1 / (m + 1) ≤ θ ≤ 1`, the spectral-radius bound `(ENNReal.ofReal ρ(Z))⁻¹` coincides with
`btdwRadius` on `SimpleGraph.starGraph (0 : Fin (m + 1))`. -/
theorem inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 1 / ((m : ℝ) + 1) ≤ θ) (hθ1 : θ ≤ 1) :
    (ENNReal.ofReal
        (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
          θ).realSpectralRadius)⁻¹ =
      btdwRadius (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ0 : 0 ≤ θ := (div_pos zero_lt_one (by linarith : (0 : ℝ) < (m : ℝ) + 1)).le.trans hθ
  rw [realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta hm hθ hθ1,
    btdwRadius_starGraph hm hθ0 hθ1]

/-- **Sharpness threshold equivalence on star graphs**: for every `m ≥ 1` and `θ ∈ [0, 1]`,
`(ENNReal.ofReal ρ(Z))⁻¹ = btdwRadius` on `SimpleGraph.starGraph (0 : Fin (m + 1))` holds if and
only if `1 / (m + 1) ≤ θ`. -/
theorem inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_iff {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal
        (btdwBlockMatrix (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
          θ).realSpectralRadius)⁻¹ =
      btdwRadius (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ ↔
      1 / ((m : ℝ) + 1) ≤ θ := by
  refine ⟨fun heq ↦ ?_, fun hle ↦
    inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le hm hle hθ.2⟩
  by_contra hlt
  push Not at hlt
  exact (inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph hm hθ.1 hlt).ne heq

/-- Concrete `Fin 4` (`m = 3`, `θ = 1 / 10`) non-sharpness witness on `SimpleGraph.starGraph 0`:
the block companion matrix satisfies `9 / 10 ≤ ρ(Z)`, yet the walk generating series converges at
`α = 3 / 2 > 10 / 9 ≥ ρ(Z)⁻¹` and `(ENNReal.ofReal ρ(Z))⁻¹ < btdwRadius`. -/
theorem starGraph_fin4_one_tenth_nonSharp :
    let D := (SimpleGraph.starGraph (0 : Fin 4)).toDigraph
    9 / 10 ≤ (btdwBlockMatrix D (1 / 10 : ℝ)).realSpectralRadius ∧
      Summable (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k • D.backtrackWalkMatrix (1 / 10 : ℝ) k) ∧
      (ENNReal.ofReal (btdwBlockMatrix D (1 / 10 : ℝ)).realSpectralRadius)⁻¹ <
        btdwRadius D (1 / 10 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_one_sub_le_realSpectralRadius_of_isSymmetric
      (SimpleGraph.starGraph (0 : Fin 4)).isSymmetric_toDigraph (1 / 10 : ℝ)
    norm_num at h; exact h
  · exact summable_btdw_starGraph_fin 3 (θ := 1 / 10) (α := 3 / 2) ⟨by norm_num, by norm_num⟩
      (by rw [starEta_def]; norm_num)
  · exact inv_ofReal_realSpectralRadius_lt_btdwRadius_starGraph (m := 3) (by decide)
      (by norm_num) (by norm_num)

/-- Concrete `Fin 4` (`m = 3`, `θ = 1 / 2 ≥ 1 / 4`) sharpness witness on `SimpleGraph.starGraph 0`:
`ρ(Z) = Real.sqrt (5 / 4)` and `(ENNReal.ofReal ρ(Z))⁻¹ = btdwRadius`. -/
theorem starGraph_fin4_one_half_sharp :
    let D := (SimpleGraph.starGraph (0 : Fin 4)).toDigraph
    (btdwBlockMatrix D (1 / 2 : ℝ)).realSpectralRadius = Real.sqrt (5 / 4) ∧
      (ENNReal.ofReal (btdwBlockMatrix D (1 / 2 : ℝ)).realSpectralRadius)⁻¹ =
        btdwRadius D (1 / 2 : ℝ) := by
  refine ⟨?_, inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_of_le (m := 3) (by decide)
    (by norm_num) (by norm_num)⟩
  have h := realSpectralRadius_btdwBlockMatrix_starGraph_eq_sqrt_eta (m := 3) (by decide)
    (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [h]
  congr 1
  norm_num

end StarGraphSharpness

end Papers.arxiv_2012_02999
