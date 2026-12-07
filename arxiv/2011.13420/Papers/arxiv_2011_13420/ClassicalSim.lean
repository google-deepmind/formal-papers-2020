module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.AngleOptimization
public import Papers.arxiv_2011_13420.ClassicalSimDefs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Classical Simulation of Level-$1$ QAOA and RQAOA

Formalization of Section 4 (`main.tex:671-867`) of `arXiv:2011.13420`:

- Section 4.1 (`main.tex:702-760`): general $2$-local pairwise-commuting Hamiltonians
  `twoLocalHamiltonian`, generalized level-$1$ QAOA states `genQaoa1State` (`main.tex:712`),
  reduced two-qudit density matrix `reducedDensityTwoQudit` (`\rho_{u,v}`), local quantum
  channels `localChannel` (`\mathcal{E}_w`, `main.tex:745`), exact correctness of the
  sequential channel simulation algorithm (`simReducedDensity_eq_reducedDensityTwoQudit`,
  including neighbor-only reduction to at most `d_u + d_v` steps), and the trace expectation
  formula (`genQaoa1Expect_eq_trace`, `main.tex:757`).
- Section 4.2 (`main.tex:783-867`): Fourier-basis representation `fourierEdgeOp`
  (`main.tex:788, 793`), equivalence with `costHamiltonian` via `couplingsToFourier`
  (`main.tex:801`), diagonal matrix elements via `hHat` (`main.tex:805`), exact diagonal Kraus
  operator decomposition (`localChannel_fourier_eq_kraus`, `main.tex:816-820`), two-step
  factored mixer conjugation (`blockRightConj_blockLeftConj_eq`, `main.tex:825-866`), explicit
  `O(k^5 (d_u + d_v))` operation-count bound, and the bridge to Appendix A's
  `energy3FromDensity`.
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix Kronecker

/-! ### Section 4.1: General Algorithm Exactness (`main.tex:702-760`) -/

private theorem exp_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    NormedSpace.exp (A.submatrix e.symm e.symm) =
      (NormedSpace.exp A).submatrix e.symm e.symm := by
  let φ : Matrix ι ι ℂ →+* Matrix κ κ ℂ :=
    { toFun := fun M ↦ M.submatrix e.symm e.symm
      map_one' := by ext i j; simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]
      map_mul' := by
        intro X Y; ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous φ :=
    continuous_matrix fun i j ↦ (continuous_apply_apply (e.symm i) (e.symm j)).comp continuous_id
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp φ hcont A).symm

private theorem exp_one_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix κ κ ℂ) :
    NormedSpace.exp ((1 : Matrix ι ι ℂ) ⊗ₖ A) = (1 : Matrix ι ι ℂ) ⊗ₖ NormedSpace.exp A := by
  let φ : Matrix κ κ ℂ →+* Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun M ↦ (1 : Matrix ι ι ℂ) ⊗ₖ M
      map_one' := by simp
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := by ext p q; simp
      map_add' := fun X Y ↦ by ext p q; simp [mul_add] }
  have hcont : Continuous φ := by
    refine continuous_matrix fun ⟨i, k⟩ ⟨i', k'⟩ ↦ ?_
    change Continuous (fun M : Matrix κ κ ℂ ↦ (1 : Matrix ι ι ℂ) i i' * M k k')
    exact continuous_const.mul (continuous_apply_apply k k')
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp φ hcont A).symm

private theorem exp_kronecker_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι ι ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix κ κ ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let φ : Matrix ι ι ℂ →+* Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun M ↦ M ⊗ₖ (1 : Matrix κ κ ℂ)
      map_one' := by simp
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := by ext p q; simp
      map_add' := fun X Y ↦ by ext p q; simp [add_mul] }
  have hcont : Continuous φ := by
    refine continuous_matrix fun ⟨i, k⟩ ⟨i', k'⟩ ↦ ?_
    change Continuous (fun M : Matrix ι ι ℂ ↦ M i i' * (1 : Matrix κ κ ℂ) k k')
    exact (continuous_apply_apply i i').mul continuous_const
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp φ hcont A).symm

private theorem exp_i_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ) :
    NormedSpace.exp ((I * (γ : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hconj : ((I * (γ : ℂ)) • H)ᴴ = -((I * (γ : ℂ)) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
    congr 1
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hconj,
    ← Matrix.exp_add_of_commute (-((I * (γ : ℂ)) • H)) ((I * (γ : ℂ)) • H)
      (Commute.neg_left (Commute.refl _)),
    neg_add_cancel]
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_zero

private theorem partialTraceRight_one_kronecker_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceRight
        (((1 : Matrix ι ι ℂ) ⊗ₖ U) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ U)ᴴ) =
      Cslib.Quantum.partialTraceRight ρ := by
  have hcyc : ∀ (A : Matrix κ κ ℂ) (σ : Matrix (ι × κ) (ι × κ) ℂ),
      Cslib.Quantum.partialTraceRight (((1 : Matrix ι ι ℂ) ⊗ₖ A) * σ) =
        Cslib.Quantum.partialTraceRight (σ * ((1 : Matrix ι ι ℂ) ⊗ₖ A)) := by
    intro A σ
    ext i i'
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hl : (∑ k : κ, ∑ a : ι, ∑ b : κ,
        ((if i = a then (1 : ℂ) else 0) * A k b) * σ (a, b) (i', k)) =
        ∑ k : κ, ∑ b : κ, A k b * σ (i, b) (i', k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr : (∑ b : κ, ∑ a : ι, ∑ k : κ,
        σ (i, b) (a, k) * ((if a = i' then (1 : ℂ) else 0) * A k b)) =
        ∑ b : κ, ∑ k : κ, σ (i, b) (i', k) * A k b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single i']
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc, hcyc,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU',
    Matrix.one_kronecker_one, Matrix.mul_one]

private theorem partialTraceRight_kronecker_one_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceRight
        ((U ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      U * Cslib.Quantum.partialTraceRight ρ * Uᴴ := by
  ext i i'
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hcol : ∀ k j l,
      (∑ a : ι, ∑ b : κ, U i a * (if k = b then (1 : ℂ) else 0) * ρ (a, b) (j, l)) =
        ∑ a : ι, U i a * ρ (a, k) (j, l) := by
    intro k j l
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol]
  have hrow : ∀ k j,
      (∑ l : κ, (∑ a : ι, U i a * ρ (a, k) (j, l)) * (Uᴴ j i' * if l = k then 1 else 0)) =
        (∑ a : ι, U i a * ρ (a, k) (j, k)) * Uᴴ j i' := by
    intro k j
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

private theorem outer_mulVec {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (Matrix.of fun x y ↦ (U *ᵥ ψ) x * star ((U *ᵥ ψ) y)) =
      U * (Matrix.of fun x y ↦ ψ x * star (ψ y)) * Uᴴ := by
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply]
  simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private theorem liftTwoQudit_swap {n k : ℕ} [NeZero k] (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    liftTwoQudit n k j i (swapMat k * M * (swapMat k)ᴴ) = liftTwoQudit n k i j M := by
  classical
  ext x y
  simp only [liftTwoQudit_apply]
  have hiff : (∀ w : Fin n, w ≠ j → w ≠ i → x w = y w) ↔
      (∀ w : Fin n, w ≠ i → w ≠ j → x w = y w) :=
    ⟨fun h w hi hj ↦ h w hj hi, fun h w hj hi ↦ h w hi hj⟩
  by_cases h : ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h), swapMat_conj_apply]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

private theorem swapMat_conj_isHermitian {k : ℕ} [NeZero k]
    {M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ}
    (hM : M.IsHermitian) : (swapMat k * M * (swapMat k)ᴴ).IsHermitian := by
  change (swapMat k * M * (swapMat k)ᴴ)ᴴ = swapMat k * M * (swapMat k)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.eq,
    Matrix.mul_assoc]

/-- Exact correctness of the sequential simulation algorithm (`main.tex:702-760`): for any
pairwise-commuting, Hermitian, swap-symmetric $2$-local interaction family `C_pair`
(`main.tex:705-709`), and any duplicate-free enumeration `ws` of `Fin n \ {u, v}`,
`simReducedDensity` equals the exact two-qudit reduced density matrix `reducedDensityTwoQudit`. -/
theorem simReducedDensity_eq_reducedDensityTwoQudit {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (hC_herm : ∀ i j, i < j → (C_pair i j).IsHermitian)
    (hC_swap : ∀ i j, i < j → C_pair j i = swapMat k * C_pair i j * (swapMat k)ᴴ)
    (hC_comm : ∀ i₁ j₁ i₂ j₂, i₁ < j₁ → i₂ < j₂ →
      Commute (liftTwoQudit n k i₁ j₁ (C_pair i₁ j₁))
        (liftTwoQudit n k i₂ j₂ (C_pair i₂ j₂)))
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v)
    (ws : List (Fin n)) (hnodup : ws.Nodup)
    (hmem : ∀ w : Fin n, w ∈ ws ↔ w ≠ u ∧ w ≠ v) :
    simReducedDensity C_pair γ u v ws = reducedDensityTwoQudit C_pair γ huv := by
  classical
  let H : Fin n → Fin n → Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
    fun i j ↦ liftTwoQudit n k i j (C_pair i j)
  let Rest := {w : Fin n // w ≠ u ∧ w ≠ v}
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hC_herm_ne : ∀ i j, i ≠ j → (C_pair i j).IsHermitian := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hC_herm i j hlt
    · exact absurd heq hij
    · rw [hC_swap j i hgt]
      exact swapMat_conj_isHermitian (hC_herm j i hgt)
  have hH_sym : ∀ i j, i ≠ j → H j i = H i j := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · dsimp only [H]; rw [hC_swap i j hlt, liftTwoQudit_swap]
    · exact absurd heq hij
    · dsimp only [H]; rw [hC_swap j i hgt, liftTwoQudit_swap]
  have hH_herm : ∀ i j, i ≠ j → (H i j).IsHermitian := by
    intro i j hij
    change (liftTwoQudit n k i j (C_pair i j))ᴴ = liftTwoQudit n k i j (C_pair i j)
    rw [liftTwoQudit_conjTranspose, (hC_herm_ne i j hij).eq]
  have hH_comm : ∀ i₁ j₁ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ → Commute (H i₁ j₁) (H i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ h1 h2
    rcases lt_trichotomy i₁ j₁ with h1lt | h1eq | h1gt <;>
      rcases lt_trichotomy i₂ j₂ with h2lt | h2eq | h2gt
    · exact hC_comm i₁ j₁ i₂ j₂ h1lt h2lt
    · exact absurd h2eq h2
    · rw [← hH_sym i₂ j₂ h2]; exact hC_comm i₁ j₁ j₂ i₂ h1lt h2gt
    · exact absurd h1eq h1
    · exact absurd h1eq h1
    · exact absurd h1eq h1
    · rw [← hH_sym i₁ j₁ h1]; exact hC_comm j₁ i₁ i₂ j₂ h1gt h2lt
    · exact absurd h2eq h2
    · rw [← hH_sym i₁ j₁ h1, ← hH_sym i₂ j₂ h2]; exact hC_comm j₁ i₁ j₂ i₂ h1gt h2gt
  let H_ext : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
    ∑ i ∈ S, ∑ j ∈ S, if i < j then H i j else 0
  let H_list : List (Fin n) → Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
    fun l ↦ ∑ w ∈ l.toFinset, (H u w + H v w)
  have hS_ne : ∀ w ∈ S, w ≠ u ∧ w ≠ v := by
    intro w hw
    have hw1 := Finset.mem_erase.mp hw
    have hw2 := Finset.mem_erase.mp hw1.2
    exact ⟨hw2.1, hw1.1⟩
  have hH_list_comm : ∀ l : List (Fin n), (∀ w ∈ l, w ≠ u ∧ w ≠ v) →
      ∀ i j, i ≠ j → Commute (H i j) (H_list l) := by
    intro l hl i j hij
    refine Commute.sum_right _ _ _ fun w hw ↦ ?_
    have hw' := hl w (List.mem_toFinset.mp hw)
    exact (hH_comm i j u w hij hw'.1.symm).add_right (hH_comm i j v w hij hw'.2.symm)
  have hH_ext_comm : ∀ M, (∀ i j, i ≠ j → Commute (H i j) M) → Commute H_ext M := by
    intro M hM
    refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦ ?_
    split_ifs with hij
    · exact hM i j hij.ne
    · exact Commute.zero_left M
  have htwo_split : twoLocalHamiltonian C_pair = H_ext + (H u v + H_list ws) := by
    have hsplit : ∀ g : Fin n → Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
        ∑ i : Fin n, g i = g u + g v + ∑ w ∈ S, g w := by
      intro g
      have hu' : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
      have hv' : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hu', ← Finset.add_sum_erase _ _ hv', add_assoc]
    have hws_S : ws.toFinset = S := by
      ext w
      rw [List.mem_toFinset, hmem w]
      simp [S, Finset.mem_erase, and_comm]
    rw [twoLocalHamiltonian_eq]
    change (∑ i : Fin n, ∑ j : Fin n, if i < j then H i j else 0) = _
    rw [hsplit]
    simp_rw [hsplit]
    have huu : (if u < u then H u u else 0) = 0 := by simp
    have hvv : (if v < v then H v v else 0) = 0 := by simp
    have huv_sum : (if u < v then H u v else 0) + (if v < u then H v u else 0) = H u v := by
      rcases lt_trichotomy u v with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · exact absurd heq huv
      · simp [hgt, not_lt.mpr hgt.le, hH_sym u v huv]
    have hSu : (∑ w ∈ S, if u < w then H u w else 0) +
        (∑ w ∈ S, if w < u then H w u else 0) = ∑ w ∈ S, H u w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have huw : u ≠ w := (hS_ne w hw).1.symm
      rcases lt_trichotomy u w with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · exact absurd heq huw
      · simp [hgt, not_lt.mpr hgt.le, hH_sym u w huw]
    have hSv : (∑ w ∈ S, if v < w then H v w else 0) +
        (∑ w ∈ S, if w < v then H w v else 0) = ∑ w ∈ S, H v w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hvw : v ≠ w := (hS_ne w hw).2.symm
      rcases lt_trichotomy v w with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · exact absurd heq hvw
      · simp [hgt, not_lt.mpr hgt.le, hH_sym v w hvw]
    have hS_add : (∑ w ∈ S, H u w) + ∑ w ∈ S, H v w = H_list ws := by
      rw [← Finset.sum_add_distrib, ← hws_S]
    simp only [Finset.sum_add_distrib] at *
    rw [huu, hvv]
    have hcombine :
        (0 + (if u < v then H u v else 0) + ∑ w ∈ S, if u < w then H u w else 0) +
          ((if v < u then H v u else 0) + 0 + ∑ w ∈ S, if v < w then H v w else 0) +
          ((∑ w ∈ S, if w < u then H w u else 0) + (∑ w ∈ S, if w < v then H w v else 0) +
            H_ext) =
        H_ext + (H u v + H_list ws) := by
      conv_rhs => rw [← hS_add, ← huv_sum, ← hSu, ← hSv]
      abel
    exact hcombine
  let e := splitTwoQuditsEquiv huv (k := k)
  let E := fun M : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ ↦
    NormedSpace.exp ((I * (γ : ℂ)) • M)
  -- Step 1: cancel `E H_ext` under `partialTraceRight`
  have hcancel_ext : reducedDensityTwoQudit C_pair γ huv =
      let ψ0 := E (H u v + H_list ws) *ᵥ plusPowVec n k
      let ρ0 : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
        Matrix.of fun x y ↦ ψ0 x * star (ψ0 y)
      Cslib.Quantum.partialTraceRight (ρ0.submatrix e.symm e.symm) := by
    have hcomm : Commute ((I * (γ : ℂ)) • H_ext) ((I * (γ : ℂ)) • (H u v + H_list ws)) := by
      refine Commute.smul_right (Commute.smul_left ?_ _) _
      exact hH_ext_comm _ fun i j hij ↦
        (hH_comm i j u v hij huv).add_right (hH_list_comm ws (fun w hw ↦ (hmem w).mp hw) i j hij)
    have hE_split : E (twoLocalHamiltonian C_pair) = E H_ext * E (H u v + H_list ws) := by
      dsimp only [E]
      rw [htwo_split, smul_add, Matrix.exp_add_of_commute _ _ hcomm]
    let liftRest : Fin n → Fin n → Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ :=
      fun i j ↦ Matrix.of fun z₁ z₂ ↦ H i j (e.symm ((0, 0), z₁)) (e.symm ((0, 0), z₂))
    have hH_sub : ∀ i ∈ S, ∀ j ∈ S,
        (H i j).submatrix e.symm e.symm =
          (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ liftRest i j := by
      intro i hi j hj
      have hi' := hS_ne i hi
      have hj' := hS_ne j hj
      ext ⟨p, z₁⟩ ⟨q, z₂⟩
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, liftRest,
        Matrix.of_apply, H, liftTwoQudit_apply]
      dsimp only [e]
      simp_rw [splitTwoQuditsEquiv_symm_apply]
      have hi1 : insertPair u v p.1 p.2 z₁ i = insertPair u v 0 0 z₁ i := by
        simp [insertPair_apply, hi'.1, hi'.2]
      have hj1 : insertPair u v p.1 p.2 z₁ j = insertPair u v 0 0 z₁ j := by
        simp [insertPair_apply, hj'.1, hj'.2]
      have hi2 : insertPair u v q.1 q.2 z₂ i = insertPair u v 0 0 z₂ i := by
        simp [insertPair_apply, hi'.1, hi'.2]
      have hj2 : insertPair u v q.1 q.2 z₂ j = insertPair u v 0 0 z₂ j := by
        simp [insertPair_apply, hj'.1, hj'.2]
      have hcond :
          (∀ w, w ≠ i → w ≠ j → insertPair u v p.1 p.2 z₁ w = insertPair u v q.1 q.2 z₂ w) ↔
          (p = q ∧ ∀ w, w ≠ i → w ≠ j →
            insertPair u v 0 0 z₁ w = insertPair u v 0 0 z₂ w) := by
        constructor
        · intro h
          refine ⟨Prod.ext ?_ ?_, fun w hwi hwj ↦ ?_⟩
          · simpa [insertPair_apply] using h u hi'.1.symm hj'.1.symm
          · simpa [insertPair_apply, huv.symm] using h v hi'.2.symm hj'.2.symm
          · by_cases hwu : w = u
            · subst hwu; simp [insertPair_apply]
            · by_cases hwv : w = v
              · subst hwv; simp [insertPair_apply, huv.symm]
              · simpa [insertPair_apply, hwu, hwv] using h w hwi hwj
        · rintro ⟨rfl, h⟩ w hwi hwj
          by_cases hwu : w = u
          · subst hwu; simp [insertPair_apply]
          · by_cases hwv : w = v
            · subst hwv; simp [insertPair_apply, huv.symm]
            · simpa [insertPair_apply, hwu, hwv] using h w hwi hwj
      rw [hi1, hj1, hi2, hj2]
      split_ifs with h1 h2 h3
      · simp
      · exact absurd (hcond.mp h1).2 h3
      · exact absurd (hcond.mp h1).1 h2
      · exact absurd (hcond.mp h1).1 h2
      · exact absurd (hcond.mpr ⟨‹_›, ‹_›⟩) h1
      · simp
      · simp
      · simp
    let K_ext : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ :=
      ∑ i ∈ S, ∑ j ∈ S, if i < j then liftRest i j else 0
    have hH_ext_sub : H_ext.submatrix e.symm e.symm =
        (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ K_ext := by
      have hsub_sum : ∀ {α : Type} (s : Finset α)
          (f : α → Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ),
          (∑ a ∈ s, f a).submatrix e.symm e.symm = ∑ a ∈ s, (f a).submatrix e.symm e.symm := by
        intro α s f; ext p q; simp
      have hkron_sum : ∀ {α : Type} (s : Finset α)
          (f : α → Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ),
          (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ (∑ a ∈ s, f a) =
            ∑ a ∈ s, (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ f a := by
        intro α s f
        ext p q
        simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
      dsimp only [H_ext, K_ext]
      rw [hsub_sum S, hkron_sum S]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsub_sum S, hkron_sum S]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hij
      · exact hH_sub i hi j hj
      · ext p q; simp
    have hK_ext_herm : K_ext.IsHermitian := by
      change K_extᴴ = K_ext
      ext z₁ z₂
      simp only [K_ext, Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have hH := (hH_herm i j hij.ne).eq
        have hpt := congrFun (congrFun hH (e.symm ((0, 0), z₁))) (e.symm ((0, 0), z₂))
        simpa [liftRest, Matrix.conjTranspose_apply] using hpt
      · simp
    let V_ext := NormedSpace.exp ((I * (γ : ℂ)) • K_ext)
    have hV_ext_unit : V_ext ∈ Matrix.unitaryGroup (Rest → ZMod k) ℂ :=
      exp_i_smul_mem_unitaryGroup hK_ext_herm γ
    have hE_ext_sub : (E H_ext).submatrix e.symm e.symm =
        (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ V_ext := by
      dsimp only [E, V_ext]
      have hsub_smul : ((I * (γ : ℂ)) • H_ext).submatrix e.symm e.symm =
          (I * (γ : ℂ)) • (H_ext.submatrix e.symm e.symm) := rfl
      rw [← exp_submatrix_equiv e, hsub_smul, hH_ext_sub]
      have hsm : (I * (γ : ℂ)) • ((1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ K_ext) =
          (1 : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) ⊗ₖ ((I * (γ : ℂ)) • K_ext) := by
        ext p q; simp [smul_eq_mul]; ring
      rw [hsm, exp_one_kronecker]
    rw [reducedDensityTwoQudit_eq]
    dsimp only
    have hpre_eq :
        preMixerState C_pair γ = E H_ext *ᵥ (E (H u v + H_list ws) *ᵥ plusPowVec n k) := by
      dsimp only [E] at hE_split ⊢
      rw [preMixerState_eq, hE_split, Matrix.mulVec_mulVec]
    have hρ_eq : (Matrix.of fun x y ↦ preMixerState C_pair γ x * star (preMixerState C_pair γ y)) =
        E H_ext * (Matrix.of fun x y ↦
          (E (H u v + H_list ws) *ᵥ plusPowVec n k) x *
            star ((E (H u v + H_list ws) *ᵥ plusPowVec n k) y)) * (E H_ext)ᴴ := by
      rw [hpre_eq, outer_mulVec]
    have hsub_mul : ∀ A B : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
        (A * B).submatrix e.symm e.symm =
          A.submatrix e.symm e.symm * B.submatrix e.symm e.symm := by
      intro A B; ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
    have hsub_conj : ∀ A : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
        (Aᴴ).submatrix e.symm e.symm = (A.submatrix e.symm e.symm)ᴴ := fun _ ↦ rfl
    rw [hρ_eq, hsub_mul, hsub_mul, hsub_conj, hE_ext_sub]
    exact partialTraceRight_one_kronecker_conj hV_ext_unit _
  rw [hcancel_ext]
  -- Step 2: prove `l.foldl ... = partialTraceRight (ρ_l.submatrix e.symm e.symm)` for prefix `l`
  let U0 := NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v)
  let η0 := U0 * (purePlusMat k ⊗ₖ purePlusMat k) * U0ᴴ
  have hind : ∀ l : List (Fin n), l.Nodup → (∀ w ∈ l, w ≠ u ∧ w ≠ v) →
      l.foldl (fun η w ↦ localChannel C_pair γ u v w η) η0 =
        let ψl := E (H u v + H_list l) *ᵥ plusPowVec n k
        let ρl : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
          Matrix.of fun x y ↦ ψl x * star (ψl y)
        Cslib.Quantum.partialTraceRight (ρl.submatrix e.symm e.symm) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      have hH_nil : H_list [] = 0 := by simp [H_list]
      rw [List.foldl_nil, hH_nil, add_zero]
      have hHuv_sub : (H u v).submatrix e.symm e.symm =
          C_pair u v ⊗ₖ (1 : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ) := by
        ext ⟨p, z₁⟩ ⟨q, z₂⟩
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, H,
          liftTwoQudit_apply]
        dsimp only [e]
        simp_rw [splitTwoQuditsEquiv_symm_apply]
        have hp1 : insertPair u v p.1 p.2 z₁ u = p.1 := by simp [insertPair_apply]
        have hp2 : insertPair u v p.1 p.2 z₁ v = p.2 := by simp [insertPair_apply, huv.symm]
        have hq1 : insertPair u v q.1 q.2 z₂ u = q.1 := by simp [insertPair_apply]
        have hq2 : insertPair u v q.1 q.2 z₂ v = q.2 := by simp [insertPair_apply, huv.symm]
        have hcond : (∀ w, w ≠ u → w ≠ v →
            insertPair u v p.1 p.2 z₁ w = insertPair u v q.1 q.2 z₂ w) ↔ z₁ = z₂ := by
          constructor
          · intro h; ext ⟨w, hwu, hwv⟩; simpa [insertPair_apply, hwu, hwv] using h w hwu hwv
          · rintro rfl w hwu hwv; simp [insertPair_apply, hwu, hwv]
        rw [hp1, hp2, hq1, hq2]
        split_ifs with h1 h2
        · simp
        · exact absurd (hcond.mp h1) h2
        · exact absurd (hcond.mpr ‹_›) h1
        · simp
      have hEuv_sub : (E (H u v)).submatrix e.symm e.symm =
          U0 ⊗ₖ (1 : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ) := by
        dsimp only [E, U0]
        have hsub_smul : ((I * (γ : ℂ)) • H u v).submatrix e.symm e.symm =
            (I * (γ : ℂ)) • ((H u v).submatrix e.symm e.symm) := rfl
        rw [← exp_submatrix_equiv e, hsub_smul, hHuv_sub]
        have hsm : (I * (γ : ℂ)) • (C_pair u v ⊗ₖ (1 : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ)) =
            ((I * (γ : ℂ)) • C_pair u v) ⊗ₖ (1 : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ) := by
          ext p q; simp [smul_eq_mul]; ring
        rw [hsm, exp_kronecker_one]
      let plus2 : ZMod k × ZMod k → ℂ := fun p ↦ plusVec k p.1 * plusVec k p.2
      let plusRest : (Rest → ZMod k) → ℂ := fun z ↦ ∏ w : Rest, plusVec k (z w)
      have hplus_split : ∀ p z, plusPowVec n k (e.symm (p, z)) = plus2 p * plusRest z := by
        intro p z
        rw [splitTwoQuditsEquiv_symm_apply, plusPowVec_apply]
        have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hv_mem]
        have h1 : insertPair u v p.1 p.2 z u = p.1 := by simp [insertPair_apply]
        have h2 : insertPair u v p.1 p.2 z v = p.2 := by simp [insertPair_apply, huv.symm]
        have h3 : (∏ w ∈ (Finset.univ.erase u).erase v,
            plusVec k (insertPair u v p.1 p.2 z w)) = plusRest z := by
          refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
              (Finset.mem_erase.mp hw).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2.2,
              Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun w hw ↦ ?_)
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [insertPair_apply, hwu, hwv]
        rw [h1, h2, h3]
        dsimp only [plus2]
        ring
      have hψ_split : ∀ p z, (E (H u v) *ᵥ plusPowVec n k) (e.symm (p, z)) =
          (U0 *ᵥ plus2) p * plusRest z := by
        intro p z
        have hvec : (E (H u v) *ᵥ plusPowVec n k) (e.symm (p, z)) =
            ((E (H u v)).submatrix e.symm e.symm *ᵥ (plusPowVec n k ∘ e.symm)) (p, z) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
          exact Fintype.sum_equiv e
            (fun x ↦ E (H u v) (e.symm (p, z)) x * plusPowVec n k x)
            (fun i ↦ E (H u v) (e.symm (p, z)) (e.symm i) * plusPowVec n k (e.symm i))
            fun x ↦ by simp
        rw [hvec, hEuv_sub]
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        calc ∑ q : ZMod k × ZMod k, ∑ z' : Rest → ZMod k,
                U0 p q * (if z = z' then (1 : ℂ) else 0) * plusPowVec n k (e.symm (q, z'))
            = ∑ q : ZMod k × ZMod k, U0 p q * plusPowVec n k (e.symm (q, z)) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_eq_single z]
              · simp
              · intro z' _ hz'; simp [hz'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = (∑ q : ZMod k × ZMod k, U0 p q * plus2 q) * plusRest z := by
              simp_rw [hplus_split, ← mul_assoc, ← Finset.sum_mul]
      let purePlusRest : Matrix (Rest → ZMod k) (Rest → ZMod k) ℂ :=
        Matrix.of fun z₁ z₂ ↦ plusRest z₁ * star (plusRest z₂)
      have hρ_split :
          (Matrix.of fun x y ↦ (E (H u v) *ᵥ plusPowVec n k) x *
              star ((E (H u v) *ᵥ plusPowVec n k) y)).submatrix e.symm e.symm =
            η0 ⊗ₖ purePlusRest := by
        have h2_outer : (Matrix.of fun p q ↦ (U0 *ᵥ plus2) p * star ((U0 *ᵥ plus2) q)) = η0 := by
          rw [outer_mulVec]
          congr 1; congr 1
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, purePlusMat_apply, plus2,
            star_mul']
          ring
        rw [← h2_outer]
        ext ⟨p, z₁⟩ ⟨q, z₂⟩
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, purePlusRest,
          hψ_split, star_mul']
        ring
      have htr_rest : purePlusRest.trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, purePlusRest, Matrix.of_apply, plusRest]
        have h1 : (∑ z : Rest → ZMod k,
            (∏ w : Rest, plusVec k (z w)) * star (∏ w : Rest, plusVec k (z w))) =
            ∑ z : Rest → ZMod k, ∏ w : Rest, plusVec k (z w) * star (plusVec k (z w)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [star_prod, ← Finset.prod_mul_distrib]
        rw [h1, ← Fintype.prod_sum (fun (w : Rest) (c : ZMod k) ↦ plusVec k c * star (plusVec k c))]
        refine Finset.prod_eq_one fun w _ ↦ ?_
        have hdot := dotProduct_star_plusVec (k := k)
        simp only [dotProduct, Pi.star_apply] at hdot
        rw [← hdot]
        refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      dsimp only
      rw [hρ_split, Cslib.Quantum.partialTraceRight_kronecker, htr_rest, one_smul]
    | append_singleton t w ih =>
      intro hnodup_tw hmem_tw
      rw [List.nodup_append] at hnodup_tw
      have ht_nodup : t.Nodup := hnodup_tw.1
      have hw_nmem : w ∉ t := fun hwt ↦ hnodup_tw.2.2 w hwt w (List.mem_singleton_self w) rfl
      have ht_mem : ∀ w' ∈ t, w' ≠ u ∧ w' ≠ v :=
        fun w' hw' ↦ hmem_tw w' (List.mem_append_left [w] hw')
      have hw_ne : w ≠ u ∧ w ≠ v := hmem_tw w (List.mem_append_right t (List.mem_singleton_self w))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih ht_nodup ht_mem]
      -- Now relate `(t ++ [w])` to `t` via 3-way split `e3` and `e_w`
      have hH_step : H_list (t ++ [w]) = H_list t + (H u w + H v w) := by
        have hset : (t ++ [w]).toFinset = insert w t.toFinset := by
          ext a; simp
        dsimp only [H_list]
        rw [hset, Finset.sum_insert (mt List.mem_toFinset.mp hw_nmem), add_comm]
      have hcomm_w : Commute ((I * (γ : ℂ)) • (H u w + H v w))
          ((I * (γ : ℂ)) • (H u v + H_list t)) := by
        refine Commute.smul_right (Commute.smul_left ?_ _) _
        refine Commute.add_left ?_ ?_
        · exact (hH_comm u w u v hw_ne.1.symm huv).add_right
            (hH_list_comm t ht_mem u w hw_ne.1.symm)
        · exact (hH_comm v w u v hw_ne.2.symm huv).add_right
            (hH_list_comm t ht_mem v w hw_ne.2.symm)
      have hE_step : E (H u v + H_list (t ++ [w])) =
          E (H u w + H v w) * E (H u v + H_list t) := by
        dsimp only [E]
        rw [hH_step, ← add_assoc, add_comm (H u v + H_list t), smul_add,
          Matrix.exp_add_of_commute _ _ hcomm_w]
      let Rest' := {z : Fin n // z ≠ u ∧ z ≠ v ∧ z ≠ w}
      let e3 : (Fin n → ZMod k) ≃ ((ZMod k × ZMod k) × ZMod k) × (Rest' → ZMod k) :=
        { toFun := fun x ↦ (((x u, x v), x w), fun z ↦ x z.1)
          invFun := fun p y ↦
            if hyu : y = u then p.1.1.1
            else if hyv : y = v then p.1.1.2
            else if hyw : y = w then p.1.2
            else p.2 ⟨y, hyu, hyv, hyw⟩
          left_inv := fun x ↦ by
            ext y; dsimp only; split_ifs with hyu hyv hyw <;> simp [*]
          right_inv := fun ⟨⟨⟨a, b⟩, c⟩, z⟩ ↦ by
            ext
            · simp
            · simp [huv.symm]
            · simp [hw_ne.1, hw_ne.2]
            · next y => simp [y.2.1, y.2.2.1, y.2.2.2] }
      let ew : (Fin n → ZMod k) ≃ ((ZMod k × ZMod k) × (Rest' → ZMod k)) × ZMod k :=
        { toFun := fun x ↦ (((x u, x v), fun z ↦ x z.1), x w)
          invFun := fun p y ↦
            if hyu : y = u then p.1.1.1
            else if hyv : y = v then p.1.1.2
            else if hyw : y = w then p.2
            else p.1.2 ⟨y, hyu, hyv, hyw⟩
          left_inv := fun x ↦ by
            ext y; dsimp only; split_ifs with hyu hyv hyw <;> simp [*]
          right_inv := fun ⟨⟨⟨a, b⟩, z⟩, c⟩ ↦ by
            ext
            · simp
            · simp [huv.symm]
            · next y => simp [y.2.1, y.2.2.1, y.2.2.2]
            · simp [hw_ne.1, hw_ne.2] }
      have he3_ew : ∀ p c z, e3.symm ((p, c), z) = ew.symm ((p, z), c) := fun _ _ _ ↦ rfl
      -- Fubini for `partialTraceRight`
      have hfubini : ∀ M : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
          Cslib.Quantum.partialTraceRight (M.submatrix e.symm e.symm) =
            Cslib.Quantum.partialTraceRight
              (Cslib.Quantum.partialTraceRight (M.submatrix e3.symm e3.symm)) := by
        intro M
        let e2 : (Rest → ZMod k) ≃ ZMod k × (Rest' → ZMod k) :=
          { toFun := fun z ↦ (z ⟨w, hw_ne⟩, fun y ↦ z ⟨y.1, y.2.1, y.2.2.1⟩)
            invFun := fun p y ↦
              if hy : y.1 = w then p.1 else p.2 ⟨y.1, y.2.1, y.2.2, hy⟩
            left_inv := fun z ↦ by
              ext ⟨y, hyu, hwv⟩; dsimp only; split_ifs with hyw
              · subst hyw; rfl
              · rfl
            right_inv := fun ⟨c, z⟩ ↦ by
              ext
              · simp
              · next y => simp [y.2.2.2] }
        have he_e3 : ∀ p q, e.symm (p, e2.symm q) = e3.symm ((p, q.1), q.2) := by
          intro p ⟨c, z⟩
          ext y
          dsimp only [e]
          rw [splitTwoQuditsEquiv_symm_apply]
          by_cases hyu : y = u
          · subst hyu; simp [insertPair_apply, e3]
          · by_cases hyv : y = v
            · subst hyv; simp [insertPair_apply, e3, huv.symm]
            · by_cases hyw : y = w
              · subst hyw; simp [insertPair_apply, e3, e2, hw_ne.1, hw_ne.2]
              · simp [insertPair_apply, e3, e2, hyu, hyv, hyw]
        ext p q
        simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.submatrix_apply]
        rw [Fintype.sum_equiv e2 _ (fun cz ↦ M (e3.symm ((p, cz.1), cz.2))
            (e3.symm ((q, cz.1), cz.2)))
          (fun z ↦ by
            have hz : e2.symm (e2 z) = z := e2.left_inv z
            have hL : e3.symm ((p, (e2 z).1), (e2 z).2) = e.symm (p, z) := by
              rw [← he_e3 p (e2 z), hz]
            have hR : e3.symm ((q, (e2 z).1), (e2 z).2) = e.symm (q, z) := by
              rw [← he_e3 q (e2 z), hz]
            rw [hL, hR])]
        exact Fintype.sum_prod_type _
      -- Under `e3`, `(H u w + H v w)` acts as
      -- `(liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w)) ⊗ₖ 1`
      have hHuw_e3 : (H u w).submatrix e3.symm e3.symm =
          liftToThree13 (C_pair u w) ⊗ₖ (1 : Matrix (Rest' → ZMod k) (Rest' → ZMod k) ℂ) := by
        ext ⟨⟨⟨p1, p2⟩, pw⟩, z1⟩ ⟨⟨⟨q1, q2⟩, qw⟩, z2⟩
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          liftToThree13_apply, H, liftTwoQudit_apply]
        have hu1 : e3.symm (((p1, p2), pw), z1) u = p1 := by simp [e3]
        have hw1 : e3.symm (((p1, p2), pw), z1) w = pw := by simp [e3, hw_ne.1, hw_ne.2]
        have hv1 : e3.symm (((p1, p2), pw), z1) v = p2 := by simp [e3, huv.symm]
        have hu2 : e3.symm (((q1, q2), qw), z2) u = q1 := by simp [e3]
        have hw2 : e3.symm (((q1, q2), qw), z2) w = qw := by simp [e3, hw_ne.1, hw_ne.2]
        have hv2 : e3.symm (((q1, q2), qw), z2) v = q2 := by simp [e3, huv.symm]
        have hcond : (∀ y, y ≠ u → y ≠ w →
            e3.symm (((p1, p2), pw), z1) y = e3.symm (((q1, q2), qw), z2) y) ↔
            (p2 = q2 ∧ z1 = z2) := by
          constructor
          · intro h
            refine ⟨?_, funext fun y ↦ ?_⟩
            · simpa [hv1, hv2] using h v huv.symm hw_ne.2.symm
            · simpa [e3, y.2.1, y.2.2.1, y.2.2.2] using h y.1 y.2.1 y.2.2.2
          · rintro ⟨rfl, rfl⟩ y hyu hyw
            by_cases hyv : y = v
            · subst hyv; simp [hv1, hv2]
            · simp [e3, hyu, hyv, hyw]
        rw [hu1, hw1, hu2, hw2]
        split_ifs with h1 h2 h3
        · simp
        · exact absurd (hcond.mp h1).2 h3
        · exact absurd (hcond.mp h1).1 h2
        · exact absurd (hcond.mp h1).1 h2
        · exact absurd (hcond.mpr ⟨‹_›, ‹_›⟩) h1
        · simp
        · simp
        · simp
      have hHvw_e3 : (H v w).submatrix e3.symm e3.symm =
          liftToThree23 (C_pair v w) ⊗ₖ (1 : Matrix (Rest' → ZMod k) (Rest' → ZMod k) ℂ) := by
        ext ⟨⟨⟨p1, p2⟩, pw⟩, z1⟩ ⟨⟨⟨q1, q2⟩, qw⟩, z2⟩
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          liftToThree23_apply, H, liftTwoQudit_apply]
        have hu1 : e3.symm (((p1, p2), pw), z1) u = p1 := by simp [e3]
        have hw1 : e3.symm (((p1, p2), pw), z1) w = pw := by simp [e3, hw_ne.1, hw_ne.2]
        have hv1 : e3.symm (((p1, p2), pw), z1) v = p2 := by simp [e3, huv.symm]
        have hu2 : e3.symm (((q1, q2), qw), z2) u = q1 := by simp [e3]
        have hw2 : e3.symm (((q1, q2), qw), z2) w = qw := by simp [e3, hw_ne.1, hw_ne.2]
        have hv2 : e3.symm (((q1, q2), qw), z2) v = q2 := by simp [e3, huv.symm]
        have hcond : (∀ y, y ≠ v → y ≠ w →
            e3.symm (((p1, p2), pw), z1) y = e3.symm (((q1, q2), qw), z2) y) ↔
            (p1 = q1 ∧ z1 = z2) := by
          constructor
          · intro h
            refine ⟨?_, funext fun y ↦ ?_⟩
            · simpa [hu1, hu2] using h u huv hw_ne.1.symm
            · simpa [e3, y.2.1, y.2.2.1, y.2.2.2] using h y.1 y.2.2.1 y.2.2.2
          · rintro ⟨rfl, rfl⟩ y hyv hyw
            by_cases hyu : y = u
            · subst hyu; simp [hu1, hu2]
            · simp [e3, hyu, hyv, hyw]
        rw [hv1, hw1, hv2, hw2]
        split_ifs with h1 h2 h3
        · simp
        · exact absurd (hcond.mp h1).2 h3
        · exact absurd (hcond.mp h1).1 h2
        · exact absurd (hcond.mp h1).1 h2
        · exact absurd (hcond.mpr ⟨‹_›, ‹_›⟩) h1
        · simp
        · simp
        · simp
      let Uw3 := NormedSpace.exp
        ((I * (γ : ℂ)) • (liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w)))
      have hEw_e3 : (E (H u w + H v w)).submatrix e3.symm e3.symm =
          Uw3 ⊗ₖ (1 : Matrix (Rest' → ZMod k) (Rest' → ZMod k) ℂ) := by
        dsimp only [E, Uw3]
        have hsub_smul : ((I * (γ : ℂ)) • (H u w + H v w)).submatrix e3.symm e3.symm =
            (I * (γ : ℂ)) • ((H u w + H v w).submatrix e3.symm e3.symm) := rfl
        have hsub_add : ∀ A B : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
            (A + B).submatrix e3.symm e3.symm =
              A.submatrix e3.symm e3.symm + B.submatrix e3.symm e3.symm := fun _ _ ↦ rfl
        rw [← exp_submatrix_equiv e3, hsub_smul, hsub_add,
          hHuw_e3, hHvw_e3, ← Matrix.add_kronecker]
        have hsm : (I * (γ : ℂ)) • ((liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w)) ⊗ₖ
              (1 : Matrix (Rest' → ZMod k) (Rest' → ZMod k) ℂ)) =
            ((I * (γ : ℂ)) • (liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w))) ⊗ₖ
              (1 : Matrix (Rest' → ZMod k) (Rest' → ZMod k) ℂ) := by
          ext p q; simp [smul_eq_mul]; ring
        rw [hsm, exp_kronecker_one]
      -- Under `ew`, `(H u v + H_list t)` acts trivially on `w`
      have hew_eq : ∀ (r : (ZMod k × ZMod k) × (Rest' → ZMod k)) (c : ZMod k) (y : Fin n),
          y ≠ w → ew.symm (r, c) y = ew.symm (r, 0) y := by
        intro ⟨⟨a, b⟩, z⟩ c y hyw
        dsimp only [ew]
        by_cases h1 : y = u
        · simp [h1]
        · by_cases h2 : y = v
          · simp [h2]
          · simp [h1, h2, hyw]
      have hH_now : ∀ i j, i ≠ w → j ≠ w →
          (H i j).submatrix ew.symm ew.symm =
            (Matrix.of fun r s ↦ H i j (ew.symm (r, 0)) (ew.symm (s, 0))) ⊗ₖ
              (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
        intro i j hiw hjw
        ext ⟨r, c⟩ ⟨s, c'⟩
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.of_apply, H, liftTwoQudit_apply]
        have hi_c : ew.symm (r, c) i = ew.symm (r, 0) i := hew_eq r c i hiw
        have hj_c : ew.symm (r, c) j = ew.symm (r, 0) j := hew_eq r c j hjw
        have hi_c' : ew.symm (s, c') i = ew.symm (s, 0) i := hew_eq s c' i hiw
        have hj_c' : ew.symm (s, c') j = ew.symm (s, 0) j := hew_eq s c' j hjw
        have hcond : (∀ y, y ≠ i → y ≠ j → ew.symm (r, c) y = ew.symm (s, c') y) ↔
            (c = c' ∧ ∀ y, y ≠ i → y ≠ j → ew.symm (r, 0) y = ew.symm (s, 0) y) := by
          constructor
          · intro h
            refine ⟨?_, fun y hyi hyj ↦ ?_⟩
            · have hw_eq := h w hiw.symm hjw.symm
              simpa [ew, hw_ne.1, hw_ne.2] using hw_eq
            · by_cases hyw : y = w
              · subst hyw; simp [ew, hw_ne.1, hw_ne.2]
              · rw [← hew_eq r c y hyw, ← hew_eq s c' y hyw]
                exact h y hyi hyj
          · rintro ⟨rfl, h⟩ y hyi hyj
            by_cases hyw : y = w
            · subst hyw; simp [ew, hw_ne.1, hw_ne.2]
            · rw [hew_eq r c y hyw, hew_eq s c y hyw]
              exact h y hyi hyj
        rw [hi_c, hj_c, hi_c', hj_c']
        split_ifs with h1 h2 h3
        · simp
        · exact absurd (hcond.mp h1).1 h3
        · exact absurd (hcond.mp h1).2 h2
        · exact absurd (hcond.mp h1).2 h2
        · exact absurd (hcond.mpr ⟨‹_›, ‹_›⟩) h1
        · simp
        · simp
        · simp
      let K_now : Matrix ((ZMod k × ZMod k) × (Rest' → ZMod k))
          ((ZMod k × ZMod k) × (Rest' → ZMod k)) ℂ :=
        (Matrix.of fun r s ↦ H u v (ew.symm (r, 0)) (ew.symm (s, 0))) +
        ∑ w' ∈ t.toFinset,
          ((Matrix.of fun r s ↦ H u w' (ew.symm (r, 0)) (ew.symm (s, 0))) +
           (Matrix.of fun r s ↦ H v w' (ew.symm (r, 0)) (ew.symm (s, 0))))
      have hHt_ew : (H u v + H_list t).submatrix ew.symm ew.symm =
          K_now ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
        have hsub_add : ∀ A B : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
            (A + B).submatrix ew.symm ew.symm =
              A.submatrix ew.symm ew.symm + B.submatrix ew.symm ew.symm := fun _ _ ↦ rfl
        have hsub_sum : ∀ {α : Type} (s : Finset α)
            (f : α → Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ),
            (∑ a ∈ s, f a).submatrix ew.symm ew.symm =
              ∑ a ∈ s, (f a).submatrix ew.symm ew.symm := by
          intro α s f; ext p q; simp
        have hkron_sum : ∀ {α : Type} (s : Finset α)
            (f : α → Matrix ((ZMod k × ZMod k) × (Rest' → ZMod k))
              ((ZMod k × ZMod k) × (Rest' → ZMod k)) ℂ),
            (∑ a ∈ s, f a) ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ) =
              ∑ a ∈ s, f a ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
          intro α s f; ext p q; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
        dsimp only [H_list, K_now]
        rw [hsub_add, hsub_sum, Matrix.add_kronecker, hkron_sum]
        congr 1
        · exact hH_now u v hw_ne.1.symm hw_ne.2.symm
        · refine Finset.sum_congr rfl fun w' hw' ↦ ?_
          have hw'_mem := List.mem_toFinset.mp hw'
          have hw'_ne : w' ≠ w := fun heq ↦ hw_nmem (heq ▸ hw'_mem)
          rw [hsub_add, Matrix.add_kronecker, hH_now u w' hw_ne.1.symm hw'_ne,
            hH_now v w' hw_ne.2.symm hw'_ne]
      let Vt_now := NormedSpace.exp ((I * (γ : ℂ)) • K_now)
      have hEt_ew : (E (H u v + H_list t)).submatrix ew.symm ew.symm =
          Vt_now ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
        dsimp only [E, Vt_now]
        have hsub_smul : ((I * (γ : ℂ)) • (H u v + H_list t)).submatrix ew.symm ew.symm =
            (I * (γ : ℂ)) • ((H u v + H_list t).submatrix ew.symm ew.symm) := rfl
        rw [← exp_submatrix_equiv ew, hsub_smul, hHt_ew]
        have hsm : (I * (γ : ℂ)) • (K_now ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ)) =
            ((I * (γ : ℂ)) • K_now) ⊗ₖ (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
          ext p q; simp [smul_eq_mul]; ring
        rw [hsm, exp_kronecker_one]
      let plus_now : ((ZMod k × ZMod k) × (Rest' → ZMod k)) → ℂ := fun r ↦
        plusVec k r.1.1 * plusVec k r.1.2 * ∏ z : Rest', plusVec k (r.2 z)
      have hplus_ew : ∀ r c, plusPowVec n k (ew.symm (r, c)) = plus_now r * plusVec k c := by
        intro ⟨⟨a, b⟩, z⟩ c
        rw [plusPowVec_apply]
        have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hw_mem : w ∈ (Finset.univ.erase u).erase v :=
          Finset.mem_erase.mpr ⟨hw_ne.2, Finset.mem_erase.mpr ⟨hw_ne.1, Finset.mem_univ w⟩⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hv_mem,
          ← Finset.mul_prod_erase _ _ hw_mem]
        have h1 : ew.symm (((a, b), z), c) u = a := by simp [ew]
        have h2 : ew.symm (((a, b), z), c) v = b := by simp [ew, huv.symm]
        have h3 : ew.symm (((a, b), z), c) w = c := by simp [ew, hw_ne.1, hw_ne.2]
        have h4 : (∏ y ∈ ((Finset.univ.erase u).erase v).erase w,
            plusVec k (ew.symm (((a, b), z), c) y)) = ∏ y : Rest', plusVec k (z y) := by
          refine Finset.prod_bij (fun y hy ↦ ⟨y,
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2.2.2, Finset.mem_erase.mpr ⟨y.2.2.1,
              Finset.mem_erase.mpr ⟨y.2.1, Finset.mem_univ _⟩⟩⟩, rfl⟩)
            (fun y hy ↦ ?_)
          have hyw := (Finset.mem_erase.mp hy).1
          have hyv := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyu := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
          simp [ew, hyu, hyv, hyw]
        rw [h1, h2, h3, h4]
        dsimp only [plus_now]
        ring
      let ψ_now : ((ZMod k × ZMod k) × (Rest' → ZMod k)) → ℂ := Vt_now *ᵥ plus_now
      have hψt_e3 : ∀ p c z,
          (E (H u v + H_list t) *ᵥ plusPowVec n k) (e3.symm ((p, c), z)) =
            ψ_now (p, z) * plusVec k c := by
        intro p c z
        rw [he3_ew]
        have hvec : (E (H u v + H_list t) *ᵥ plusPowVec n k) (ew.symm ((p, z), c)) =
            ((E (H u v + H_list t)).submatrix ew.symm ew.symm *ᵥ (plusPowVec n k ∘ ew.symm))
              ((p, z), c) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
          exact Fintype.sum_equiv ew
            (fun x ↦ E (H u v + H_list t) (ew.symm ((p, z), c)) x * plusPowVec n k x)
            (fun i ↦ E (H u v + H_list t) (ew.symm ((p, z), c)) (ew.symm i) *
              plusPowVec n k (ew.symm i))
            fun x ↦ by simp
        rw [hvec, hEt_ew]
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        calc ∑ r : (ZMod k × ZMod k) × (Rest' → ZMod k), ∑ d : ZMod k,
                Vt_now (p, z) r * (if c = d then (1 : ℂ) else 0) * plusPowVec n k (ew.symm (r, d))
            = ∑ r : (ZMod k × ZMod k) × (Rest' → ZMod k),
                Vt_now (p, z) r * plusPowVec n k (ew.symm (r, c)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro d _ hd; simp [hd.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = (∑ r : (ZMod k × ZMod k) × (Rest' → ZMod k), Vt_now (p, z) r * plus_now r) *
                plusVec k c := by
              simp_rw [hplus_ew, ← mul_assoc, ← Finset.sum_mul]
      let ρt : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
        Matrix.of fun x y ↦
          (E (H u v + H_list t) *ᵥ plusPowVec n k) x *
            star ((E (H u v + H_list t) *ᵥ plusPowVec n k) y)
      let σt : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
        Cslib.Quantum.partialTraceRight (ρt.submatrix e.symm e.symm)
      have htr_plus : (purePlusMat k).trace = 1 := (isDensityMatrix_purePlusMat k).trace_eq_one
      have hρt_e3 : Cslib.Quantum.partialTraceRight (ρt.submatrix e3.symm e3.symm) =
          σt ⊗ₖ purePlusMat k := by
        let M_pq : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
          Matrix.of fun p q ↦ ∑ z : Rest' → ZMod k, ψ_now (p, z) * star (ψ_now (q, z))
        have hM1 : Cslib.Quantum.partialTraceRight (ρt.submatrix e3.symm e3.symm) =
            M_pq ⊗ₖ purePlusMat k := by
          ext ⟨p, c⟩ ⟨q, c'⟩
          simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Matrix.kroneckerMap_apply, M_pq, purePlusMat_apply, ρt, hψt_e3]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [star_mul']
          ring
        have hM2 : σt = M_pq := by
          dsimp only [σt]
          rw [hfubini ρt, hM1, Cslib.Quantum.partialTraceRight_kronecker, htr_plus, one_smul]
        rw [hM2, hM1]
      have hρtw :
          (Matrix.of fun x y ↦
              (E (H u v + H_list (t ++ [w])) *ᵥ plusPowVec n k) x *
                star ((E (H u v + H_list (t ++ [w])) *ᵥ plusPowVec n k) y)) =
            E (H u w + H v w) * ρt * (E (H u w + H v w))ᴴ := by
        have hψ : E (H u v + H_list (t ++ [w])) *ᵥ plusPowVec n k =
            E (H u w + H v w) *ᵥ (E (H u v + H_list t) *ᵥ plusPowVec n k) := by
          rw [hE_step, Matrix.mulVec_mulVec]
        rw [hψ, outer_mulVec]
      have hsub_mul3 : ∀ A B : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
          (A * B).submatrix e3.symm e3.symm =
            A.submatrix e3.symm e3.symm * B.submatrix e3.symm e3.symm := by
        intro A B; ext p q
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Fintype.sum_equiv e3.symm _ _ fun _ ↦ rfl).symm
      have hsub_conj3 : ∀ A : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ,
          (Aᴴ).submatrix e3.symm e3.symm = (A.submatrix e3.symm e3.symm)ᴴ := fun _ ↦ rfl
      dsimp only
      rw [localChannel_eq, hρtw, hfubini (E (H u w + H v w) * ρt * (E (H u w + H v w))ᴴ),
        hsub_mul3, hsub_mul3, hsub_conj3, hEw_e3,
        partialTraceRight_kronecker_one_conj Uw3 (ρt.submatrix e3.symm e3.symm), hρt_e3]
  rw [simReducedDensity_eq]
  exact hind ws hnodup (fun w hw ↦ (hmem w).mp hw)

/-- Exact correctness of the sequential simulation algorithm for diagonal symmetric $2$-local
Hamiltonians (`main.tex:724-748`): direct specialization of
`simReducedDensity_eq_reducedDensityTwoQudit`. -/
theorem simReducedDensity_eq_reducedDensityTwoQudit_diagonal {n k : ℕ} [NeZero k]
    (d : Fin n → Fin n → ZMod k × ZMod k → ℝ)
    (hsym : ∀ i j a b, d j i (a, b) = d i j (b, a))
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v)
    (ws : List (Fin n)) (hnodup : ws.Nodup)
    (hmem : ∀ w : Fin n, w ∈ ws ↔ w ≠ u ∧ w ≠ v) :
    simReducedDensity (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ u v ws =
      reducedDensityTwoQudit (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ huv := by
  classical
  let C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
    fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)
  refine simReducedDensity_eq_reducedDensityTwoQudit C_pair ?_ ?_ ?_ γ huv ws hnodup hmem
  · intro i j _
    ext p q
    simp only [C_pair, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  · intro i j _
    ext ⟨a, b⟩ ⟨c, d'⟩
    rw [swapMat_conj_apply]
    simp only [C_pair, Matrix.diagonal_apply]
    by_cases hab : (a, b) = (c, d')
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      simp [hsym i j a b]
    · have hnot : ¬ (b, a) = (d', c) := fun h ↦
        hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      simp [hab, hnot]
  · intro i₁ j₁ i₂ j₂ _ _
    simp only [C_pair, liftTwoQudit_diagonal]
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp [hxy, mul_comm]

/-- Dropping vertices `w` that do not interact with `u` or `v` leaves `simReducedDensity`
unchanged (`main.tex:748`), reducing the number of channel applications to at most `d_u + d_v`. -/
theorem simReducedDensity_filter_interacting {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v : Fin n) (ws : List (Fin n)) (P : Fin n → Bool)
    (hP : ∀ w ∈ ws, P w = false → C_pair u w = 0 ∧ C_pair v w = 0) :
    simReducedDensity C_pair γ u v (ws.filter P) = simReducedDensity C_pair γ u v ws := by
  rw [simReducedDensity_eq, simReducedDensity_eq]
  suffices ∀ (l : List (Fin n)) (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ),
      (∀ w ∈ l, P w = false → C_pair u w = 0 ∧ C_pair v w = 0) →
      (l.filter P).foldl (fun acc w ↦ localChannel C_pair γ u v w acc) η =
        l.foldl (fun acc w ↦ localChannel C_pair γ u v w acc) η from
    this ws _ hP
  intro l
  induction l with
  | nil => intro η _; rfl
  | cons w t ih =>
    intro η hlt
    have ht : ∀ w' ∈ t, P w' = false → C_pair u w' = 0 ∧ C_pair v w' = 0 :=
      fun w' hw' ↦ hlt w' (List.mem_cons_of_mem w hw')
    cases hPw : P w with
    | true =>
      simp only [List.filter_cons, hPw, ↓reduceIte, List.foldl_cons]
      exact ih _ ht
    | false =>
      simp only [List.filter_cons, hPw, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      obtain ⟨huw, hvw⟩ := hlt w (List.mem_cons_self ..) hPw
      rw [localChannel_eq_id_of_zero C_pair γ u v w huw hvw]
      exact ih _ ht

/-! ### Section 4.2: Simulating QAOA$_1$ for MAX-$k$-CUT (`main.tex:783-867`) -/

/-- Fourier-basis $2$-local edge operator `C_{u,v} = ∑_{a ∈ ZMod k} h_{u,v}(a) Z^a ⊗ Z^{-a}`
(`main.tex:793`). -/
noncomputable def fourierEdgeOp {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (u v : Fin n) : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  ∑ a : ZMod k, h u v a •
    (Matrix.diagonal (fun c : ZMod k ↦ omegaPow k (a * c)) ⊗ₖ
     Matrix.diagonal (fun d : ZMod k ↦ omegaPow k (-a * d)))

/-- Fourier transform `\hat{h}_{p,q}(b) = ∑_{a ∈ ZMod k} h_{p,q}(a) ω^{ab}` (`main.tex:812`). -/
noncomputable def hHat {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (p q : Fin n) (b : ZMod k) : ℂ :=
  ∑ a : ZMod k, h p q a * omegaPow k (a * b)

/-- Symmetry condition (`main.tex:788`):
`\overline{h_{u,v}(r)} = h_{v,u}(r) = h_{u,v}(-r)`. -/
def IsHermitianFourierCoupling {n k : ℕ} (h : Fin n → Fin n → ZMod k → ℂ) : Prop :=
  (∀ u v r, star (h u v r) = h v u r) ∧ (∀ u v r, h v u r = h u v (-r))

/-- Under `IsHermitianFourierCoupling`, `\hat{h}_{p,q}(b)` is real-valued (`main.tex:809`). -/
theorem star_hHat {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) (b : ZMod k) :
    star (hHat h p q b) = hHat h p q b := by
  unfold hHat
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun a ↦ ?_
  rw [star_mul', hh.1 p q a, hh.2 p q a, star_omegaPow]
  simp only [Equiv.neg_apply]
  congr 2; ring

/-- `fourierEdgeOp h p q` is diagonal with entries `\hat{h}_{p,q}(a - b)`. -/
theorem fourierEdgeOp_eq_diagonal {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (p q : Fin n) :
    fourierEdgeOp h p q =
      Matrix.diagonal (fun ab : ZMod k × ZMod k ↦ hHat h p q (ab.1 - ab.2)) := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [fourierEdgeOp, hHat, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : (a, b) = (a', b')
  · cases hab
    simp only [↓reduceIte]
    congr 1; ext r
    rw [← omegaPow_add]
    congr 2; ring
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬ (a = a' ∧ b = b') := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h1 h2)
    by_cases ha : a = a'
    · have hb : b ≠ b' := fun hb ↦ hnot ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

/-- `fourierEdgeOp` is Hermitian and swap-symmetric (`main.tex:788, 795`). -/
theorem fourierEdgeOp_isHermitian {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) :
    (fourierEdgeOp h p q).IsHermitian := by
  rw [fourierEdgeOp_eq_diagonal]
  classical
  ext ab cd
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h1 : ab = cd
  · subst h1; simp [star_hHat hh]
  · have h2 : cd ≠ ab := Ne.symm h1
    simp [h1, h2]

/-- Swap symmetry `C_{v,u} = SWAP C_{u,v} SWAP^\dagger` (`main.tex:795`). -/
theorem fourierEdgeOp_swap {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) :
    swapMat k * fourierEdgeOp h p q * (swapMat k)ᴴ = fourierEdgeOp h q p := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [swapMat_conj_apply, fourierEdgeOp_eq_diagonal, fourierEdgeOp_eq_diagonal]
  classical
  simp only [Matrix.diagonal_apply]
  have hiff : ((b, a) = (d, c)) ↔ ((a, b) = (c, d)) := by
    constructor <;> intro h1 <;> exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
  by_cases hab : (a, b) = (c, d)
  · simp only [hab, hiff.mpr hab, ↓reduceIte]
    unfold hHat
    refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun r ↦ ?_
    simp only [Equiv.neg_apply]
    rw [hh.2 p q (-r), neg_neg]
    congr 2; ring
  · simp [hab, mt hiff.mp hab]

/-- Fourier coefficients `h_{u,v}(a) = (1/k) ∑_{b ∈ ZMod k} J_{u,v}(b) ω^{ab}` corresponding
to a projector coupling family `J` (`main.tex:798`). -/
noncomputable def couplingsToFourier {n k : ℕ} [NeZero k]
    (J : Fin n → Fin n → ZMod k → ℝ) (u v : Fin n) (a : ZMod k) : ℂ :=
  ((k : ℂ)⁻¹) * ∑ b : ZMod k, (J u v b : ℂ) * omegaPow k (a * b)

/-- Exact inversion: `\hat{h}_{u,v}(c) = J_{u,v}(-c)` (equivalently `fourierEdgeOp` recovers
`∑_b J_{u,v}(b) Π_{u,v}(b)`, `main.tex:797-802`). -/
theorem hHat_couplingsToFourier {n k : ℕ} [NeZero k]
    (J : Fin n → Fin n → ZMod k → ℝ) (u v : Fin n) (c : ZMod k) :
    hHat (couplingsToFourier J) u v c = (J u v (-c) : ℂ) := by
  unfold hHat couplingsToFourier
  calc ∑ a : ZMod k, ((k : ℂ)⁻¹ * ∑ b : ZMod k, (J u v b : ℂ) * omegaPow k (a * b)) *
          omegaPow k (a * c)
      = (k : ℂ)⁻¹ * ∑ b : ZMod k, (J u v b : ℂ) * ∑ a : ZMod k, omegaPow k (a * (b + c)) := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext a
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext b
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1; ext a
        rw [mul_add, omegaPow_add]; ring
    _ = (J u v (-c) : ℂ) := by
        simp_rw [sum_omegaPow_mul]
        rw [Finset.sum_eq_single (-c)]
        · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
          simp only [neg_add_cancel, ↓reduceIte]
          field_simp [hkC]
        · intro b _ hb
          have hne : b + c ≠ 0 := fun h ↦ hb (eq_neg_of_add_eq_zero_left h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact diagonal matrix element
`⟨a, b | e^{-i γ C_{p,q}} | a, b⟩ = exp(-i γ \hat{h}_{p,q}(a - b))` (`main.tex:805`). -/
theorem exp_fourierEdgeOp_apply {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (γ : ℝ) (p q : Fin n) (a b : ZMod k) :
    NormedSpace.exp ((-I * (γ : ℂ)) • fourierEdgeOp h p q) (a, b) (a, b) =
      Complex.exp (-I * (γ : ℂ) * hHat h p q (a - b)) := by
  rw [fourierEdgeOp_eq_diagonal]
  have hsmul :
      (-I * (γ : ℂ)) • Matrix.diagonal (fun xy : ZMod k × ZMod k ↦ hHat h p q (xy.1 - xy.2)) =
      Matrix.diagonal (fun xy : ZMod k × ZMod k ↦ -I * (γ : ℂ) * hHat h p q (xy.1 - xy.2)) := by
    ext x y
    classical
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  classical
  rw [hsmul, exp_diagonal_complex]
  simp only [Matrix.diagonal_apply, ↓reduceIte]

/-- Diagonal Kraus operator `D_w(a)` acting on two qudits by
`D_w(a)|c, d⟩ = exp(-i γ \hat{h}_{u,w}(c - a) - i γ \hat{h}_{v,w}(d - a))|c, d⟩`
(`main.tex:820`). -/
noncomputable def krausDiag {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (γ : ℝ) (u v w : Fin n) (a : ZMod k) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.diagonal fun cd ↦
    Complex.exp (-I * (γ : ℂ) * hHat h u w (cd.1 - a) - I * (γ : ℂ) * hHat h v w (cd.2 - a))

/-- Exact Kraus operator representation of the local channel `\mathcal{E}_w` (`main.tex:816-820`):
`\mathcal{E}_w(η) = (1/k) ∑_{a ∈ ZMod k} D_w(a) η D_w(a)ᴴ`. -/
theorem localChannel_fourier_eq_kraus {n k : ℕ} [NeZero k]
    {h : Fin n → Fin n → ZMod k → ℂ} (hh : IsHermitianFourierCoupling h)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    localChannel (fourierEdgeOp h) (-γ) u v w η =
      ((k : ℂ)⁻¹) • ∑ a : ZMod k, krausDiag h γ u v w a * η * (krausDiag h γ u v w a)ᴴ := by
  have hreal : ∀ p q b, ((hHat h p q b).re : ℂ) = hHat h p q b := by
    intro p q b
    have hs := star_hHat hh p q b
    rw [RCLike.star_def] at hs
    exact Complex.conj_eq_iff_re.mp hs
  have hC : fourierEdgeOp h = fun i j ↦
      Matrix.diagonal fun ab : ZMod k × ZMod k ↦ (((hHat h i j (ab.1 - ab.2)).re : ℝ) : ℂ) := by
    ext i j x y
    rw [fourierEdgeOp_eq_diagonal]
    classical
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp [hreal]
  ext p q
  rw [hC, localChannel_diagonal]
  simp only [Matrix.smul_apply, Matrix.sum_apply, krausDiag, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1; ext a
  have h1 :
      I * ((-γ : ℝ) : ℂ) * (((hHat h u w (p.1 - a)).re + (hHat h v w (p.2 - a)).re : ℝ) : ℂ) =
      -I * (γ : ℂ) * hHat h u w (p.1 - a) - I * (γ : ℂ) * hHat h v w (p.2 - a) := by
    push_cast; rw [hreal, hreal]; ring
  have h2 :
      -I * ((-γ : ℝ) : ℂ) * (((hHat h u w (q.1 - a)).re + (hHat h v w (q.2 - a)).re : ℝ) : ℂ) =
      (starRingEnd ℂ) (-I * (γ : ℂ) * hHat h u w (q.1 - a) -
        I * (γ : ℂ) * hHat h v w (q.2 - a)) := by
    push_cast
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← RCLike.star_def,
      star_hHat hh, hreal]
    ring
  rw [h1, h2]
  ring

/-! ### Two-Step Factored Conjugation and `O(k^5 (d_u + d_v))` Complexity (`main.tex:825-866`) -/

/-- First half of the factored $O(k^5)$ conjugation:
`η' = (B(β) ⊗ I) ρ (B(-β) ⊗ I)` computed via `k^2` conjugations of `k × k` blocks
`M'(a, b) = B(β) M(a, b) B(-β)` (`main.tex:840-848`). -/
noncomputable def blockLeftConj {k : ℕ} [NeZero k] (B : Matrix (ZMod k) (ZMod k) ℂ)
    (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦
    (B * (Matrix.of fun i j ↦ ρ (i, p.2) (j, q.2)) * Bᴴ) p.1 q.1

/-- Second half of the factored $O(k^5)$ conjugation:
`η = (I ⊗ B(β)) η' (I ⊗ B(-β))` computed via `k^2` conjugations of `k × k` blocks
`L'(a, b) = B(β) L(a, b) B(-β)` (`main.tex:854-864`). -/
noncomputable def blockRightConj {k : ℕ} [NeZero k] (B : Matrix (ZMod k) (ZMod k) ℂ)
    (η' : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦
    (B * (Matrix.of fun i j ↦ η' (p.1, i) (q.1, j)) * Bᴴ) p.2 q.2

/-- Exact equivalence of the two-step factored block conjugation with
`(B(β) ⊗ B(β)) ρ (B(-β) ⊗ B(-β))` (`main.tex:832-864`). -/
theorem blockRightConj_blockLeftConj_eq {k : ℕ} [NeZero k]
    (β : ZMod k → ℝ) (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    blockRightConj (mixerB k β) (blockLeftConj (mixerB k β) ρ) =
      (mixerB k β ⊗ₖ mixerB k β) * ρ * (mixerB k (-β) ⊗ₖ mixerB k (-β)) := by
  rw [mixerB_neg]
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [blockRightConj, blockLeftConj, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  calc ∑ y₂ : ZMod k, ∑ x₂ : ZMod k, ∑ y₁ : ZMod k, ∑ x₁ : ZMod k,
          mixerB k β r₂ x₂ * (mixerB k β r₁ x₁ * ρ (x₁, x₂) (y₁, y₂) *
            star (mixerB k β c₁ y₁)) * star (mixerB k β c₂ y₂)
      = ∑ y₁ : ZMod k, ∑ y₂ : ZMod k, ∑ x₁ : ZMod k, ∑ x₂ : ZMod k,
          mixerB k β r₁ x₁ * mixerB k β r₂ x₂ * ρ (x₁, x₂) (y₁, y₂) *
            (star (mixerB k β c₁ y₁) * star (mixerB k β c₂ y₂)) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        congr 1; ext y₁
        rw [Finset.sum_comm]
        congr 1; ext y₂
        rw [Finset.sum_comm]
        congr 1; ext x₁; congr 1; ext x₂; ring

/-- Arithmetic operation count for the classical level-$1$ simulation algorithm on a pair
`(u, v)` of degrees `d_u, d_v`:
- `d_u + d_v` local Kraus channels `\mathcal{E}_w`, each summing `k` diagonal conjugations
  on a `k^2 × k^2` matrix (`k * k^4 = k^5` ops each),
- two factored block conjugations (`2 * k^2 * (2 * k^3) = 4 * k^5` ops), and
- trace inner product `Tr(η O)` (`k^4` ops).
Total is bounded by `5 * k^5 * (d_u + d_v + 1)` (`O(k^5 (d_u + d_v))`, `main.tex:677, 822, 866`). -/
def classicalSimOpCount (k d_u d_v : ℕ) : ℕ :=
  (d_u + d_v) * (k * k ^ 4) + 2 * (k ^ 2 * (2 * k ^ 3)) + k ^ 4

/-- Explicit `O(k^5 (d_u + d_v + 1))` upper bound on `classicalSimOpCount`
(`main.tex:677, 822, 866`). -/
theorem classicalSimOpCount_le (k d_u d_v : ℕ) (hk : 1 ≤ k) :
    classicalSimOpCount k d_u d_v ≤ 5 * k ^ 5 * (d_u + d_v + 1) := by
  unfold classicalSimOpCount
  have hk4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by omega)
  have h1 : k * k ^ 4 = k ^ 5 := by ring
  have h2 : 2 * (k ^ 2 * (2 * k ^ 3)) = 4 * k ^ 5 := by ring
  rw [h1, h2]
  have hstep : (d_u + d_v) * k ^ 5 + 4 * k ^ 5 + k ^ 4 ≤ (d_u + d_v + 5) * k ^ 5 := by
    have : (d_u + d_v) * k ^ 5 + 4 * k ^ 5 + k ^ 5 = (d_u + d_v + 5) * k ^ 5 := by ring
    omega
  have hstep2 : (d_u + d_v + 5) * k ^ 5 ≤ 5 * k ^ 5 * (d_u + d_v + 1) := by
    have : 5 * k ^ 5 * (d_u + d_v + 1) = (5 * (d_u + d_v) + 5) * k ^ 5 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hstep.trans hstep2

end Papers.arxiv_2011_13420

end
