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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2011_13420.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Classical Simulation Definitions and Local Channels (Section 4.1)

Core definitions, reduced density matrices, trace expectation formula, and sequential local
quantum channels for Section 4.1 (`main.tex:702-760`) of `arXiv:2011.13420`. Imported publicly
by `Papers.arxiv_2011_13420.ClassicalSim`.
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix Kronecker

/-- The pure density matrix `|+⟩⟨+|` on a single `k`-dimensional qudit. -/
noncomputable def purePlusMat (k : ℕ) : Matrix (ZMod k) (ZMod k) ℂ :=
  Matrix.of fun r c ↦ plusVec k r * star (plusVec k c)

/-- `purePlusMat k` is a valid quantum density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_purePlusMat (k : ℕ) [NeZero k] :
    Cslib.Quantum.IsDensityMatrix (purePlusMat k) := by
  let ψ : EuclideanSpace ℂ (ZMod k) := WithLp.toLp 2 (plusVec k)
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 := congrArg Complex.re (dotProduct_star_plusVec (k := k))
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h1
      rw [← h1]
      congr 1; ext a
      change ‖plusVec k a‖ ^ 2 = (star (plusVec k a) * plusVec k a).re
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    nlinarith [norm_nonneg ψ]
  have heq : purePlusMat k = Cslib.Quantum.pureState ψ := by
    ext r c
    rw [Cslib.Quantum.pureState_apply]
    rfl
  rw [heq]
  exact Cslib.Quantum.isDensityMatrix_pureState hnorm

/-- Embedding of a two-qudit operator `M` onto qudit pair `(i, j)` inside a finite subset
`Λ : Finset (Fin n)` (assuming `i ∈ Λ`, `j ∈ Λ`, `i ≠ j`). -/
def liftPairOn {n k : ℕ} (Λ : Finset (Fin n)) (i j : Fin n) (hi : i ∈ Λ) (hj : j ∈ Λ)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Λ → ZMod k) (Λ → ZMod k) ℂ :=
  Matrix.of fun x y ↦ by
    classical
    exact if ∀ w : Λ, w.1 ≠ i → w.1 ≠ j → x w = y w
      then M (x ⟨i, hi⟩, x ⟨j, hj⟩) (y ⟨i, hi⟩, y ⟨j, hj⟩)
      else 0

/-- Two-qudit operator `M` lifted onto `(i, j)` of the full $n$-qudit system (`Fin n`). -/
def liftTwoQudit (n k : ℕ) (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.of fun x y ↦ by
    classical
    exact if ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
      then M (x i, x j) (y i, y j)
      else 0

/-- Swap operator `SWAP` on `ZMod k × ZMod k`. -/
def swapMat (k : ℕ) : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by classical exact if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Action of `swapMat` by conjugation swaps the two tensor factors. -/
theorem swapMat_conj_apply {k : ℕ} [NeZero k]
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (a b c d : ZMod k) :
    (swapMat k * M * (swapMat k)ᴴ) (a, b) (c, d) = M (b, a) (d, c) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single c]
    · simp only [and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `liftTwoQudit` with a diagonal matrix is diagonal. -/
theorem liftTwoQudit_diagonal (n k : ℕ) (i j : Fin n) (f : ZMod k × ZMod k → ℂ) :
    liftTwoQudit n k i j (Matrix.diagonal f) =
      Matrix.diagonal (fun x : Fin n → ZMod k ↦ f (x i, x j)) := by
  classical
  ext x y
  simp only [liftTwoQudit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    split_ifs with hrest hpair
    · exfalso
      apply hxy
      ext w
      by_cases hwi : w = i
      · subst hwi; exact congrArg Prod.fst hpair
      · by_cases hwj : w = j
        · subst hwj; exact congrArg Prod.snd hpair
        · exact hrest w hwi hwj
    · rfl
    · rfl

/-- `liftTwoQudit` respects scalar multiplication. -/
theorem liftTwoQudit_smul (n k : ℕ) (i j : Fin n) (c : ℂ)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    liftTwoQudit n k i j (c • M) = c • liftTwoQudit n k i j M := by
  classical
  ext x y
  simp only [liftTwoQudit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `liftTwoQudit` respects conjugate transpose. -/
theorem liftTwoQudit_conjTranspose (n k : ℕ) (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    (liftTwoQudit n k i j M)ᴴ = liftTwoQudit n k i j Mᴴ := by
  classical
  ext x y
  dsimp only [liftTwoQudit, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ w : Fin n, w ≠ i → w ≠ j → y w = x w) ↔
      (∀ w : Fin n, w ≠ i → w ≠ j → x w = y w) :=
    ⟨fun h w hi hj ↦ (h w hi hj).symm, fun h w hi hj ↦ (h w hi hj).symm⟩
  by_cases h : ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

/-- `liftTwoQudit` on distinct qudits `i ≠ j` is multiplicative. -/
theorem liftTwoQudit_mul {n k : ℕ} [NeZero k] {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    liftTwoQudit n k i j M * liftTwoQudit n k i j N = liftTwoQudit n k i j (M * N) := by
  classical
  ext x y
  dsimp only [Matrix.mul_apply, liftTwoQudit, Matrix.of_apply]
  by_cases hrest : ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
    let f : ZMod k × ZMod k → (Fin n → ZMod k) :=
      fun p ↦ Function.update (Function.update x i p.1) j p.2
    have hf_inj : Function.Injective f := by
      intro p q hpq
      ext
      · simpa [f, hij] using congrFun hpq i
      · simpa [f] using congrFun hpq j
    have hf_range : ∀ z : Fin n → ZMod k,
        (∀ w : Fin n, w ≠ i → w ≠ j → x w = z w) ↔ z ∈ Set.range f := by
      intro z
      constructor
      · intro hz
        refine ⟨(z i, z j), ?_⟩
        ext w
        by_cases hwj : w = j
        · subst hwj; simp [f]
        · by_cases hwi : w = i
          · subst hwi; simp [f, hij]
          · simp [f, hwj, hwi, hz w hwi hwj]
      · rintro ⟨p, rfl⟩ w hwi hwj
        simp [f, hwi, hwj]
    calc ∑ z : Fin n → ZMod k,
            (if ∀ w, w ≠ i → w ≠ j → x w = z w then M (x i, x j) (z i, z j) else 0) *
            (if ∀ w, w ≠ i → w ≠ j → z w = y w then N (z i, z j) (y i, y j) else 0)
        = ∑ z ∈ Finset.univ.image f,
            M (x i, x j) (z i, z j) * N (z i, z j) (y i, y j) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            have h1 : ∀ w, w ≠ i → w ≠ j → x w = z w := by
              rw [Finset.mem_image] at hz
              obtain ⟨p, _, rfl⟩ := hz
              exact (hf_range _).mpr ⟨p, rfl⟩
            have h2 : ∀ w, w ≠ i → w ≠ j → z w = y w :=
              fun w hi hj ↦ (h1 w hi hj).symm.trans (hrest w hi hj)
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          · intro z _ hz
            have hnot : ¬ ∀ w, w ≠ i → w ≠ j → x w = z w := by
              intro h1
              obtain ⟨p, hp⟩ := (hf_range z).mp h1
              exact hz (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
      _ = ∑ p : ZMod k × ZMod k, M (x i, x j) p * N p (y i, y j) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          congr 1; ext ⟨a, b⟩
          simp [f, hij]
  · simp only [hrest, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ w, w ≠ i → w ≠ j → x w = z w
    · have h2 : ¬ ∀ w, w ≠ i → w ≠ j → z w = y w :=
        fun h2 ↦ hrest (fun w hi hj ↦ (h1 w hi hj).trans (h2 w hi hj))
      simp [h2]
    · simp [h1]

/-- General $2$-local Hamiltonian `C = ∑_{u < v} C_{u,v}` (`main.tex:705`). -/
def twoLocalHamiltonian {n k : ℕ}
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then liftTwoQudit n k i j (C_pair i j) else 0

/-- Generalized level-$1$ QAOA state `|Ψ(β, γ)⟩ = B(β)^{\otimes n} e^{i γ C} |+^n⟩`
(`main.tex:712`). -/
noncomputable def genQaoa1State {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (B : (ZMod k → ℝ) → Matrix (ZMod k) (ZMod k) ℂ)
    (β : ZMod k → ℝ) (γ : ℝ) : (Fin n → ZMod k) → ℂ :=
  (tensorPow n k (B β) * NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair)) *ᵥ
    plusPowVec n k

/-- Pre-mixer state `|φ(γ)⟩ = e^{i γ C} |+^n⟩` on `n` qudits. -/
noncomputable def preMixerState {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (γ : ℝ) :
    (Fin n → ZMod k) → ℂ :=
  NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair) *ᵥ plusPowVec n k

/-- Insert values `(a, b)` at positions `(u, v)` (`u ≠ v`) into a configuration `z` on the
remaining vertices `{w // w ≠ u ∧ w ≠ v}`. -/
def insertPair {n k : ℕ} (u v : Fin n) (a b : ZMod k)
    (z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k) : Fin n → ZMod k :=
  fun w ↦
    if hu : w = u then a
    else if hv : w = v then b
    else z ⟨w, hu, hv⟩

/-- Canonical equivalence `(Fin n → ZMod k) ≃ (ZMod k × ZMod k) × ({w // w ≠ u ∧ w ≠ v} → ZMod k)`
for distinct `u ≠ v`. -/
def splitTwoQuditsEquiv {n k : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Fin n → ZMod k) ≃ (ZMod k × ZMod k) × ({w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k) where
  toFun x := ((x u, x v), fun w ↦ x w.1)
  invFun p := insertPair u v p.1.1 p.1.2 p.2
  left_inv x := by
    ext w
    dsimp only [insertPair]
    split_ifs with hu hv
    · subst hu; rfl
    · subst hv; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, z⟩
    ext
    · simp [insertPair]
    · simp [insertPair, huv.symm]
    · next w =>
      simp [insertPair, w.2.1, w.2.2]

/-- Two-qudit reduced density matrix
`\rho_{u,v} = \mathrm{Tr}_{w ∉ \{u,v\}}(e^{i γ C} |+^n⟩⟨+^n| e^{-i γ C})` (`main.tex:722`),
defined via `Cslib.Quantum.partialTraceRight` on the bipartition `{u, v}` vs `{w ≠ u, v}`. -/
noncomputable def reducedDensityTwoQudit {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let φ := preMixerState C_pair γ
  let ρfull : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
    Matrix.of fun x y ↦ φ x * star (φ y)
  Cslib.Quantum.partialTraceRight
    (ρfull.submatrix (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv).symm)

/-- Entry formula for `reducedDensityTwoQudit`. -/
theorem reducedDensityTwoQudit_apply {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v) (p q : ZMod k × ZMod k) :
    reducedDensityTwoQudit C_pair γ huv p q =
      ∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
        preMixerState C_pair γ (insertPair u v p.1 p.2 z) *
          star (preMixerState C_pair γ (insertPair u v q.1 q.2 z)) := by
  unfold reducedDensityTwoQudit
  rw [Cslib.Quantum.partialTraceRight_apply]
  rfl

/-- Expectation value formula (`main.tex:757`):
for any unitary `B(β)` with `B(-β) = B(β)ᴴ` and any two-qudit observable `O`,
`⟨Ψ(β, γ) | O_{u,v} | Ψ(β, γ)⟩ = Tr(ρ_{u,v} B(-β)^{\otimes 2} O B(β)^{\otimes 2})`. -/
theorem genQaoa1Expect_eq_trace {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (B : (ZMod k → ℝ) → Matrix (ZMod k) (ZMod k) ℂ)
    (hB_unit : ∀ β, B β ∈ Matrix.unitaryGroup (ZMod k) ℂ)
    (hB_neg : ∀ β, B (-β) = (B β)ᴴ)
    (β : ZMod k → ℝ) (γ : ℝ) {u v : Fin n} (huv : u ≠ v)
    (O : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    star (genQaoa1State C_pair B β γ) ⬝ᵥ
        (liftTwoQudit n k u v O *ᵥ genQaoa1State C_pair B β γ) =
      (reducedDensityTwoQudit C_pair γ huv *
        (B (-β) ⊗ₖ B (-β)) * O * (B β ⊗ₖ B β)).trace := by
  classical
  let φ := preMixerState C_pair γ
  let O' : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
    (B (-β) ⊗ₖ B (-β)) * O * (B β ⊗ₖ B β)
  have hconj_O :
      (tensorPow n k (B β))ᴴ * liftTwoQudit n k u v O * tensorPow n k (B β) =
        liftTwoQudit n k u v O' := by
    have hB_left : (B β)ᴴ * B β = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (hB_unit β)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [tensorPow_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, tensorPow_apply, Matrix.of_apply, liftTwoQudit,
      Matrix.conjTranspose_apply]
    have hsum :
        (∑ b : Fin n → ZMod k,
          (∑ a : Fin n → ZMod k,
            (∏ w : Fin n, star (B β (a w) (x w))) *
              (if ∀ w, w ≠ u → w ≠ v → a w = b w then O (a u, a v) (b u, b v) else 0)) *
          ∏ w : Fin n, B β (b w) (y w)) =
        (∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w)) *
          O' (x u, x v) (y u, y v) := by
      let rest := (Finset.univ.erase u).erase v
      have hpart : ∀ f : Fin n → ℂ,
          ∏ w : Fin n, f w = f u * f v * ∏ w ∈ rest, f w := by
        intro f
        have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hv_mem]
        ring
      have hinner : ∀ b : Fin n → ZMod k,
          (∑ a : Fin n → ZMod k,
            (∏ w : Fin n, star (B β (a w) (x w))) *
              (if ∀ w, w ≠ u → w ≠ v → a w = b w then O (a u, a v) (b u, b v) else 0)) =
          (∏ w ∈ rest, star (B β (b w) (x w))) *
            ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
              star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (b u, b v) := by
        intro b
        rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
          (fun p ↦
            (∏ w : Fin n, star (B β ((splitTwoQuditsEquiv huv).symm p w) (x w))) *
              if ∀ w, w ≠ u → w ≠ v → (splitTwoQuditsEquiv huv).symm p w = b w
              then O (p.1.1, p.1.2) (b u, b v) else 0)
          (fun a ↦ by
            have hinv : (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv a) = a :=
              (splitTwoQuditsEquiv huv).left_inv a
            rw [hinv]; rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ b w.1)]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          congr 1; ext a₁
          rw [Finset.mul_sum]
          congr 1; ext a₂
          have hcond : ∀ w : Fin n, w ≠ u → w ≠ v →
              insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w := by
            intro w hwu hwv; simp [insertPair, hwu, hwv]
          dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_symm_mk]
          have hite : (if ∀ w : Fin n, w ≠ u → w ≠ v →
                insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w
              then O (a₁, a₂) (b u, b v) else 0) = O (a₁, a₂) (b u, b v) :=
            ite_eq_left_of_eq_true _ _ (eq_true hcond)
          have hrest_eq :
              (∏ w ∈ rest, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) =
                ∏ w ∈ rest, star (B β (b w) (x w)) := by
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
            have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            simp [insertPair, h1, h2]
          calc (∏ w : Fin n, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  (if ∀ w : Fin n, w ≠ u → w ≠ v →
                      insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w
                    then O (a₁, a₂) (b u, b v) else 0)
              = (∏ w : Fin n, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  O (a₁, a₂) (b u, b v) := congrArg (_ * ·) hite
            _ = (star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) u) (x u)) *
                  star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) v) (x v)) *
                  ∏ w ∈ rest, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  O (a₁, a₂) (b u, b v) := by rw [hpart]
            _ = (∏ w ∈ rest, star (B β (b w) (x w))) *
                  (star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (b u, b v)) := by
                rw [hrest_eq]
                simp only [insertPair, ↓reduceDIte, huv.symm]
                ring
        · intro z _ hz
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hnot : ¬ ∀ w : Fin n, w ≠ u → w ≠ v →
              (splitTwoQuditsEquiv huv).symm (p, z) w = b w := by
            intro hall
            apply hz
            ext ⟨w, hwu, hwv⟩
            simpa [splitTwoQuditsEquiv, insertPair, hwu, hwv] using hall w hwu hwv
          have hite : (if ∀ w : Fin n, w ≠ u → w ≠ v →
                (splitTwoQuditsEquiv huv).symm (p, z) w = b w
              then O (p.1, p.2) (b u, b v) else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false hnot)
          exact (congrArg (_ * ·) hite).trans (mul_zero _)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
        (fun p ↦
          ((∏ w ∈ rest, star (B β ((splitTwoQuditsEquiv huv).symm p w) (x w))) *
            ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
              star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1.1, p.1.2)) *
          ∏ w : Fin n, B β ((splitTwoQuditsEquiv huv).symm p w) (y w))
        (fun b ↦ by
          have hinv : (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv b) = b :=
            (splitTwoQuditsEquiv huv).left_inv b
          rw [hinv]; rfl)]
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ p : ZMod k × ZMod k, ∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
            ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
              ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
            ∏ w : Fin n, B β (insertPair u v p.1 p.2 z w) (y w)) =
          (∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
            ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1)) *
          O' (x u, x v) (y u, y v) := by
        have hO' :
            O' (x u, x v) (y u, y v) =
              ∑ p : ZMod k × ZMod k,
                (∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
                (B β p.1 (y u) * B β p.2 (y v)) := by
          unfold O'
          rw [hB_neg β]
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type]
        rw [hO', Finset.mul_sum]
        congr 1; ext p
        rw [Finset.sum_mul]
        congr 1; ext z
        rw [hpart (fun w ↦ B β (insertPair u v p.1 p.2 z w) (y w))]
        have hrest_prod :
            (∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
            (∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w)) =
            ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
              (Finset.mem_erase.mp hw).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2.2,
              Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun w hw ↦ ?_)
          have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
          have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [insertPair, h1, h2]
        have hu_val : insertPair u v p.1 p.2 z u = p.1 := by simp [insertPair]
        have hv_val : insertPair u v p.1 p.2 z v = p.2 := by simp [insertPair, huv.symm]
        rw [hu_val, hv_val]
        calc ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
                ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
              (B β p.1 (y u) * B β p.2 (y v) *
                ∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w))
            = ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
                (∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w))) *
              ((∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
                (B β p.1 (y u) * B β p.2 (y v))) := by ring
          _ = _ := by rw [hrest_prod]
      dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_symm_mk]
      rw [hfactor]
      congr 1
      calc (∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
              ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1))
          = ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
              ∑ c : ZMod k, star (B β c (x w.1)) * B β c (y w.1) :=
            (Fintype.prod_sum
              (fun (w : {w : Fin n // w ≠ u ∧ w ≠ v}) (c : ZMod k) ↦
                star (B β c (x w.1)) * B β c (y w.1))).symm
        _ = ∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w) := by
            refine Finset.prod_bij (fun w _ ↦ w.1)
              (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2.2,
                Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
                (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
              (fun w _ ↦ ?_)
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum]
    have hprod_id :
        (∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w)) =
          if ∀ w, w ≠ u → w ≠ v → x w = y w then 1 else 0 := by
      rw [hB_left]
      by_cases hrest : ∀ w, w ≠ u → w ≠ v → x w = y w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
        refine Finset.prod_eq_one fun w hw ↦ ?_
        have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
        have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [Matrix.one_apply, hrest w h2 h1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hrest)]
        push Not at hrest
        obtain ⟨w, hwu, hwv, hxy⟩ := hrest
        refine Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩) ?_
        simp [hxy]
    rw [hprod_id]
    split_ifs <;> simp
  have hstate : genQaoa1State C_pair B β γ = tensorPow n k (B β) *ᵥ φ := by
    unfold genQaoa1State
    dsimp only [φ]
    unfold preMixerState
    rw [Matrix.mulVec_mulVec]
  have htr : Matrix.trace (reducedDensityTwoQudit C_pair γ huv * O') =
      ∑ p : ZMod k × ZMod k, ∑ q : ZMod k × ZMod k,
        reducedDensityTwoQudit C_pair γ huv p q * O' q p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hrhs :
      reducedDensityTwoQudit C_pair γ huv *
        Matrix.kroneckerMap (· * ·) (B (-β)) (B (-β)) * O *
        Matrix.kroneckerMap (· * ·) (B β) (B β) =
      reducedDensityTwoQudit C_pair γ huv * O' := by
    simp only [O', Matrix.mul_assoc]
  rw [hstate, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hconj_O, hrhs, htr]
  simp only [reducedDensityTwoQudit_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, liftTwoQudit, Matrix.of_apply]
  rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
    (fun px ↦ star (φ (insertPair u v px.1.1 px.1.2 px.2)) *
      ∑ y : Fin n → ZMod k,
        (if ∀ w, w ≠ u → w ≠ v → insertPair u v px.1.1 px.1.2 px.2 w = y w
          then O' px.1 (y u, y v) else 0) * φ y)
    (fun x ↦ by
      have hx : insertPair u v (x u) (x v) (fun w ↦ x w.1) = x :=
        (splitTwoQuditsEquiv huv).symm_apply_apply x
      dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_mk]
      simp only [hx])]
  rw [Fintype.sum_prod_type]
  have hcollapse : ∀ (p : ZMod k × ZMod k) (z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k),
      (∑ y : Fin n → ZMod k,
        (if ∀ w, w ≠ u → w ≠ v → insertPair u v p.1 p.2 z w = y w
          then O' p (y u, y v) else 0) * φ y) =
      ∑ q : ZMod k × ZMod k, O' p q * φ (insertPair u v q.1 q.2 z) := by
    intro p z
    rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
      (fun py ↦
        (if ∀ w, w ≠ u → w ≠ v →
            insertPair u v p.1 p.2 z w = insertPair u v py.1.1 py.1.2 py.2 w
          then O' p py.1 else 0) * φ (insertPair u v py.1.1 py.1.2 py.2))
      (fun y ↦ by
        have hy : insertPair u v (y u) (y v) (fun w ↦ y w.1) = y :=
          (splitTwoQuditsEquiv huv).symm_apply_apply y
        dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_mk]
        simp only [hy])]
    rw [Fintype.sum_prod_type]
    congr 1; ext q
    rw [Finset.sum_eq_single z]
    · have hcond : ∀ w : Fin n, w ≠ u → w ≠ v →
          insertPair u v p.1 p.2 z w = insertPair u v q.1 q.2 z w := by
        intro w hwu hwv; simp [insertPair, hwu, hwv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    · intro z' _ hz'
      have hnot : ¬ ∀ w : Fin n, w ≠ u → w ≠ v →
          insertPair u v p.1 p.2 z w = insertPair u v q.1 q.2 z' w := by
        intro hall
        apply hz'
        ext ⟨w, hwu, hwv⟩
        simpa [insertPair, hwu, hwv] using (hall w hwu hwv).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- Three-qudit embedding of a two-qudit operator acting on `(qudit 1, qudit 3)` of
`(ZMod k × ZMod k) × ZMod k`. -/
def liftToThree13 {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix ((ZMod k × ZMod k) × ZMod k) ((ZMod k × ZMod k) × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by
    classical exact if p.1.2 = q.1.2 then M (p.1.1, p.2) (q.1.1, q.2) else 0

/-- Three-qudit embedding of a two-qudit operator acting on `(qudit 2, qudit 3)` of
`(ZMod k × ZMod k) × ZMod k`. -/
def liftToThree23 {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix ((ZMod k × ZMod k) × ZMod k) ((ZMod k × ZMod k) × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by
    classical exact if p.1.1 = q.1.1 then M (p.1.2, p.2) (q.1.2, q.2) else 0

/-- Local two-qudit quantum channel
`\mathcal{E}_w(\eta) = \mathrm{Tr}_3 [ e^{i\gamma (C_{u,w}+C_{v,w})} (\eta \otimes |+⟩⟨+|)
e^{-i\gamma (C_{u,w}+C_{v,w})} ]` (`main.tex:745`). -/
noncomputable def localChannel {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let U := NormedSpace.exp
    ((I * (γ : ℂ)) • (liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w)))
  Cslib.Quantum.partialTraceRight (U * (η ⊗ₖ purePlusMat k) * Uᴴ)

/-- `localChannel` is the identity whenever `C_{u,w} = 0` and `C_{v,w} = 0` (`main.tex:748`). -/
theorem localChannel_eq_id_of_zero {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v w : Fin n) (huw : C_pair u w = 0) (hvw : C_pair v w = 0)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    localChannel C_pair γ u v w η = η := by
  unfold localChannel
  dsimp only
  have h0 : liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w) = 0 := by
    rw [huw, hvw]
    ext p q
    classical
    simp [liftToThree13, liftToThree23]
  rw [h0, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Cslib.Quantum.partialTraceRight_kronecker]
  have htr : (purePlusMat k).trace = 1 := (isDensityMatrix_purePlusMat k).trace_eq_one
  rw [htr, one_smul]

/-- Sequential level-$1$ simulation algorithm (`main.tex:728-742`):
initializes `\eta_0 = e^{i\gamma C_{u,v}} |+⟩⟨+|^{\otimes 2} e^{-i\gamma C_{u,v}}` and
applies `\mathcal{E}_w` sequentially over all vertices `w` in a list `ws`. -/
noncomputable def simReducedDensity {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v : Fin n) (ws : List (Fin n)) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let U0 := NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v)
  let η0 := U0 * (purePlusMat k ⊗ₖ purePlusMat k) * U0ᴴ
  ws.foldl (fun η w ↦ localChannel C_pair γ u v w η) η0

/-- For diagonal $2$-local Hamiltonians `C_{i,j} = diag(d_{i,j})`, `localChannel` simplifies
to an explicit Hadamard-product / diagonal-Kraus formula. -/
theorem localChannel_diagonal {n k : ℕ} [NeZero k]
    (d : Fin n → Fin n → ZMod k × ZMod k → ℝ)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (p q : ZMod k × ZMod k) :
    localChannel (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ u v w η p q =
      ((k : ℂ)⁻¹) *
        (∑ a : ZMod k,
          Complex.exp (I * (γ : ℂ) * ((d u w (p.1, a) + d v w (p.2, a) : ℝ) : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ))) *
        η p q := by
  classical
  unfold localChannel
  let f : (ZMod k × ZMod k) × ZMod k → ℂ := fun t ↦
    I * (γ : ℂ) * ((d u w (t.1.1, t.2) + d v w (t.1.2, t.2) : ℝ) : ℂ)
  have hdiag :
      (I * (γ : ℂ)) •
        (liftToThree13 (Matrix.diagonal fun ab ↦ (d u w ab : ℂ)) +
         liftToThree23 (Matrix.diagonal fun ab ↦ (d v w ab : ℂ))) =
      Matrix.diagonal f := by
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, liftToThree13, liftToThree23, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul, f]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃
    · subst h1; subst h2; subst h3; simp [mul_add]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  have hexp :
      NormedSpace.exp (Matrix.diagonal f) = Matrix.diagonal (fun t ↦ Complex.exp (f t)) :=
    exp_diagonal_complex f
  rw [hdiag, hexp, Cslib.Quantum.partialTraceRight_apply]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.kroneckerMap_apply, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  have hplus : ∀ a : ZMod k, purePlusMat k a a = (k : ℂ)⁻¹ := by
    intro a
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    simp only [purePlusMat, Matrix.of_apply, plusVec_apply, RCLike.star_def, map_inv₀,
      Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
  simp_rw [hplus]
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1; ext a
  have hconj : (starRingEnd ℂ) (f (q, a)) =
      -I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ) := by
    simp only [f, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hconj]
  ring

/-- Entry formula for `purePlusMat`. -/
theorem purePlusMat_apply (k : ℕ) (r c : ZMod k) :
    purePlusMat k r c = plusVec k r * star (plusVec k c) := by rfl

/-- Entry formula for `liftTwoQudit`. -/
theorem liftTwoQudit_apply (n k : ℕ) (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (x y : Fin n → ZMod k) :
    liftTwoQudit n k i j M x y =
      if ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
      then M (x i, x j) (y i, y j)
      else 0 := by
  classical
  dsimp only [liftTwoQudit, Matrix.of_apply]

/-- Definitional formula for `twoLocalHamiltonian`. -/
theorem twoLocalHamiltonian_eq {n k : ℕ}
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    twoLocalHamiltonian C_pair =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then liftTwoQudit n k i j (C_pair i j) else 0 := by rfl

/-- Definitional formula for `preMixerState`. -/
theorem preMixerState_eq {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (γ : ℝ) :
    preMixerState C_pair γ =
      NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair) *ᵥ plusPowVec n k := by rfl

/-- Evaluation formula for `insertPair`. -/
theorem insertPair_apply {n k : ℕ} (u v : Fin n) (a b : ZMod k)
    (z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k) (w : Fin n) :
    insertPair u v a b z w =
      if hu : w = u then a else if hv : w = v then b else z ⟨w, hu, hv⟩ := by rfl

/-- Inverse action of `splitTwoQuditsEquiv`. -/
theorem splitTwoQuditsEquiv_symm_apply {n k : ℕ} {u v : Fin n} (huv : u ≠ v)
    (p : (ZMod k × ZMod k) × ({w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k)) :
    (splitTwoQuditsEquiv huv (k := k)).symm p = insertPair u v p.1.1 p.1.2 p.2 := by rfl

/-- Definitional formula for `reducedDensityTwoQudit`. -/
theorem reducedDensityTwoQudit_eq {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v) :
    reducedDensityTwoQudit C_pair γ huv =
      let φ := preMixerState C_pair γ
      let ρfull : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
        Matrix.of fun x y ↦ φ x * star (φ y)
      Cslib.Quantum.partialTraceRight
        (ρfull.submatrix (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv).symm) := by rfl

/-- Entry formula for `liftToThree13`. -/
theorem liftToThree13_apply {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (p q : (ZMod k × ZMod k) × ZMod k) :
    liftToThree13 M p q =
      if p.1.2 = q.1.2 then M (p.1.1, p.2) (q.1.1, q.2) else 0 := by
  classical
  dsimp only [liftToThree13, Matrix.of_apply]

/-- Entry formula for `liftToThree23`. -/
theorem liftToThree23_apply {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (p q : (ZMod k × ZMod k) × ZMod k) :
    liftToThree23 M p q =
      if p.1.1 = q.1.1 then M (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  classical
  dsimp only [liftToThree23, Matrix.of_apply]

/-- Definitional formula for `localChannel`. -/
theorem localChannel_eq {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    localChannel C_pair γ u v w η =
      let U := NormedSpace.exp
        ((I * (γ : ℂ)) • (liftToThree13 (C_pair u w) + liftToThree23 (C_pair v w)))
      Cslib.Quantum.partialTraceRight (U * (η ⊗ₖ purePlusMat k) * Uᴴ) := by rfl

/-- Definitional formula for `simReducedDensity`. -/
theorem simReducedDensity_eq {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v : Fin n) (ws : List (Fin n)) :
    simReducedDensity C_pair γ u v ws =
      let U0 := NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v)
      let η0 := U0 * (purePlusMat k ⊗ₖ purePlusMat k) * U0ᴴ
      ws.foldl (fun η w ↦ localChannel C_pair γ u v w η) η0 := by rfl

end Papers.arxiv_2011_13420

end
