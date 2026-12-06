module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rogozin, "The Distributive Full
   Lambek Calculus with Modal Operators", arXiv:2003.09975, https://arxiv.org/abs/2003.09975.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09975.ResiduatedModalAlgebra

/-!
# Perfect Distributive Residuated Lattices, Canonical Extensions, and Discrete Duality

Formalizes the second half of Section 3 (`Rogozin.tex:370-444`) of Daniel Rogozin,
*"The Distributive Full Lambek Calculus with Modal Operators"*:
- `IsPerfectDistribResiduatedLattice`: perfect distributive residuated lattices, together with
  complete operator / dual-operator properties of product and residuals;
- `CanonicalExt.instIsPerfectDistribResiduatedLattice` (`Rogozin.tex:381-400`): canonical
  extension $\mathcal{L}^\sigma = \langle L^\sigma, \cdot^\sigma, \setminus^\pi, /^\pi, \varepsilon
  \rangle$ of a bounded distributive residuated lattice, plus the filter/ideal extension formulas;
- `ComplexUpSet` and `dualResiduatedFrame`: complex algebra $\mathcal{F}^+$ of upward-closed
  sets of a ternary Kripke frame and dual frame $\mathcal{R}_+$ of completely join-irreducible
  elements of a perfect distributive residuated lattice;
- **Theorem `\label{restheorem}`** (`Rogozin.tex:420-444`): discrete duality isomorphisms
  $\mathcal{R} \cong (\mathcal{R}_+)^+$ and $\mathcal{F} \cong (\mathcal{F}^+)_+$.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual

/-! ### Perfect Distributive Residuated Lattices -/

/-- A **perfect distributive residuated lattice** (`Rogozin.tex:370-377`): a residuated monoid
whose lattice reduct is a perfect distributive lattice. -/
class IsPerfectDistribResiduatedLattice (R : Type*) extends
    IsPerfectDistribLattice R, Monoid R where
  /-- Left residual $a \setminus b$. -/
  ldiv : R → R → R
  /-- Right residual $b / a$. -/
  rdiv : R → R → R
  /-- Right residuation equivalence $a \cdot b \le c \iff a \le c / b$. -/
  mul_le_iff_le_rdiv : ∀ a b c : R, a * b ≤ c ↔ a ≤ rdiv c b
  /-- Left residuation equivalence $a \cdot b \le c \iff b \le a \setminus c$. -/
  mul_le_iff_le_ldiv : ∀ a b c : R, a * b ≤ c ↔ b ≤ ldiv a c

namespace IsPerfectDistribResiduatedLattice

/-- View an `IsPerfectDistribResiduatedLattice R` as a `DistribResiduatedLattice R`. -/
@[instance_reducible]
def toDistribResiduatedLattice (R : Type*) [IsPerfectDistribResiduatedLattice R] :
    DistribResiduatedLattice R where
  ldiv := IsPerfectDistribResiduatedLattice.ldiv
  rdiv := IsPerfectDistribResiduatedLattice.rdiv
  mul_le_iff_le_rdiv := IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv
  mul_le_iff_le_ldiv := IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv
  le_sup_inf := fun _ _ _ ↦ le_sup_inf

section CompleteOperators

variable {R : Type*} [IsPerfectDistribResiduatedLattice R]

lemma mul_mono {a₁ a₂ b₁ b₂ : R} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ := by
  have h1 : a₁ * b₁ ≤ a₂ * b₁ :=
    (mul_le_iff_le_rdiv a₁ b₁ (a₂ * b₁)).mpr
      (ha.trans ((mul_le_iff_le_rdiv a₂ b₁ (a₂ * b₁)).mp le_rfl))
  have h2 : a₂ * b₁ ≤ a₂ * b₂ :=
    (mul_le_iff_le_ldiv a₂ b₁ (a₂ * b₂)).mpr
      (hb.trans ((mul_le_iff_le_ldiv a₂ b₂ (a₂ * b₂)).mp le_rfl))
  exact h1.trans h2

/-- Multiplication preserves arbitrary suprema in its left argument. -/
theorem sSup_mul (S : Set R) (b : R) : sSup S * b = sSup ((· * b) '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [mul_le_iff_le_rdiv]
    refine sSup_le fun a ha ↦ (mul_le_iff_le_rdiv a b _).mp (le_sSup ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mono (le_sSup ha) le_rfl

/-- Multiplication preserves arbitrary suprema in its right argument. -/
theorem mul_sSup (a : R) (S : Set R) : a * sSup S = sSup ((a * ·) '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [mul_le_iff_le_ldiv]
    refine sSup_le fun b hb ↦ (mul_le_iff_le_ldiv a b _).mp (le_sSup ⟨b, hb, rfl⟩)
  · rintro _ ⟨b, hb, rfl⟩
    exact mul_mono le_rfl (le_sSup hb)

/-- Right residual preserves arbitrary infima in its numerator. -/
theorem sInf_rdiv (S : Set R) (b : R) : rdiv (sInf S) b = sInf ((fun x ↦ rdiv x b) '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← mul_le_iff_le_rdiv]
    exact ((mul_le_iff_le_rdiv _ b _).mpr le_rfl).trans (sInf_le hx)
  · rw [← mul_le_iff_le_rdiv]
    refine le_sInf fun x hx ↦ ?_
    rw [mul_le_iff_le_rdiv]
    exact sInf_le ⟨x, hx, rfl⟩

/-- Right residual turns arbitrary suprema in its denominator into infima. -/
theorem sSup_rdiv (a : R) (S : Set R) : rdiv a (sSup S) = sInf ((fun y ↦ rdiv a y) '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [← mul_le_iff_le_rdiv]
    exact (mul_mono le_rfl (le_sSup hy)).trans ((mul_le_iff_le_rdiv _ _ a).mpr le_rfl)
  · rw [← mul_le_iff_le_rdiv, mul_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mul_le_iff_le_rdiv]
    exact sInf_le ⟨y, hy, rfl⟩

/-- Left residual preserves arbitrary infima in its numerator. -/
theorem sInf_ldiv (a : R) (S : Set R) : ldiv a (sInf S) = sInf ((fun y ↦ ldiv a y) '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [← mul_le_iff_le_ldiv]
    exact ((mul_le_iff_le_ldiv a _ _).mpr le_rfl).trans (sInf_le hy)
  · rw [← mul_le_iff_le_ldiv]
    refine le_sInf fun y hy ↦ ?_
    rw [mul_le_iff_le_ldiv]
    exact sInf_le ⟨y, hy, rfl⟩

/-- Left residual turns arbitrary suprema in its denominator into infima. -/
theorem sSup_ldiv (S : Set R) (b : R) : ldiv (sSup S) b = sInf ((fun x ↦ ldiv x b) '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← mul_le_iff_le_ldiv]
    exact (mul_mono (le_sSup hx) le_rfl).trans ((mul_le_iff_le_ldiv _ _ b).mpr le_rfl)
  · rw [← mul_le_iff_le_ldiv, sSup_mul]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mul_le_iff_le_ldiv]
    exact sInf_le ⟨x, hx, rfl⟩

end CompleteOperators

end IsPerfectDistribResiduatedLattice

/-! ### Canonical Extension of a Bounded Distributive Residuated Lattice -/

namespace CanonicalExt

section Residuated

variable {L : Type*} [DistribResiduatedLattice L]

/-- Multiplication $U \cdot^\sigma V$ on the canonical extension `CanonicalExt L`. -/
def mul (U V : CanonicalExt L) : CanonicalExt L where
  carrier := {Z : PrimeSpectrumBDL L | ∃ X ∈ U, ∃ Y ∈ V,
    setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L)}
  isUpperSet' := by
    rintro Z₁ Z₂ hle ⟨X, hXU, Y, hYV, hsub⟩
    exact ⟨X, hXU, Y, hYV, hsub.trans hle⟩

/-- Left residual $U \setminus^\pi V$ on `CanonicalExt L`. -/
def ldiv (U V : CanonicalExt L) : CanonicalExt L where
  carrier := {Y : PrimeSpectrumBDL L | ∀ X Z : PrimeSpectrumBDL L,
    setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L) → X ∈ U → Z ∈ V}
  isUpperSet' := by
    rintro Y₁ Y₂ hle hY₁ X Z hsub hXU
    refine hY₁ X Z (fun w ⟨x, hx, y, hy, hweq⟩ ↦ hsub ⟨x, hx, y, hle hy, hweq⟩) hXU

/-- Right residual $V /^\pi U$ on `CanonicalExt L`. -/
def rdiv (V U : CanonicalExt L) : CanonicalExt L where
  carrier := {X : PrimeSpectrumBDL L | ∀ Y Z : PrimeSpectrumBDL L,
    setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L) → Y ∈ U → Z ∈ V}
  isUpperSet' := by
    rintro X₁ X₂ hle hX₁ Y Z hsub hYU
    refine hX₁ Y Z (fun w ⟨x, hx, y, hy, hweq⟩ ↦ hsub ⟨x, hle hx, y, hy, hweq⟩) hYU

instance instMul : Mul (CanonicalExt L) := ⟨CanonicalExt.mul⟩
instance instOne : One (CanonicalExt L) := ⟨CanonicalExt.embed L 1⟩

@[simp] lemma mem_mul_iff {U V : CanonicalExt L} {Z : PrimeSpectrumBDL L} :
    Z ∈ U * V ↔ ∃ X ∈ U, ∃ Y ∈ V, setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L) :=
  Iff.rfl

@[simp] lemma mem_one_iff {Z : PrimeSpectrumBDL L} :
    Z ∈ (1 : CanonicalExt L) ↔ (1 : L) ∈ Z :=
  Iff.rfl

@[simp] lemma mem_ldiv_iff {U V : CanonicalExt L} {Y : PrimeSpectrumBDL L} :
    Y ∈ CanonicalExt.ldiv U V ↔ ∀ X Z : PrimeSpectrumBDL L,
      setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L) → X ∈ U → Z ∈ V :=
  Iff.rfl

@[simp] lemma mem_rdiv_iff {V U : CanonicalExt L} {X : PrimeSpectrumBDL L} :
    X ∈ CanonicalExt.rdiv V U ↔ ∀ Y Z : PrimeSpectrumBDL L,
      setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (Z.1 : Set L) → Y ∈ U → Z ∈ V :=
  Iff.rfl

/-- **Lemma (`Rogozin.tex:381-400`)**: the canonical extension $\mathcal{L}^\sigma$ of a bounded
distributive residuated lattice is a perfect distributive residuated lattice. -/
noncomputable instance instIsPerfectDistribResiduatedLattice :
    IsPerfectDistribResiduatedLattice (CanonicalExt L) where
  mul_assoc U V W := by
    ext Z
    simp only [mem_mul_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, ⟨X, hXU, Y, hYV, hXYA⟩, C, hCW, hACZ⟩
      have hX_YC : setMul (X.1 : Set L) (filterMul Y.1 C.1 : Set L) ⊆ (Z.1 : Set L) := by
        rintro _ ⟨x, hx, u, hu, rfl⟩
        change ∃ y ∈ Y.1, ∃ c ∈ C.1, y * c ≤ u at hu
        obtain ⟨y, hy, c, hc, hycu⟩ := hu
        have hxy : x * y ∈ A.1 := hXYA ⟨x, hx, y, hy, rfl⟩
        have hxyc : (x * y) * c ∈ Z.1 := hACZ ⟨x * y, hxy, c, hc, rfl⟩
        rw [mul_assoc] at hxyc
        exact Z.1.mem_of_le (ResiduatedLattice.mul_mono le_rfl hycu) hxyc
      obtain ⟨X', B', hX'p, hB'p, hXX', hYCB', hX'B'Z⟩ :=
        exists_isPrime_filterMul_subset Z.2 hX_YC
      have hYC : setMul (Y.1 : Set L) (C.1 : Set L) ⊆ (B' : Set L) :=
        (filterMul_subset_pfilter_iff Y.1 C.1 B').mpr hYCB'
      obtain ⟨Y', C', hY'p, hC'p, hYY', hCC', hY'C'B'⟩ :=
        exists_isPrime_filterMul_subset hB'p hYC
      exact ⟨⟨X', hX'p⟩, U.isUpperSet hXX' hXU,
        ⟨B', hB'p⟩, ⟨⟨Y', hY'p⟩, V.isUpperSet hYY' hYV,
          ⟨C', hC'p⟩, W.isUpperSet hCC' hCW, hY'C'B'⟩, hX'B'Z⟩
    · rintro ⟨X, hXU, B, ⟨Y, hYV, C, hCW, hYCB⟩, hXBZ⟩
      have hXY_C : setMul (filterMul X.1 Y.1 : Set L) (C.1 : Set L) ⊆ (Z.1 : Set L) := by
        rintro _ ⟨u, hu, c, hc, rfl⟩
        change ∃ x ∈ X.1, ∃ y ∈ Y.1, x * y ≤ u at hu
        obtain ⟨x, hx, y, hy, hxyu⟩ := hu
        have hyc : y * c ∈ B.1 := hYCB ⟨y, hy, c, hc, rfl⟩
        have hxyc : x * (y * c) ∈ Z.1 := hXBZ ⟨x, hx, y * c, hyc, rfl⟩
        rw [← mul_assoc] at hxyc
        exact Z.1.mem_of_le (ResiduatedLattice.mul_mono hxyu le_rfl) hxyc
      obtain ⟨A', C', hA'p, hC'p, hXYA', hCC', hA'C'Z⟩ :=
        exists_isPrime_filterMul_subset Z.2 hXY_C
      have hXY : setMul (X.1 : Set L) (Y.1 : Set L) ⊆ (A' : Set L) :=
        (filterMul_subset_pfilter_iff X.1 Y.1 A').mpr hXYA'
      obtain ⟨X', Y', hX'p, hY'p, hXX', hYY', hX'Y'A'⟩ :=
        exists_isPrime_filterMul_subset hA'p hXY
      exact ⟨⟨A', hA'p⟩, ⟨⟨X', hX'p⟩, U.isUpperSet hXX' hXU,
          ⟨Y', hY'p⟩, V.isUpperSet hYY' hYV, hX'Y'A'⟩,
        ⟨C', hC'p⟩, W.isUpperSet hCC' hCW, hA'C'Z⟩
  one_mul U := by
    ext Z
    simp only [mem_mul_iff, mem_one_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, h1X, Y, hYU, hXYZ⟩
      refine U.isUpperSet (fun y hy ↦ ?_) hYU
      have h := hXYZ ⟨1, h1X, y, hy, rfl⟩
      simpa using h
    · intro hZU
      have hsub : setMul ((Order.PFilter.principal (1 : L) : Order.PFilter L) : Set L)
          (Z.1 : Set L) ⊆ (Z.1 : Set L) := by
        rintro _ ⟨x, hx, z, hz, rfl⟩
        have h1x : (1 : L) ≤ x := hx
        exact Z.1.mem_of_le (by simpa using ResiduatedLattice.mul_mono h1x (le_rfl : z ≤ z)) hz
      obtain ⟨X', Z', hX'p, hZ'p, h1X', hZZ', hX'Z'Z⟩ :=
        exists_isPrime_filterMul_subset Z.2 hsub
      exact ⟨⟨X', hX'p⟩, h1X' (le_rfl : (1 : L) ≤ 1),
        ⟨Z', hZ'p⟩, U.isUpperSet hZZ' hZU, hX'Z'Z⟩
  mul_one U := by
    ext Z
    simp only [mem_mul_iff, mem_one_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hXU, Y, h1Y, hXYZ⟩
      refine U.isUpperSet (fun x hx ↦ ?_) hXU
      have h := hXYZ ⟨x, hx, 1, h1Y, rfl⟩
      simpa using h
    · intro hZU
      have hsub : setMul (Z.1 : Set L)
          ((Order.PFilter.principal (1 : L) : Order.PFilter L) : Set L) ⊆ (Z.1 : Set L) := by
        rintro _ ⟨z, hz, y, hy, rfl⟩
        have h1y : (1 : L) ≤ y := hy
        exact Z.1.mem_of_le (by simpa using ResiduatedLattice.mul_mono (le_rfl : z ≤ z) h1y) hz
      obtain ⟨Z', Y', hZ'p, hY'p, hZZ', h1Y', hZ'Y'Z⟩ :=
        exists_isPrime_filterMul_subset Z.2 hsub
      exact ⟨⟨Z', hZ'p⟩, U.isUpperSet hZZ' hZU,
        ⟨Y', hY'p⟩, h1Y' (le_rfl : (1 : L) ≤ 1), hZ'Y'Z⟩
  ldiv := CanonicalExt.ldiv
  rdiv := CanonicalExt.rdiv
  mul_le_iff_le_rdiv U V W := by
    refine ⟨fun h {X} hXU Y Z hXYZ hYV ↦ @h Z ⟨X, hXU, Y, hYV, hXYZ⟩, fun h ↦ ?_⟩
    rintro Z ⟨X, hXU, Y, hYV, hXYZ⟩
    exact @h X hXU Y Z hXYZ hYV
  mul_le_iff_le_ldiv U V W := by
    refine ⟨fun h {Y} hYV X Z hXYZ hXU ↦ @h Z ⟨X, hXU, Y, hYV, hXYZ⟩, fun h ↦ ?_⟩
    rintro Z ⟨X, hXU, Y, hYV, hXYZ⟩
    exact @h Y hYV X Z hXYZ hXU

/-- Canonical embedding `CanonicalExt.embed L` preserves multiplication. -/
theorem embed_mul (a b : L) :
    CanonicalExt.embed L (a * b) = CanonicalExt.embed L a * CanonicalExt.embed L b := by
  ext Z
  simp only [mem_embed_iff, mem_mul_iff]
  refine ⟨fun hab ↦ ?_, ?_⟩
  · have hsub : setMul ((Order.PFilter.principal a : Order.PFilter L) : Set L)
        ((Order.PFilter.principal b : Order.PFilter L) : Set L) ⊆ (Z.1 : Set L) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Z.1.mem_of_le (ResiduatedLattice.mul_mono hx hy) hab
    obtain ⟨X', Y', hX'p, hY'p, haX', hbY', hX'Y'Z⟩ :=
      exists_isPrime_filterMul_subset Z.2 hsub
    exact ⟨⟨X', hX'p⟩, haX' (le_rfl : a ≤ a), ⟨Y', hY'p⟩, hbY' (le_rfl : b ≤ b), hX'Y'Z⟩
  · rintro ⟨X, haX, Y, hbY, hXYZ⟩
    exact hXYZ ⟨a, haX, b, hbY, rfl⟩

/-- Canonical embedding `CanonicalExt.embed L` preserves left residuals. -/
theorem embed_ldiv (a b : L) :
    CanonicalExt.embed L (ResiduatedLatticeOps.ldiv a b) =
      CanonicalExt.ldiv (CanonicalExt.embed L a) (CanonicalExt.embed L b) := by
  refine le_antisymm ?_ ?_
  · refine (IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp ?_
    rw [← embed_mul]
    exact OrderHomClass.mono (CanonicalExt.embed L)
      ((ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr le_rfl)
  · intro Y hY
    change ResiduatedLatticeOps.ldiv a b ∈ Y
    by_contra hnot
    let F : Order.PFilter L := filterMul (Order.PFilter.principal a) Y.1
    have hbF : b ∉ F := by
      rintro ⟨x, hx, y, hy, hxyb⟩
      have hax : a ≤ x := hx
      have hayb : a * y ≤ b := (ResiduatedLattice.mul_mono hax le_rfl).trans hxyb
      exact hnot (Y.1.mem_of_le ((ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp hayb) hy)
    have hdisj : Disjoint (F : Set L) ((Order.Ideal.principal b : Order.Ideal L) : Set L) := by
      rw [Set.disjoint_left]
      intro z hzF hzb
      have hzb' : z ≤ b := hzb
      exact hbF (F.mem_of_le hzb' hzF)
    obtain ⟨Z, hZp, hFZ, hbZ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have haY_Z : setMul ((Order.PFilter.principal a : Order.PFilter L) : Set L)
        (Y.1 : Set L) ⊆ (Z : Set L) :=
      ((filterMul_subset_pfilter_iff (Order.PFilter.principal a) Y.1 Z).mpr hFZ)
    obtain ⟨X', Y', hX'p, hY'p, haX', hYY', hX'Y'Z⟩ :=
      exists_isPrime_filterMul_subset hZp haY_Z
    have hXY_Z : setMul (X' : Set L) (Y.1 : Set L) ⊆ (Z : Set L) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hX'Y'Z ⟨x, hx, y, hYY' hy, rfl⟩
    have haX'_mem : a ∈ (X' : Set L) := haX' (le_rfl : a ≤ a)
    exact Set.disjoint_left.mp hbZ
      (hY ⟨X', hX'p⟩ ⟨Z, hZp⟩ hXY_Z haX'_mem) (le_rfl : b ≤ b)

/-- Canonical embedding `CanonicalExt.embed L` preserves right residuals. -/
theorem embed_rdiv (a b : L) :
    CanonicalExt.embed L (ResiduatedLatticeOps.rdiv a b) =
      CanonicalExt.rdiv (CanonicalExt.embed L a) (CanonicalExt.embed L b) := by
  refine le_antisymm ?_ ?_
  · refine (IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp ?_
    rw [← embed_mul]
    exact OrderHomClass.mono (CanonicalExt.embed L)
      ((ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr le_rfl)
  · intro X hX
    change ResiduatedLatticeOps.rdiv a b ∈ X
    by_contra hnot
    let F : Order.PFilter L := filterMul X.1 (Order.PFilter.principal b)
    have haF : a ∉ F := by
      rintro ⟨x, hx, y, hy, hxya⟩
      have hby : b ≤ y := hy
      have hxba : x * b ≤ a := (ResiduatedLattice.mul_mono le_rfl hby).trans hxya
      exact hnot (X.1.mem_of_le ((ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp hxba) hx)
    have hdisj : Disjoint (F : Set L) ((Order.Ideal.principal a : Order.Ideal L) : Set L) := by
      rw [Set.disjoint_left]
      intro z hzF hza
      have hza' : z ≤ a := hza
      exact haF (F.mem_of_le hza' hzF)
    obtain ⟨Z, hZp, hFZ, haZ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have hXb_Z : setMul (X.1 : Set L)
        ((Order.PFilter.principal b : Order.PFilter L) : Set L) ⊆ (Z : Set L) :=
      ((filterMul_subset_pfilter_iff X.1 (Order.PFilter.principal b) Z).mpr hFZ)
    obtain ⟨X', Y', hX'p, hY'p, hXX', hbY', hX'Y'Z⟩ :=
      exists_isPrime_filterMul_subset hZp hXb_Z
    have hXY_Z : setMul (X.1 : Set L) (Y' : Set L) ⊆ (Z : Set L) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hX'Y'Z ⟨x, hXX' hx, y, hy, rfl⟩
    have hbY'_mem : b ∈ (Y' : Set L) := hbY' (le_rfl : b ≤ b)
    exact Set.disjoint_left.mp haZ
      (hX ⟨Y', hY'p⟩ ⟨Z, hZp⟩ hXY_Z hbY'_mem) (le_rfl : a ≤ a)

/-- Filter-element product formula (`Rogozin.tex:391`): for filter elements
$x, y \in \mathcal{F}(L^\sigma)$,
$x \cdot^\sigma y = \bigwedge \{ e(a \cdot b) \mid x \le e(a),\; y \le e(b) \}$. -/
theorem filter_mul_eq_sInf {x y : CanonicalExt L}
    (hx : x ∈ filterElements (CanonicalExt.embed L))
    (hy : y ∈ filterElements (CanonicalExt.embed L)) :
    x * y = sInf {w : CanonicalExt L | ∃ a b : L,
      x ≤ CanonicalExt.embed L a ∧ y ≤ CanonicalExt.embed L b ∧
        w = CanonicalExt.embed L (a * b)} := by
  obtain ⟨S, rfl⟩ := hx
  obtain ⟨T, rfl⟩ := hy
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨a, b, hxa, hyb, rfl⟩
    rw [embed_mul]
    exact IsPerfectDistribResiduatedLattice.mul_mono hxa hyb
  · intro Z hZ
    change ∀ w ∈ {w : CanonicalExt L | ∃ a b : L,
      sInf (CanonicalExt.embed L '' S) ≤ CanonicalExt.embed L a ∧
        sInf (CanonicalExt.embed L '' T) ≤ CanonicalExt.embed L b ∧
        w = CanonicalExt.embed L (a * b)}, Z ∈ w at hZ
    have htop_S : sInf (CanonicalExt.embed L '' S) ≤ CanonicalExt.embed L ⊤ :=
      map_top (CanonicalExt.embed L) ▸ le_top
    have htop_T : sInf (CanonicalExt.embed L '' T) ≤ CanonicalExt.embed L ⊤ :=
      map_top (CanonicalExt.embed L) ▸ le_top
    let FX : Order.PFilter L :=
      mkPFilter {a : L | sInf (CanonicalExt.embed L '' S) ≤ CanonicalExt.embed L a}
        ⟨⊤, htop_S⟩
        (by
          rintro a₁ ha₁ a₂ ha₂
          refine ⟨a₁ ⊓ a₂, ?_, inf_le_left, inf_le_right⟩
          change sInf (CanonicalExt.embed L '' S) ≤ CanonicalExt.embed L (a₁ ⊓ a₂)
          rw [map_inf]
          exact le_inf ha₁ ha₂)
        (by
          rintro a₁ a₂ hle ha₁
          exact ha₁.trans (OrderHomClass.mono (CanonicalExt.embed L) hle))
    let FY : Order.PFilter L :=
      mkPFilter {b : L | sInf (CanonicalExt.embed L '' T) ≤ CanonicalExt.embed L b}
        ⟨⊤, htop_T⟩
        (by
          rintro b₁ hb₁ b₂ hb₂
          refine ⟨b₁ ⊓ b₂, ?_, inf_le_left, inf_le_right⟩
          change sInf (CanonicalExt.embed L '' T) ≤ CanonicalExt.embed L (b₁ ⊓ b₂)
          rw [map_inf]
          exact le_inf hb₁ hb₂)
        (by
          rintro b₁ b₂ hle hb₁
          exact hb₁.trans (OrderHomClass.mono (CanonicalExt.embed L) hle))
    have hsub : setMul (FX : Set L) (FY : Set L) ⊆ (Z.1 : Set L) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hZ (CanonicalExt.embed L (a * b)) ⟨a, b, ha, hb, rfl⟩
    obtain ⟨X', Y', hX'p, hY'p, hFXX', hFYY', hX'Y'Z⟩ :=
      exists_isPrime_filterMul_subset Z.2 hsub
    refine ⟨⟨X', hX'p⟩, ?_, ⟨Y', hY'p⟩, ?_, hX'Y'Z⟩
    · intro U hUS
      obtain ⟨a, haS, rfl⟩ := hUS
      have haFX : a ∈ FX := by
        change sInf (CanonicalExt.embed L '' S) ≤ CanonicalExt.embed L a
        exact sInf_le ⟨a, haS, rfl⟩
      exact hFXX' haFX
    · intro V hVT
      obtain ⟨b, hbT, rfl⟩ := hVT
      have hbFY : b ∈ FY := by
        change sInf (CanonicalExt.embed L '' T) ≤ CanonicalExt.embed L b
        exact sInf_le ⟨b, hbT, rfl⟩
      exact hFYY' hbFY

/-- General product formula (`Rogozin.tex:396-397`):
$u \cdot^\sigma v = \bigvee \{ x \cdot^\sigma y \mid x, y \in \mathcal{F}(L^\sigma),\;
x \le u,\; y \le v \}$. -/
theorem mul_eq_sSup_filter (u v : CanonicalExt L) :
    u * v = sSup {w : CanonicalExt L | ∃ x y : CanonicalExt L,
      x ∈ filterElements (CanonicalExt.embed L) ∧ y ∈ filterElements (CanonicalExt.embed L) ∧
        x ≤ u ∧ y ≤ v ∧ w = x * y} := by
  let he := CanonicalExt.isCanonicalExtension (L := L)
  refine le_antisymm ?_ (sSup_le ?_)
  · conv_lhs => rw [he.supDense_filter.eq_sSup u, he.supDense_filter.eq_sSup v]
    rw [IsPerfectDistribResiduatedLattice.sSup_mul]
    refine sSup_le ?_
    rintro _ ⟨x, ⟨hx, hxu⟩, rfl⟩
    dsimp only
    rw [IsPerfectDistribResiduatedLattice.mul_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, ⟨hy, hyv⟩, rfl⟩
    exact le_sSup ⟨x, y, hx, hy, hxu, hyv, rfl⟩
  · rintro _ ⟨x, y, _, _, hxu, hyv, rfl⟩
    exact IsPerfectDistribResiduatedLattice.mul_mono hxu hyv

/-- General left residual formula (`Rogozin.tex:398`):
$u \setminus^\pi v = \bigwedge \{ x \setminus^\pi y \mid x \in \mathcal{F}(L^\sigma),\;
y \in \mathcal{I}(L^\sigma),\; x \le u,\; v \le y \}$. -/
theorem ldiv_eq_sInf_filter_ideal (u v : CanonicalExt L) :
    CanonicalExt.ldiv u v = sInf {w : CanonicalExt L | ∃ x y : CanonicalExt L,
      x ∈ filterElements (CanonicalExt.embed L) ∧ y ∈ idealElements (CanonicalExt.embed L) ∧
        x ≤ u ∧ v ≤ y ∧ w = CanonicalExt.ldiv x y} := by
  let he := CanonicalExt.isCanonicalExtension (L := L)
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, y, _, _, hxu, hvy, rfl⟩
    refine (IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp ?_
    exact (IsPerfectDistribResiduatedLattice.mul_mono hxu le_rfl).trans
      (((IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr le_rfl).trans hvy)
  · conv_rhs => rw [he.supDense_filter.eq_sSup u, he.infDense_ideal.eq_sInf v]
    change sInf _ ≤ IsPerfectDistribResiduatedLattice.ldiv _ _
    rw [IsPerfectDistribResiduatedLattice.sSup_ldiv]
    refine le_sInf ?_
    rintro _ ⟨x, ⟨hx, hxu⟩, rfl⟩
    dsimp only
    rw [IsPerfectDistribResiduatedLattice.sInf_ldiv]
    refine le_sInf ?_
    rintro _ ⟨y, ⟨hy, hvy⟩, rfl⟩
    exact sInf_le ⟨x, y, hx, hy, hxu, hvy, rfl⟩

/-- General right residual formula (`Rogozin.tex:398`):
$v /^\pi u = \bigwedge \{ y /^\pi x \mid x \in \mathcal{F}(L^\sigma),\;
y \in \mathcal{I}(L^\sigma),\; x \le u,\; v \le y \}$. -/
theorem rdiv_eq_sInf_ideal_filter (v u : CanonicalExt L) :
    CanonicalExt.rdiv v u = sInf {w : CanonicalExt L | ∃ x y : CanonicalExt L,
      x ∈ filterElements (CanonicalExt.embed L) ∧ y ∈ idealElements (CanonicalExt.embed L) ∧
        x ≤ u ∧ v ≤ y ∧ w = CanonicalExt.rdiv y x} := by
  let he := CanonicalExt.isCanonicalExtension (L := L)
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, y, _, _, hxu, hvy, rfl⟩
    refine (IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp ?_
    exact (IsPerfectDistribResiduatedLattice.mul_mono le_rfl hxu).trans
      (((IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr le_rfl).trans hvy)
  · conv_rhs => rw [he.supDense_filter.eq_sSup u, he.infDense_ideal.eq_sInf v]
    change sInf _ ≤ IsPerfectDistribResiduatedLattice.rdiv _ _
    rw [IsPerfectDistribResiduatedLattice.sSup_rdiv]
    refine le_sInf ?_
    rintro _ ⟨x, ⟨hx, hxu⟩, rfl⟩
    dsimp only
    rw [IsPerfectDistribResiduatedLattice.sInf_rdiv]
    refine le_sInf ?_
    rintro _ ⟨y, ⟨hy, hvy⟩, rfl⟩
    exact sInf_le ⟨x, y, hx, hy, hxu, hvy, rfl⟩

end Residuated

end CanonicalExt

/-! ### Complex Algebras $\mathcal{F}^+$, Dual Frames $\mathcal{R}_+$, and Discrete Duality -/

/-- Lattice $\mathrm{Up}(W, \le)$ of upward-closed subsets of a poset `W`, ordered by set
inclusion `A ≤ B ↔ (A : Set W) ⊆ (B : Set W)`. -/
structure ComplexUpSet (W : Type*) [PartialOrder W] where
  /-- Underlying set of worlds. -/
  carrier : Set W
  /-- Upward closure along the poset order. -/
  isUpperSet' : IsUpperSet carrier

namespace ComplexUpSet

section Lattice

variable {W : Type*} [PartialOrder W]

instance instSetLike : SetLike (ComplexUpSet W) W where
  coe A := A.carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

lemma isUpperSet (A : ComplexUpSet W) : IsUpperSet (A : Set W) := A.isUpperSet'

@[ext] theorem ext {A B : ComplexUpSet W} (h : ∀ w : W, w ∈ A ↔ w ∈ B) : A = B :=
  SetLike.ext h

instance instCompleteLattice : CompleteLattice (ComplexUpSet W) where
  le A B := (A : Set W) ⊆ (B : Set W)
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  sup A B := ⟨(A : Set W) ∪ (B : Set W), A.isUpperSet.union B.isUpperSet⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf A B := ⟨(A : Set W) ∩ (B : Set W), A.isUpperSet.inter B.isUpperSet⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sSup S := ⟨{w | ∃ A ∈ S, w ∈ A}, fun _ _ hle ⟨A, hAS, hwA⟩ ↦ ⟨A, hAS, A.isUpperSet hle hwA⟩⟩
  isLUB_sSup _ := ⟨fun A hA _ hw ↦ ⟨A, hA, hw⟩, fun _ h _ ⟨A, hAS, hwA⟩ ↦ h hAS hwA⟩
  sInf S := ⟨{w | ∀ A ∈ S, w ∈ A}, fun _ _ hle hw A hAS ↦ A.isUpperSet hle (hw A hAS)⟩
  isGLB_sInf _ := ⟨fun A hA _ hw ↦ hw A hA, fun _ h _ hw A hAS ↦ h hAS hw⟩
  top := ⟨Set.univ, isUpperSet_univ⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, isUpperSet_empty⟩
  bot_le _ _ := False.elim

@[simp] lemma mem_mk_iff {s : Set W} {hs : IsUpperSet s} {w : W} :
    w ∈ (⟨s, hs⟩ : ComplexUpSet W) ↔ w ∈ s := Iff.rfl

@[simp] lemma mem_sup_iff {A B : ComplexUpSet W} {w : W} : w ∈ A ⊔ B ↔ w ∈ A ∨ w ∈ B := Iff.rfl
@[simp] lemma mem_inf_iff {A B : ComplexUpSet W} {w : W} : w ∈ A ⊓ B ↔ w ∈ A ∧ w ∈ B := Iff.rfl
@[simp] lemma mem_sSup_iff {S : Set (ComplexUpSet W)} {w : W} :
    w ∈ sSup S ↔ ∃ A ∈ S, w ∈ A := Iff.rfl
@[simp] lemma mem_sInf_iff {S : Set (ComplexUpSet W)} {w : W} :
    w ∈ sInf S ↔ ∀ A ∈ S, w ∈ A := Iff.rfl

/-- Principal upward-closed set ${\uparrow}w = \{u \in W \mid w \le u\}$. -/
def principal (w : W) : ComplexUpSet W :=
  ⟨Set.Ici w, IsUpperSet.Ici w⟩

@[simp] lemma mem_principal_iff {w u : W} : u ∈ principal w ↔ w ≤ u := Iff.rfl

lemma principal_anti {w₁ w₂ : W} (h : w₁ ≤ w₂) : principal w₂ ≤ principal w₁ :=
  fun _ hu ↦ h.trans hu

lemma principal_le_iff {w : W} {A : ComplexUpSet W} : principal w ≤ A ↔ w ∈ A :=
  ⟨fun h ↦ h le_rfl, fun hw _ hwu ↦ A.isUpperSet hwu hw⟩

/-- Every `principal w` is completely join-prime in `ComplexUpSet W`. -/
theorem completeSupPrime_principal (w : W) : CompleteSupPrime (principal w) := by
  intro S hS
  have hw : w ∈ sSup S := hS (le_rfl : w ≤ w)
  obtain ⟨A, hAS, hwA⟩ := hw
  exact ⟨A, hAS, principal_le_iff.mpr hwA⟩

/-- Every `principal w` is completely join-irreducible in `ComplexUpSet W`. -/
theorem completeSupIrred_principal (w : W) : CompleteSupIrred (principal w) := by
  intro S hS
  obtain ⟨A, hAS, hPA⟩ := completeSupPrime_principal w S (hS ▸ le_rfl)
  exact le_antisymm hPA (hS ▸ le_sSup hAS) ▸ hAS

/-- Every completely join-irreducible element of `ComplexUpSet W` is of the form `principal w`. -/
theorem eq_principal_of_completeSupIrred {A : ComplexUpSet W} (hA : CompleteSupIrred A) :
    ∃ w : W, A = principal w := by
  have hsup : A = sSup ((fun w ↦ principal w) '' (A : Set W)) := by
    ext u
    simp only [mem_sSup_iff, Set.mem_image]
    refine ⟨fun hu ↦ ⟨principal u, ⟨u, hu, rfl⟩, (le_rfl : u ≤ u)⟩, ?_⟩
    rintro ⟨_, ⟨w, hwA, rfl⟩, hwu⟩
    exact A.isUpperSet hwu hwA
  obtain ⟨w, _, hAw⟩ := hA ((fun w ↦ principal w) '' (A : Set W)) hsup
  exact ⟨w, hAw.symm⟩

/-- Complement of principal downset $(\downarrow w)^c$, completely meet-irreducible in
`ComplexUpSet W`. -/
def complPrincipalLower (w : W) : ComplexUpSet W :=
  ⟨{u : W | ¬ u ≤ w}, fun _ _ hle hu hxw ↦ hu (hle.trans hxw)⟩

@[simp] lemma mem_complPrincipalLower_iff {w u : W} :
    u ∈ complPrincipalLower w ↔ ¬ u ≤ w := Iff.rfl

theorem completeInfIrred_complPrincipalLower (w : W) :
    CompleteInfIrred (complPrincipalLower w) := by
  intro S hS
  have hnot : w ∉ sInf S := by
    intro hw
    rw [← hS] at hw
    exact (mem_complPrincipalLower_iff.mp hw) le_rfl
  rw [mem_sInf_iff] at hnot
  push Not at hnot
  obtain ⟨A, hAS, hwA⟩ := hnot
  have hge : A ≤ complPrincipalLower w := fun u hu huw ↦ hwA (A.isUpperSet huw hu)
  have hle : complPrincipalLower w ≤ A := hS ▸ sInf_le hAS
  exact le_antisymm hle hge ▸ hAS

noncomputable instance instCompletelyDistribLattice :
    CompletelyDistribLattice (ComplexUpSet W) :=
  Order.completelyDistribLatticeOfIsSupDenseCompleteSupPrime fun A ↦ by
    refine ⟨principal '' (A : Set W), ?_, ?_⟩
    · rintro _ ⟨w, _, rfl⟩; exact completeSupPrime_principal w
    · ext u
      rw [mem_sSup_iff]
      refine ⟨fun huA ↦ ⟨principal u, ⟨u, (huA : u ∈ A), rfl⟩, (le_rfl : u ≤ u)⟩, ?_⟩
      rintro ⟨_, ⟨w, (hwA : w ∈ A), rfl⟩, hwu⟩
      exact A.isUpperSet hwu hwA

noncomputable instance instIsPerfectDistribLattice : IsPerfectDistribLattice (ComplexUpSet W) where
  supDense_completeSupIrred A := by
    refine ⟨principal '' (A : Set W), ?_, ?_⟩
    · rintro _ ⟨w, _, rfl⟩; exact completeSupIrred_principal w
    · ext u
      rw [mem_sSup_iff]
      refine ⟨fun huA ↦ ⟨principal u, ⟨u, (huA : u ∈ A), rfl⟩, (le_rfl : u ≤ u)⟩, ?_⟩
      rintro ⟨_, ⟨w, (hwA : w ∈ A), rfl⟩, hwu⟩
      exact A.isUpperSet hwu hwA
  infDense_completeInfIrred A := by
    refine ⟨complPrincipalLower '' (A : Set W)ᶜ, ?_, ?_⟩
    · rintro _ ⟨w, _, rfl⟩; exact completeInfIrred_complPrincipalLower w
    · ext u
      rw [mem_sInf_iff]
      refine ⟨?_, fun h ↦ Classical.not_not.mp fun huA ↦
        (mem_complPrincipalLower_iff.mp (h (complPrincipalLower u) ⟨u, huA, rfl⟩)) le_rfl⟩
      rintro huA _ ⟨w, hwA, rfl⟩ huw
      exact hwA (A.isUpperSet huw huA)

/-- Order isomorphism `W ≃o ({A : ComplexUpSet W // CompleteSupIrred A})ᵒᵈ` via `w ↦ toDual ↑w`. -/
noncomputable def worldOrderIso : W ≃o ({A : ComplexUpSet W // CompleteSupIrred A})ᵒᵈ where
  toFun w := toDual ⟨principal w, completeSupIrred_principal w⟩
  invFun J := Classical.choose (eq_principal_of_completeSupIrred (ofDual J).2)
  left_inv w := by
    have hspec : principal (Classical.choose
        (eq_principal_of_completeSupIrred (completeSupIrred_principal w))) = principal w :=
      (Classical.choose_spec (eq_principal_of_completeSupIrred (completeSupIrred_principal w))).symm
    have h1 : Classical.choose
        (eq_principal_of_completeSupIrred (completeSupIrred_principal w)) ≤ w :=
      (SetLike.ext_iff.mp hspec w).mpr (le_rfl : w ≤ w)
    have h2 : w ≤ Classical.choose
        (eq_principal_of_completeSupIrred (completeSupIrred_principal w)) :=
      (SetLike.ext_iff.mp hspec.symm _).mpr (le_rfl : _ ≤ _)
    exact le_antisymm h1 h2
  right_inv J := by
    apply toDual.injective
    ext x
    exact SetLike.ext_iff.mp
      (Classical.choose_spec (eq_principal_of_completeSupIrred (ofDual J).2)).symm x
  map_rel_iff' {w₁ w₂} := ⟨fun h ↦ h le_rfl, fun h _ hu ↦ h.trans hu⟩

@[simp] lemma worldOrderIso_apply (w : W) :
    worldOrderIso w = toDual ⟨principal w, completeSupIrred_principal w⟩ := rfl

end Lattice

section ResiduatedComplex

variable {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W)

/-- Complex multiplication $A \cdot B = \{ w \in W \mid \exists u \in A,\; \exists v \in B,\;
R\, u\, v\, w \}$ (`Rogozin.tex:413`). -/
def frameMul (A B : ComplexUpSet W) : ComplexUpSet W where
  carrier := {w : W | ∃ u ∈ A, ∃ v ∈ B, F.rel u v w}
  isUpperSet' := by
    rintro w w' hle ⟨u, hu, v, hv, hrel⟩
    exact ⟨u, hu, v, hv, F.rel_mono_right hrel hle⟩

/-- Complex left residual $A \setminus B = \{ w \in W \mid \forall u, v \in W,\;
R\, u\, w\, v \land u \in A \Rightarrow v \in B \}$ (`Rogozin.tex:411`). -/
def frameLdiv (A B : ComplexUpSet W) : ComplexUpSet W where
  carrier := {w : W | ∀ u v : W, F.rel u w v → u ∈ A → v ∈ B}
  isUpperSet' := by
    rintro w w' hle hw u v hrel hu
    exact hw u v (F.rel_anti_mid hrel hle) hu

/-- Complex right residual $B / A = \{ w \in W \mid \forall u, v \in W,\;
R\, w\, u\, v \land u \in A \Rightarrow v \in B \}$ (`Rogozin.tex:412`). -/
def frameRdiv (B A : ComplexUpSet W) : ComplexUpSet W where
  carrier := {w : W | ∀ u v : W, F.rel w u v → u ∈ A → v ∈ B}
  isUpperSet' := by
    rintro w w' hle hw u v hrel hu
    exact hw u v (F.rel_anti_left hrel hle) hu

/-- Complex algebra $\mathcal{F}^+$ of a ternary Kripke frame as a perfect distributive
residuated lattice (`Rogozin.tex:409-417`). -/
@[instance_reducible]
noncomputable def complexDRL : IsPerfectDistribResiduatedLattice (ComplexUpSet W) where
  mul := frameMul F
  one := ⟨F.unitSet, F.unitSet_upper⟩
  mul_assoc A B C := by
    ext w
    change (∃ x ∈ frameMul F A B, ∃ c ∈ C, F.rel x c w) ↔
      (∃ a ∈ A, ∃ y ∈ frameMul F B C, F.rel a y w)
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨a, ha, b, hb, habx⟩, c, hc, hxcw⟩
      obtain ⟨y, hbcy, hayw⟩ := (F.rel_assoc a b c w).mp ⟨x, habx, hxcw⟩
      exact ⟨a, ha, y, ⟨b, hb, c, hc, hbcy⟩, hayw⟩
    · rintro ⟨a, ha, y, ⟨b, hb, c, hc, hbcy⟩, hayw⟩
      obtain ⟨x, habx, hxcw⟩ := (F.rel_assoc a b c w).mpr ⟨y, hbcy, hayw⟩
      exact ⟨x, ⟨a, ha, b, hb, habx⟩, c, hc, hxcw⟩
  one_mul A := by
    ext w
    change (∃ o ∈ F.unitSet, ∃ a ∈ A, F.rel o a w) ↔ w ∈ A
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ho, a, ha, hrel⟩
      exact A.isUpperSet ((F.le_iff_exists_unit_rel_left a w).mpr ⟨o, ho, hrel⟩) ha
    · intro hw
      obtain ⟨o, ho, hrel⟩ := (F.le_iff_exists_unit_rel_left w w).mp le_rfl
      exact ⟨o, ho, w, hw, hrel⟩
  mul_one A := by
    ext w
    change (∃ a ∈ A, ∃ o ∈ F.unitSet, F.rel a o w) ↔ w ∈ A
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, o, ho, hrel⟩
      exact A.isUpperSet ((F.le_iff_exists_unit_rel_right a w).mpr ⟨o, ho, hrel⟩) ha
    · intro hw
      obtain ⟨o, ho, hrel⟩ := (F.le_iff_exists_unit_rel_right w w).mp le_rfl
      exact ⟨w, hw, o, ho, hrel⟩
  ldiv := frameLdiv F
  rdiv := frameRdiv F
  mul_le_iff_le_rdiv A B C := by
    refine ⟨fun h {a} ha b c hrel hb ↦ @h c ⟨a, ha, b, hb, hrel⟩, fun h ↦ ?_⟩
    rintro c ⟨a, ha, b, hb, hrel⟩
    exact @h a ha b c hrel hb
  mul_le_iff_le_ldiv A B C := by
    refine ⟨fun h {b} hb a c hrel ha ↦ @h c ⟨a, ha, b, hb, hrel⟩, fun h ↦ ?_⟩
    rintro c ⟨a, ha, b, hb, hrel⟩
    exact @h b hb a c hrel ha

end ResiduatedComplex

end ComplexUpSet

/-! ### Dual Frame $\mathcal{R}_+$ and Discrete Duality (`\label{restheorem}`) -/

section DualResiduatedFrame

variable (R : Type*) [IsPerfectDistribResiduatedLattice R]

/-- The dual ternary Kripke frame $\mathcal{R}_+$ (`Rogozin.tex:406-408`) on
$\langle J^\infty(\mathcal{R}), \le_\delta \rangle$ with $R_{\mathcal{R}_+}(u, v, w) \iff
w \le u \cdot v$ (i.e. $u \cdot v \le_\delta w$) and $\mathcal{O} = \{ o \in J^\infty(\mathcal{R})
\mid o \le 1 \}$. -/
def dualResiduatedFrame : TernaryKripkeFrame ({u : R // CompleteSupIrred u})ᵒᵈ where
  rel u v w := (ofDual w).1 ≤ (ofDual u).1 * (ofDual v).1
  boxRel _ _ := False
  diamondRel _ _ := False
  unitSet := {o : ({u : R // CompleteSupIrred u})ᵒᵈ | (ofDual o).1 ≤ 1}
  box_mul_comm _ h := False.elim h
  rel_assoc u w u' v' := by
    have hleft : (∃ x : ({u : R // CompleteSupIrred u})ᵒᵈ,
        (ofDual x).1 ≤ (ofDual u).1 * (ofDual w).1 ∧
        (ofDual v').1 ≤ (ofDual x).1 * (ofDual u').1) ↔
        (ofDual v').1 ≤ ((ofDual u).1 * (ofDual w).1) * (ofDual u').1 := by
      refine ⟨?_, fun hle ↦ ?_⟩
      · rintro ⟨x, hxw, hvx⟩
        exact hvx.trans (IsPerfectDistribResiduatedLattice.mul_mono hxw le_rfl)
      · rw [eq_sSup_completeSupIrred ((ofDual u).1 * (ofDual w).1),
          IsPerfectDistribResiduatedLattice.sSup_mul] at hle
        obtain ⟨_, ⟨x, ⟨hxirr, hxw⟩, rfl⟩, hvx⟩ :=
          (completeSupPrime_of_completeSupIrred (ofDual v').2) _ hle
        exact ⟨toDual ⟨x, hxirr⟩, hxw, hvx⟩
    have hright : (∃ y : ({u : R // CompleteSupIrred u})ᵒᵈ,
        (ofDual y).1 ≤ (ofDual w).1 * (ofDual u').1 ∧
        (ofDual v').1 ≤ (ofDual u).1 * (ofDual y).1) ↔
        (ofDual v').1 ≤ (ofDual u).1 * ((ofDual w).1 * (ofDual u').1) := by
      refine ⟨?_, fun hle ↦ ?_⟩
      · rintro ⟨y, hywu', hvy⟩
        exact hvy.trans (IsPerfectDistribResiduatedLattice.mul_mono le_rfl hywu')
      · rw [eq_sSup_completeSupIrred ((ofDual w).1 * (ofDual u').1),
          IsPerfectDistribResiduatedLattice.mul_sSup] at hle
        obtain ⟨_, ⟨y, ⟨hyirr, hywu'⟩, rfl⟩, hvy⟩ :=
          (completeSupPrime_of_completeSupIrred (ofDual v').2) _ hle
        exact ⟨toDual ⟨y, hyirr⟩, hywu', hvy⟩
    rw [hleft, hright, mul_assoc]
  rel_anti_left hrel hle := hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono hle le_rfl)
  rel_anti_mid hrel hle := hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono le_rfl hle)
  rel_mono_right {u v w w'} hrel hle := by
    have hle' : (ofDual w').1 ≤ (ofDual w).1 := hle
    exact hle'.trans hrel
  le_iff_exists_unit_rel_right v w := by
    change (ofDual w).1 ≤ (ofDual v).1 ↔
      ∃ o : ({u : R // CompleteSupIrred u})ᵒᵈ,
        (ofDual o).1 ≤ 1 ∧ (ofDual w).1 ≤ (ofDual v).1 * (ofDual o).1
    refine ⟨fun hwv ↦ ?_, ?_⟩
    · have hle : (ofDual w).1 ≤ (ofDual v).1 * 1 := by simpa using hwv
      rw [eq_sSup_completeSupIrred (1 : R),
        IsPerfectDistribResiduatedLattice.mul_sSup] at hle
      obtain ⟨_, ⟨o, ⟨hoirr, ho1⟩, rfl⟩, hwo⟩ :=
        (completeSupPrime_of_completeSupIrred (ofDual w).2) _ hle
      exact ⟨toDual ⟨o, hoirr⟩, ho1, hwo⟩
    · rintro ⟨o, ho1, hwo⟩
      have h := hwo.trans (IsPerfectDistribResiduatedLattice.mul_mono le_rfl ho1)
      simpa using h
  le_iff_exists_unit_rel_left v w := by
    change (ofDual w).1 ≤ (ofDual v).1 ↔
      ∃ o : ({u : R // CompleteSupIrred u})ᵒᵈ,
        (ofDual o).1 ≤ 1 ∧ (ofDual w).1 ≤ (ofDual o).1 * (ofDual v).1
    refine ⟨fun hwv ↦ ?_, ?_⟩
    · have hle : (ofDual w).1 ≤ 1 * (ofDual v).1 := by simpa using hwv
      rw [eq_sSup_completeSupIrred (1 : R),
        IsPerfectDistribResiduatedLattice.sSup_mul] at hle
      obtain ⟨_, ⟨o, ⟨hoirr, ho1⟩, rfl⟩, hwo⟩ :=
        (completeSupPrime_of_completeSupIrred (ofDual w).2) _ hle
      exact ⟨toDual ⟨o, hoirr⟩, ho1, hwo⟩
    · rintro ⟨o, ho1, hwo⟩
      have h := hwo.trans (IsPerfectDistribResiduatedLattice.mul_mono ho1 le_rfl)
      simpa using h
  unitSet_upper x y hle ho := by
    have hle' : (ofDual y).1 ≤ (ofDual x).1 := hle
    have ho' : (ofDual x).1 ≤ 1 := ho
    change (ofDual y).1 ≤ 1
    exact hle'.trans ho'
  boxRel_anti_left _ h := False.elim h
  boxRel_mono_right h _ := False.elim h
  diamondRel_mono_left _ h := False.elim h
  diamondRel_anti_right h _ := False.elim h

/-- Raney map $\eta : R \to \mathrm{Up}(J^\infty(R), \le_\delta)$ sending $a$ to
$\{ u \in J^\infty(R) \mid u \le a \}$. -/
def raneyUpSet (a : R) : ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ where
  carrier := {u : ({u : R // CompleteSupIrred u})ᵒᵈ | (ofDual u).1 ≤ a}
  isUpperSet' := fun x y hle hu ↦ by
    have hle' : (ofDual y).1 ≤ (ofDual x).1 := hle
    have hu' : (ofDual x).1 ≤ a := hu
    change (ofDual y).1 ≤ a
    exact hle'.trans hu'

@[simp] lemma mem_raneyUpSet_iff {a : R} {u : ({u : R // CompleteSupIrred u})ᵒᵈ} :
    u ∈ raneyUpSet R a ↔ (ofDual u).1 ≤ a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- **Theorem `\label{restheorem}` item 1** (`Rogozin.tex:424, 432-441`): any perfect
distributive residuated lattice $\mathcal{R}$ is isomorphic to $(\mathcal{R}_+)^+$ via the
Raney representation $\eta : \mathcal{R} \cong (\mathcal{R}_+)^+$. -/
noncomputable def perfectDRL_iso_complex_dual :
    let _ := IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice R
    let _ := ComplexUpSet.complexDRL (dualResiduatedFrame R)
    let _ := IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice
      (ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ)
    ResiduatedLatticeIso R (ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ) := by
  let _ : DistribResiduatedLattice R :=
    IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice R
  let _ : IsPerfectDistribResiduatedLattice
      (ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ) :=
    ComplexUpSet.complexDRL (dualResiduatedFrame R)
  let _ : DistribResiduatedLattice
      (ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ) :=
    IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice _
  let horder : R ≃o ComplexUpSet ({u : R // CompleteSupIrred u})ᵒᵈ :=
    { toFun := raneyUpSet R
      invFun := fun A ↦ sSup {u : R | ∃ hu : CompleteSupIrred u, toDual ⟨u, hu⟩ ∈ A}
      left_inv := fun a ↦ by
        symm
        convert eq_sSup_completeSupIrred a using 2
        ext u
        simp only [Set.mem_ofPred_eq, mem_raneyUpSet_iff, ofDual_toDual]
        exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, hle⟩⟩
      right_inv := fun A ↦ by
        ext w
        simp only [mem_raneyUpSet_iff]
        refine ⟨fun hle ↦ ?_, fun hwA ↦ ?_⟩
        · obtain ⟨u, ⟨hu, huA⟩, hwu⟩ :=
            (completeSupPrime_of_completeSupIrred (ofDual w).2) _ hle
          exact A.isUpperSet hwu huA
        · refine le_sSup ?_
          exact ⟨(ofDual w).2, by simpa using hwA⟩
      map_rel_iff' := fun {a b} ↦ by
        refine ⟨fun hsub ↦ ?_, fun hab u hu ↦ hu.trans hab⟩
        rw [eq_sSup_completeSupIrred a]
        refine sSup_le ?_
        rintro u ⟨hu, hua⟩
        exact @hsub (toDual ⟨u, hu⟩) hua }
  have hmul : ∀ a b : R, raneyUpSet R (a * b) = raneyUpSet R a * raneyUpSet R b := by
    intro a b
    ext z
    simp only [mem_raneyUpSet_iff]
    refine ⟨fun hzab ↦ ?_, ?_⟩
    · rw [eq_sSup_completeSupIrred a, IsPerfectDistribResiduatedLattice.sSup_mul] at hzab
      obtain ⟨_, ⟨x, ⟨hxirr, hxa⟩, rfl⟩, hzx⟩ :=
        (completeSupPrime_of_completeSupIrred (ofDual z).2) _ hzab
      rw [eq_sSup_completeSupIrred b] at hzx
      dsimp only at hzx
      rw [IsPerfectDistribResiduatedLattice.mul_sSup] at hzx
      obtain ⟨_, ⟨y, ⟨hyirr, hyb⟩, rfl⟩, hzxy⟩ :=
        (completeSupPrime_of_completeSupIrred (ofDual z).2) _ hzx
      dsimp only at hzxy
      exact ⟨toDual ⟨x, hxirr⟩, (mem_raneyUpSet_iff (R := R)).mpr hxa,
        toDual ⟨y, hyirr⟩, (mem_raneyUpSet_iff (R := R)).mpr hyb, hzxy⟩
    · rintro ⟨x, hxa, y, hyb, hzxy⟩
      dsimp only [dualResiduatedFrame] at hzxy
      exact hzxy.trans (IsPerfectDistribResiduatedLattice.mul_mono hxa hyb)
  exact
    { toFun := horder.toFun
      invFun := horder.invFun
      left_inv := horder.left_inv
      right_inv := horder.right_inv
      map_rel_iff' := horder.map_rel_iff'
      map_one' := rfl
      map_mul' := hmul
      map_ldiv' := fun a b ↦ by
        change horder (ResiduatedLatticeOps.ldiv a b) =
          ResiduatedLatticeOps.ldiv (horder a) (horder b)
        refine le_antisymm ?_ ?_
        · rw [← ResiduatedLattice.mul_le_iff_le_ldiv]
          change raneyUpSet R a * raneyUpSet R (ResiduatedLatticeOps.ldiv a b) ≤ raneyUpSet R b
          rw [← hmul]
          change horder (a * ResiduatedLatticeOps.ldiv a b) ≤ horder b
          rw [horder.map_rel_iff]
          exact (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr le_rfl
        · have hmul' : horder
              (a * horder.symm (ResiduatedLatticeOps.ldiv (horder a) (horder b))) ≤
                horder b := by
            change raneyUpSet R (a * horder.symm _) ≤ raneyUpSet R b
            rw [hmul]
            change horder a * horder (horder.symm _) ≤ horder b
            rw [horder.apply_symm_apply]
            exact (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr le_rfl
          have hle_symm :
              horder.symm (ResiduatedLatticeOps.ldiv (horder a) (horder b)) ≤
                ResiduatedLatticeOps.ldiv a b :=
            (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp (horder.map_rel_iff.mp hmul')
          simpa using horder.monotone hle_symm
      map_rdiv' := fun a b ↦ by
        change horder (ResiduatedLatticeOps.rdiv a b) =
          ResiduatedLatticeOps.rdiv (horder a) (horder b)
        refine le_antisymm ?_ ?_
        · rw [← ResiduatedLattice.mul_le_iff_le_rdiv]
          change raneyUpSet R (ResiduatedLatticeOps.rdiv a b) * raneyUpSet R b ≤ raneyUpSet R a
          rw [← hmul]
          change horder (ResiduatedLatticeOps.rdiv a b * b) ≤ horder a
          rw [horder.map_rel_iff]
          exact (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr le_rfl
        · have hmul' : horder
              (horder.symm (ResiduatedLatticeOps.rdiv (horder a) (horder b)) * b) ≤
                horder a := by
            change raneyUpSet R (horder.symm _ * b) ≤ raneyUpSet R a
            rw [hmul]
            change horder (horder.symm _) * horder b ≤ horder a
            rw [horder.apply_symm_apply]
            exact (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr le_rfl
          have hle_symm :
              horder.symm (ResiduatedLatticeOps.rdiv (horder a) (horder b)) ≤
                ResiduatedLatticeOps.rdiv a b :=
            (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp (horder.map_rel_iff.mp hmul')
          simpa using horder.monotone hle_symm }

end DualResiduatedFrame

/-- **Theorem `\label{restheorem}` item 2** (`Rogozin.tex:425, 442`): for any residuated
ternary Kripke frame $\mathcal{F}$ (with empty modal relations), the map $w \mapsto {\uparrow}w$
is an isomorphism $\mathcal{F} \cong (\mathcal{F}^+)_+$ of ternary Kripke frames. -/
noncomputable def residuatedFrame_iso_dual_complex {W : Type*} [PartialOrder W]
    (F : TernaryKripkeFrame W) (hnoBox : ∀ u v : W, ¬ F.boxRel u v)
    (hnoDia : ∀ u v : W, ¬ F.diamondRel u v) :
    let _ := ComplexUpSet.complexDRL F
    FrameIso F (dualResiduatedFrame (ComplexUpSet W)) := by
  let _ : IsPerfectDistribResiduatedLattice (ComplexUpSet W) := ComplexUpSet.complexDRL F
  let e := ComplexUpSet.worldOrderIso (W := W)
  exact
    { toEquiv := e.toEquiv
      map_rel_iff' := e.map_rel_iff'
      rel_iff := fun u v w ↦ by
        dsimp only [e, ComplexUpSet.worldOrderIso, dualResiduatedFrame, ofDual_toDual]
        refine ⟨fun hrel z hle ↦ ?_, fun hsub ↦ ?_⟩
        · exact ⟨u, le_rfl, v, le_rfl, F.rel_mono_right hrel hle⟩
        · obtain ⟨u', hu', v', hv', hrel'⟩ := @hsub w (le_rfl : w ≤ w)
          exact F.rel_anti_left (F.rel_anti_mid hrel' hv') hu'
      boxRel_iff := fun u v ↦ by
        dsimp only [dualResiduatedFrame]
        exact ⟨fun h ↦ False.elim (hnoBox u v h), fun h ↦ False.elim h⟩
      diamondRel_iff := fun u v ↦ by
        dsimp only [dualResiduatedFrame]
        exact ⟨fun h ↦ False.elim (hnoDia u v h), fun h ↦ False.elim h⟩
      unitSet_iff := fun u ↦ by
        dsimp only [e, ComplexUpSet.worldOrderIso, dualResiduatedFrame, Set.mem_ofPred_eq,
          ofDual_toDual]
        exact ⟨fun hu _ hle ↦ F.unitSet_upper hle hu, fun hsub ↦ @hsub u (le_rfl : u ≤ u)⟩ }

end Papers.arxiv_2003_09975
