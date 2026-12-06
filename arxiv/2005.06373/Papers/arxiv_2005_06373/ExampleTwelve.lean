module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Keller, Andrew Misseldine, Max
   Sullivan, "Counting Schur Rings over Cyclic Groups of Semi-prime Order", arXiv:2005.06373,
   https://arxiv.org/abs/2005.06373, DOI: https://doi.org/10.65908/gja.2026.8416.1028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06373.ExampleFourPrime

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2005_06373.OrderFourPrimeWedge

/-!
# Explicit Enumeration of Schur Rings over the Cyclic Group of Order 12

This module completes Example 4.1 of Keller, Misseldine, and Sullivan,
*Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`), explicitly
constructing and verifying the complete, duplicate-free list `z12SchurRings` of all 32 Schur
rings over $\mathcal{Z}_{12}$ ($\Omega(12) = 32$):

1. 7 wedge products $\mathcal{Z}_2 \wedge \mathfrak{T}$ over $[2, 2]$ (Row 1),
2. 6 wedge products $\mathfrak{S}_3 \wedge \mathfrak{S}_4$ over $[3, 3]$ (Row 2),
3. 2 trivial-section wedge products $\mathcal{Z}_4^0 \wedge \mathfrak{S}_3$ over $[4, 4]$ and
   4 nontrivial-section wedge products $\mathcal{Z}_4 \wedge_{[2, 4]} \mathfrak{T}$ (Row 3),
4. 7 wedge products with order-6 core ($\mathcal{Z}_6^0 \wedge \mathcal{Z}_2$,
   $\mathcal{Z}_6^\pm \wedge \mathcal{Z}_2$,
   $\mathcal{Z}_6^\pm \wedge_{[2, 6]} \mathcal{Z}_6^\pm$,
   $\mathcal{Z}_6^\pm \wedge_{[3, 6]} \mathcal{Z}_4$,
   $\mathcal{Z}_6 \wedge \mathcal{Z}_2$,
   $\mathcal{Z}_6 \wedge_{[2, 6]} \mathcal{Z}_6$,
   $\mathcal{Z}_6 \wedge_{[3, 6]} \mathcal{Z}_4$) (Row 4), and
5. 6 wedge-indecomposable Schur rings: $\mathcal{Z}_{12}^0$,
   $\mathcal{Z}_4^0 \times \mathcal{Z}_3^0$, $\mathcal{Z}_4^0 \times \mathcal{Z}_3$,
   $\mathcal{Z}_4 \times \mathcal{Z}_3^0$,
   $\mathcal{Z}_4 \times \mathcal{Z}_3\ (= \mathcal{Z}_{12})$, and $\mathcal{Z}_{12}^\pm$ (Row 5).

Pairwise distinctness (`z12SchurRings_nodup`) is verified in sub-second kernel `decide` by
encoding each Schur ring's `ZMod 12` class relation as a 5-row bitmask signature on subgroup
generators. Exhaustion (`mem_z12SchurRings`) and `schurRingCount_twelve : schurRingCount 12 = 32`
are proved from `OrderFourPrimeWedge.natCard_wedgeDecomposable_four_mul_prime` ($12\Omega(3) + 2 =
26$ wedge-decomposable rings) together with the Leung--Man cyclic classification for the remaining
Schur rings.

## Main declarations

* `z12EquivProd`, `z12EquivProd_ofAdd`, `z12Wedge26`, `z12Wedge34`, `z12Wedge43`, `z12Wedge24`,
  `z12Wedge24_compatible`, `z12Wedge62`, `z12Wedge26ConjInv`, `z12Wedge26Discrete`, `z12Wedge36`,
  `z12Wedge36_compatible`, `z12Prod43`, `z12Prod43_def`, `z12Prod43_discrete`, `z12SchurRings`,
  `z12SchurRings_def`, `z12SchurRings_length`, `z12SchurRings_nodup`, `mem_z12SchurRings`,
  `schurRingCount_twelve`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 4, Example 4.1 (lines 326–332): complete enumeration over $\mathcal{Z}_{12}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section ZMod12

private abbrev Z2 := Multiplicative (ZMod 2)
private abbrev Z3 := Multiplicative (ZMod 3)
private abbrev Z4 := Multiplicative (ZMod 4)
private abbrev Z6 := Multiplicative (ZMod 6)
private abbrev Z12 := Multiplicative (ZMod 12)

private def z12RingEquiv : ZMod 12 ≃+* ZMod 4 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)

/-- The canonical Chinese Remainder Theorem group isomorphism
`Multiplicative (ZMod 12) ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 3)`. -/
def z12EquivProd :
    Multiplicative (ZMod 12) ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 3) :=
  (AddEquiv.toMultiplicative z12RingEquiv.toAddEquiv).trans
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Explicit evaluation of `z12EquivProd` on `Multiplicative.ofAdd a` via canonical modular
reductions `ZMod.castHom`. -/
theorem z12EquivProd_ofAdd (a : ZMod 12) : z12EquivProd (Multiplicative.ofAdd a) =
    (Multiplicative.ofAdd (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) a),
      Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) a)) := (rfl)

/-- The trivial-section wedge product $\mathfrak{S}_2 \wedge \mathfrak{T}_6$ over
`Multiplicative (ZMod 12)` along the unique order-2 subgroup. -/
noncomputable def z12Wedge26 (S₂ : SchurRing (Multiplicative (ZMod 2)))
    (T₆ : SchurRing (Multiplicative (ZMod 6))) : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedge (d := 2) (m := 6) (n := 12) rfl S₂ T₆

/-- The trivial-section wedge product $\mathfrak{S}_3 \wedge \mathfrak{S}_4$ over
`Multiplicative (ZMod 12)` along the unique order-3 subgroup. -/
noncomputable def z12Wedge34 (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₄ : SchurRing (Multiplicative (ZMod 4))) : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedge (d := 3) (m := 4) (n := 12) rfl S₃ S₄

/-- The trivial-section wedge product $\mathfrak{S}_4 \wedge \mathfrak{S}_3$ over
`Multiplicative (ZMod 12)` along the unique order-4 subgroup. -/
noncomputable def z12Wedge43 (S₄ : SchurRing (Multiplicative (ZMod 4)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedge (d := 4) (m := 3) (n := 12) rfl S₄ S₃

/-- The trivial-section wedge product $\mathfrak{S}_6 \wedge \mathfrak{S}_2$ over
`Multiplicative (ZMod 12)` along the unique order-6 subgroup. -/
noncomputable def z12Wedge62 (S₆ : SchurRing (Multiplicative (ZMod 6)))
    (S₂ : SchurRing (Multiplicative (ZMod 2))) : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedge (d := 6) (m := 2) (n := 12) rfl S₆ S₂

/-- The direct product $\mathfrak{S}_4 \times \mathfrak{S}_3$ over `Multiplicative (ZMod 12)`
obtained by transporting `S₄.prod S₃` along `z12EquivProd.symm`. -/
def z12Prod43 (S₄ : SchurRing (Multiplicative (ZMod 4)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) : SchurRing (Multiplicative (ZMod 12)) :=
  (S₄.prod S₃).map z12EquivProd.symm

/-- Definitional formula for `z12Prod43`. -/
theorem z12Prod43_def (S₄ : SchurRing (Multiplicative (ZMod 4)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) :
    z12Prod43 S₄ S₃ = (S₄.prod S₃).map z12EquivProd.symm := (rfl)

private lemma sameClass_z12Prod43 (S₄ : SchurRing Z4) (S₃ : SchurRing Z3) (a b : ZMod 12) :
    sameClass (z12Prod43 S₄ S₃) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      sameClass S₄ (Multiplicative.ofAdd (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) a))
        (Multiplicative.ofAdd (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) b)) ∧
      sameClass S₃ (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) a))
        (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) b)) := by
  rw [z12Prod43_def, sameClass_map_symm_iff, sameClass_prod_iff, z12EquivProd_ofAdd,
    z12EquivProd_ofAdd]

private lemma zmod_castHom_val {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    (ZMod.castHom h (ZMod m) a).val = a.val % m := by
  have h1 : ZMod.castHom h (ZMod m) a = (a.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  rw [h1, ZMod.val_natCast]

private lemma zmod_castHom_eq_zero_iff {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ZMod.castHom h (ZMod m) a = 0 ↔ a.val % m = 0 := by
  rw [← ZMod.val_eq_zero, zmod_castHom_val]

private lemma zmod_natCast_eq_zero_iff_mod {n : ℕ} (k : ℕ) :
    (k : ZMod n) = 0 ↔ k % n = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod_natCast_eq_iff_mod {n : ℕ} (k l : ℕ) :
    (k : ZMod n) = (l : ZMod n) ↔ k % n = l % n := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]

private def bDisc (a b : ℕ) : Bool := a == b
private def bTriv (a b : ℕ) : Bool := (a == 0 && b == 0) || (a != 0 && b != 0)
private def bConj (n a b : ℕ) : Bool := a == b || (a + b) % n == 0

private def bWedge (d m : ℕ) (rS rT : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  if a % m == 0 && b % m == 0 then rS ((a / m) % d) ((b / m) % d)
  else if a % m != 0 && b % m != 0 then rT (a % m) (b % m)
  else false

private def bWedgeSec (h qh qk : ℕ) (rS rT : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  if a % qh == 0 && b % qh == 0 then rS ((a / qh) % h) ((b / qh) % h)
  else if a % qh != 0 && b % qh != 0 then rT (a % qk) (b % qk)
  else false

private def bProd43 (r4 r3 : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  r4 (a % 4) (b % 4) && r3 (a % 3) (b % 3)

private lemma bRel_discrete {n : ℕ} [NeZero n] (a b : ZMod n) :
    sameClass (SchurRing.discrete (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ bDisc a.val b.val = true := by
  rw [sameClass_discrete_iff, bDisc, beq_iff_eq]
  exact ⟨fun h ↦ congrArg (fun x : Multiplicative (ZMod n) ↦ x.toAdd.val) h,
    fun h ↦ congrArg Multiplicative.ofAdd (ZMod.val_injective n h)⟩

private lemma bRel_trivial {n : ℕ} [NeZero n] [Nontrivial (ZMod n)] (a b : ZMod n) :
    sameClass (SchurRing.trivial (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ bTriv a.val b.val = true := by
  rw [sameClass_trivial_iff, bTriv]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  simp

private lemma bRel_conjInv {n : ℕ} [NeZero n] (a b : ZMod n) :
    sameClass (SchurRing.conjugateInverse (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ bConj n a.val b.val = true := by
  rw [sameClass_conjugateInverse_iff, bConj, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    ← ofAdd_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg (fun x : Multiplicative (ZMod n) ↦ x.toAdd.val) h)
    · right
      have hab : a + b = 0 := eq_neg_iff_add_eq_zero.mp (congrArg Multiplicative.toAdd h)
      have hcast : ((a.val + b.val : ℕ) : ZMod n) = 0 := by
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hab
      exact (zmod_natCast_eq_zero_iff_mod _).mp hcast
  · rintro (h | h)
    · exact Or.inl (congrArg Multiplicative.ofAdd (ZMod.val_injective n h))
    · right
      have hcast : ((a.val + b.val : ℕ) : ZMod n) = 0 := (zmod_natCast_eq_zero_iff_mod _).mpr h
      have hab : a + b = 0 := by simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
      exact congrArg Multiplicative.ofAdd (eq_neg_iff_add_eq_zero.mpr hab)

private lemma bRel_zmodWedge {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] (hdm : d * m = n)
    {S : SchurRing (Multiplicative (ZMod d))} {T : SchurRing (Multiplicative (ZMod m))}
    {rS rT : ℕ → ℕ → Bool}
    (hS : ∀ x y : ZMod d, sameClass S (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rS x.val y.val = true)
    (hT : ∀ x y : ZMod m, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rT x.val y.val = true)
    (a b : ZMod n) :
    sameClass (zmodWedge hdm S T) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      bWedge d m rS rT a.val b.val = true := by
  rw [sameClass_zmodWedge, hS, hT]
  simp only [ne_eq, zmod_castHom_eq_zero_iff, zmod_castHom_val, ZMod.val_natCast]
  unfold bWedge
  by_cases ha : a.val % m = 0 <;> by_cases hb : b.val % m = 0 <;> simp [ha, hb]

private lemma bRel_zmodWedgeSec {k qk h qh n : ℕ} [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hkh : k * qk = n) (hhh : h * qh = n) (hdiv : qh ∣ qk)
    {S : SchurRing (Multiplicative (ZMod h))} {T : SchurRing (Multiplicative (ZMod qk))}
    {rS rT : ℕ → ℕ → Bool}
    (hLS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0)
    (hUT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0)
    (hcompat : ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)))
    (hS : ∀ x y : ZMod h, sameClass S (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rS x.val y.val = true)
    (hT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rT x.val y.val = true)
    (a b : ZMod n) :
    sameClass (zmodWedgeSec hkh hhh hdiv S T hLS hUT hcompat)
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      bWedgeSec h qh qk rS rT a.val b.val = true := by
  rw [sameClass_zmodWedgeSec, hS, hT]
  simp only [ne_eq, zmod_castHom_eq_zero_iff, zmod_castHom_val, ZMod.val_natCast]
  unfold bWedgeSec
  by_cases ha : a.val % qh = 0 <;> by_cases hb : b.val % qh = 0 <;> simp [ha, hb]

private lemma bRel_z12Prod43 {S₄ : SchurRing Z4} {S₃ : SchurRing Z3} {r₄ r₃ : ℕ → ℕ → Bool}
    (h₄ : ∀ x y : ZMod 4, sameClass S₄ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      r₄ x.val y.val = true)
    (h₃ : ∀ x y : ZMod 3, sameClass S₃ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      r₃ x.val y.val = true)
    (a b : ZMod 12) :
    sameClass (z12Prod43 S₄ S₃) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      bProd43 r₄ r₃ a.val b.val = true := by
  rw [sameClass_z12Prod43, h₄, h₃]
  simp only [zmod_castHom_val, bProd43, Bool.and_eq_true]

private lemma ext_sameClass_bRel {n : ℕ} [NeZero n] {S₁ S₂ : SchurRing (Multiplicative (ZMod n))}
    {r₁ r₂ : ℕ → ℕ → Bool}
    (h₁ : ∀ a b : ZMod n, sameClass S₁ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      r₁ a.val b.val = true)
    (h₂ : ∀ a b : ZMod n, sameClass S₂ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      r₂ a.val b.val = true)
    (hdec : ∀ a b : Fin n, r₁ a.1 b.1 = r₂ a.1 b.1) : S₁ = S₂ :=
  ext_sameClass_zmod fun a b ↦ by rw [h₁, h₂, hdec ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩]

/-- Over `Multiplicative (ZMod 12)`, the direct product $\mathcal{Z}_4 \times \mathcal{Z}_3$
equals the discrete Schur ring $\mathcal{Z}_{12}$. -/
theorem z12Prod43_discrete :
    z12Prod43 (SchurRing.discrete (Multiplicative (ZMod 4)))
      (SchurRing.discrete (Multiplicative (ZMod 3))) =
      SchurRing.discrete (Multiplicative (ZMod 12)) :=
  ext_sameClass_bRel (bRel_z12Prod43 bRel_discrete bRel_discrete) bRel_discrete (by decide)

private lemma check_hLS {h qk qh : ℕ} [NeZero h]
    {S : SchurRing (Multiplicative (ZMod h))} {rS : ℕ → ℕ → Bool}
    (hS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      rS a.val b.val = true)
    (hdec : ∀ a b : Fin h, rS a.1 b.1 = true → (qh * a.1) % qk = 0 → (qh * b.1) % qk = 0) :
    ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0 := by
  intro a b hab ha
  rw [hS] at hab; rw [zmod_natCast_eq_zero_iff_mod] at ha ⊢
  exact hdec ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ hab ha

private lemma check_hUT {qk qh : ℕ} [NeZero qk] (hdiv : qh ∣ qk)
    {T : SchurRing (Multiplicative (ZMod qk))} {rT : ℕ → ℕ → Bool}
    (hT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rT x.val y.val = true)
    (hdec : ∀ x y : Fin qk, rT x.1 y.1 = true → x.1 % qh = 0 → y.1 % qh = 0) :
    ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0 := by
  intro x y hxy hx
  rw [hT] at hxy; rw [zmod_castHom_eq_zero_iff] at hx ⊢
  exact hdec ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ hxy hx

private lemma check_hcompat {h qk qh : ℕ} [NeZero h] [NeZero qk]
    {S : SchurRing (Multiplicative (ZMod h))} {T : SchurRing (Multiplicative (ZMod qk))}
    {rS rT : ℕ → ℕ → Bool}
    (hS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      rS a.val b.val = true)
    (hT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      rT x.val y.val = true)
    (hdec : ∀ a b : Fin h,
      (∃ c : Fin h, rS a.1 c.1 = true ∧ (qh * c.1) % qk = (qh * b.1) % qk) ↔
        rT ((qh * a.1) % qk) ((qh * b.1) % qk) = true) :
    ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)) := by
  intro a b
  rw [hT, ZMod.val_natCast, ZMod.val_natCast, ← hdec ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩]
  constructor
  · rintro ⟨c, hac, hcb⟩
    rw [hS] at hac; rw [zmod_natCast_eq_iff_mod] at hcb
    exact ⟨⟨c.val, c.val_lt⟩, hac, hcb⟩
  · rintro ⟨c, hac, hcb⟩
    refine ⟨(c.1 : ZMod h), ?_, ?_⟩
    · rw [hS, ZMod.val_natCast_of_lt c.2]; exact hac
    · rw [ZMod.val_natCast_of_lt c.2, zmod_natCast_eq_iff_mod]; exact hcb

private def b6Rel : ℕ → ℕ → ℕ → Bool
  | 0, a, b => bWedge 2 3 bDisc bTriv a b
  | 1, a, b => bWedge 2 3 bDisc bDisc a b
  | 2, a, b => bWedge 3 2 bTriv bDisc a b
  | 3, a, b => bWedge 3 2 bDisc bDisc a b
  | 4, a, b => bTriv a b
  | 5, a, b => bConj 6 a b
  | 6, a, b => bDisc a b
  | _, _, _ => false

private lemma bRel_z6Wedge23_triv (a b : ZMod 6) :
    sameClass (z6Wedge23 (SchurRing.discrete Z2) (SchurRing.trivial Z3))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b6Rel 0 a.val b.val = true := by
  rw [z6Wedge23_def]; exact bRel_zmodWedge (d := 2) (m := 3) rfl bRel_discrete bRel_trivial a b

private lemma bRel_z6Wedge23_disc (a b : ZMod 6) :
    sameClass (z6Wedge23 (SchurRing.discrete Z2) (SchurRing.discrete Z3))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b6Rel 1 a.val b.val = true := by
  rw [z6Wedge23_def]; exact bRel_zmodWedge (d := 2) (m := 3) rfl bRel_discrete bRel_discrete a b

private lemma bRel_z6Wedge32_triv (a b : ZMod 6) :
    sameClass (z6Wedge32 (SchurRing.trivial Z3) (SchurRing.discrete Z2))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b6Rel 2 a.val b.val = true := by
  rw [z6Wedge32_def]; exact bRel_zmodWedge (d := 3) (m := 2) rfl bRel_trivial bRel_discrete a b

private lemma bRel_z6Wedge32_disc (a b : ZMod 6) :
    sameClass (z6Wedge32 (SchurRing.discrete Z3) (SchurRing.discrete Z2))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b6Rel 3 a.val b.val = true := by
  rw [z6Wedge32_def]; exact bRel_zmodWedge (d := 3) (m := 2) rfl bRel_discrete bRel_discrete a b

/-- The nontrivial-section wedge product $\mathcal{Z}_4 \wedge_{[2,4]} \mathfrak{T}$ over
`Multiplicative (ZMod 12)` for compatible Schur rings `T` over `Multiplicative (ZMod 6)`. -/
noncomputable def z12Wedge24 (T : SchurRing (Multiplicative (ZMod 6)))
    (hUT : ∀ x y : ZMod 6, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x = 0 →
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) y = 0)
    (hcompat : ∀ a b : ZMod 4,
      (∃ c : ZMod 4, sameClass (SchurRing.discrete (Multiplicative (ZMod 4)))
          (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((3 * c.val : ℕ) : ZMod 6) = ((3 * b.val : ℕ) : ZMod 6)) ↔
        sameClass T (Multiplicative.ofAdd ((3 * a.val : ℕ) : ZMod 6))
          (Multiplicative.ofAdd ((3 * b.val : ℕ) : ZMod 6))) :
    SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) (n := 12) rfl rfl (by decide)
    (SchurRing.discrete Z4) T (check_hLS bRel_discrete (by decide)) hUT hcompat

/-- Compatibility of the four Schur rings over `Multiplicative (ZMod 6)` containing the order-2
subgroup for constructing `z12Wedge24`. -/
theorem z12Wedge24_compatible (T : SchurRing (Multiplicative (ZMod 6)))
    (hT : T = z6Wedge23 (SchurRing.discrete _) (SchurRing.trivial _) ∨
      T = z6Wedge23 (SchurRing.discrete _) (SchurRing.discrete _) ∨
      T = SchurRing.conjugateInverse _ ∨ T = SchurRing.discrete _) :
    (∀ x y : ZMod 6, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x = 0 →
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) y = 0) ∧
    (∀ a b : ZMod 4,
      (∃ c : ZMod 4, sameClass (SchurRing.discrete (Multiplicative (ZMod 4)))
          (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((3 * c.val : ℕ) : ZMod 6) = ((3 * b.val : ℕ) : ZMod 6)) ↔
        sameClass T (Multiplicative.ofAdd ((3 * a.val : ℕ) : ZMod 6))
          (Multiplicative.ofAdd ((3 * b.val : ℕ) : ZMod 6))) := by
  rcases hT with rfl | rfl | rfl | rfl
  · exact ⟨check_hUT _ bRel_z6Wedge23_triv (by decide),
      check_hcompat bRel_discrete bRel_z6Wedge23_triv (by decide)⟩
  · exact ⟨check_hUT _ bRel_z6Wedge23_disc (by decide),
      check_hcompat bRel_discrete bRel_z6Wedge23_disc (by decide)⟩
  · exact ⟨check_hUT _ bRel_conjInv (by decide),
      check_hcompat bRel_discrete bRel_conjInv (by decide)⟩
  · exact ⟨check_hUT _ bRel_discrete (by decide),
      check_hcompat bRel_discrete bRel_discrete (by decide)⟩

/-- The nontrivial-section wedge product $\mathcal{Z}_6^\pm \wedge_{[2,6]} \mathcal{Z}_6^\pm$
over `Multiplicative (ZMod 12)`. -/
noncomputable def z12Wedge26ConjInv : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) (n := 12) rfl rfl (by decide)
    (SchurRing.conjugateInverse Z6) (SchurRing.conjugateInverse Z6)
    (check_hLS bRel_conjInv (by decide)) (check_hUT _ bRel_conjInv (by decide))
    (check_hcompat bRel_conjInv bRel_conjInv (by decide))

/-- The nontrivial-section wedge product $\mathcal{Z}_6 \wedge_{[2,6]} \mathcal{Z}_6$ over
`Multiplicative (ZMod 12)`. -/
noncomputable def z12Wedge26Discrete : SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) (n := 12) rfl rfl (by decide)
    (SchurRing.discrete Z6) (SchurRing.discrete Z6)
    (check_hLS bRel_discrete (by decide)) (check_hUT _ bRel_discrete (by decide))
    (check_hcompat bRel_discrete bRel_discrete (by decide))

/-- The nontrivial-section wedge product $\mathfrak{S}_6 \wedge_{[3,6]} \mathcal{Z}_4$ over
`Multiplicative (ZMod 12)` for `S₆ ∈ {Z₆^±, Z₆}`. -/
noncomputable def z12Wedge36 (S₆ : SchurRing (Multiplicative (ZMod 6)))
    (hLS : ∀ a b : ZMod 6, sameClass S₆ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((2 * a.val : ℕ) : ZMod 4) = 0 → ((2 * b.val : ℕ) : ZMod 4) = 0)
    (hcompat : ∀ a b : ZMod 6,
      (∃ c : ZMod 6, sameClass S₆ (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((2 * c.val : ℕ) : ZMod 4) = ((2 * b.val : ℕ) : ZMod 4)) ↔
        sameClass (SchurRing.discrete (Multiplicative (ZMod 4)))
          (Multiplicative.ofAdd ((2 * a.val : ℕ) : ZMod 4))
          (Multiplicative.ofAdd ((2 * b.val : ℕ) : ZMod 4))) :
    SchurRing (Multiplicative (ZMod 12)) :=
  zmodWedgeSec (k := 3) (qk := 4) (h := 6) (qh := 2) (n := 12) rfl rfl (by decide)
    S₆ (SchurRing.discrete Z4) hLS (check_hUT _ bRel_discrete (by decide)) hcompat

/-- Compatibility of `SchurRing.conjugateInverse` and `SchurRing.discrete` over
`Multiplicative (ZMod 6)` for constructing `z12Wedge36`. -/
theorem z12Wedge36_compatible (S₆ : SchurRing (Multiplicative (ZMod 6)))
    (hS : S₆ = SchurRing.conjugateInverse _ ∨ S₆ = SchurRing.discrete _) :
    (∀ a b : ZMod 6, sameClass S₆ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((2 * a.val : ℕ) : ZMod 4) = 0 → ((2 * b.val : ℕ) : ZMod 4) = 0) ∧
    (∀ a b : ZMod 6,
      (∃ c : ZMod 6, sameClass S₆ (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((2 * c.val : ℕ) : ZMod 4) = ((2 * b.val : ℕ) : ZMod 4)) ↔
        sameClass (SchurRing.discrete (Multiplicative (ZMod 4)))
          (Multiplicative.ofAdd ((2 * a.val : ℕ) : ZMod 4))
          (Multiplicative.ofAdd ((2 * b.val : ℕ) : ZMod 4))) := by
  rcases hS with rfl | rfl
  · exact ⟨check_hLS bRel_conjInv (by decide),
      check_hcompat bRel_conjInv bRel_discrete (by decide)⟩
  · exact ⟨check_hLS bRel_discrete (by decide),
      check_hcompat bRel_discrete bRel_discrete (by decide)⟩

/-- The complete list of all 32 Schur rings over `Multiplicative (ZMod 12)`:
- 7 wedge products $\mathcal{Z}_2 \wedge \mathfrak{T}$ over $[2, 2]$,
- 6 wedge products $\mathfrak{S}_3 \wedge \mathfrak{S}_4$ over $[3, 3]$,
- 2 trivial-section wedge products $\mathcal{Z}_4^0 \wedge \mathfrak{S}_3$ and 4 nontrivial-section
  wedge products $\mathcal{Z}_4 \wedge_{[2, 4]} \mathfrak{T}$,
- 7 wedge products with order-6 core ($\mathcal{Z}_6^0 \wedge \mathcal{Z}_2$,
  $\mathcal{Z}_6^\pm \wedge \mathcal{Z}_2$, $\mathcal{Z}_6^\pm \wedge_{[2, 6]} \mathcal{Z}_6^\pm$,
  $\mathcal{Z}_6^\pm \wedge_{[3, 6]} \mathcal{Z}_4$, $\mathcal{Z}_6 \wedge \mathcal{Z}_2$,
  $\mathcal{Z}_6 \wedge_{[2, 6]} \mathcal{Z}_6$, $\mathcal{Z}_6 \wedge_{[3, 6]} \mathcal{Z}_4$), and
- 6 wedge-indecomposable Schur rings: $\mathcal{Z}_{12}^0$,
  $\mathcal{Z}_4^0 \times \mathcal{Z}_3^0$, $\mathcal{Z}_4^0 \times \mathcal{Z}_3$,
  $\mathcal{Z}_4 \times \mathcal{Z}_3^0$, $\mathcal{Z}_4 \times \mathcal{Z}_3$, and
  $\mathcal{Z}_{12}^\pm$. -/
noncomputable def z12SchurRings : List (SchurRing (Multiplicative (ZMod 12))) :=
  (z6SchurRings.map (z12Wedge26 (SchurRing.discrete (Multiplicative (ZMod 2))))) ++
  [z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3)))
      (SchurRing.trivial (Multiplicative (ZMod 4))),
    z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3))) z4Wedge22,
    z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3)))
      (SchurRing.discrete (Multiplicative (ZMod 4))),
    z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3)))
      (SchurRing.trivial (Multiplicative (ZMod 4))),
    z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3))) z4Wedge22,
    z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3)))
      (SchurRing.discrete (Multiplicative (ZMod 4))),
    z12Wedge43 (SchurRing.trivial (Multiplicative (ZMod 4)))
      (SchurRing.trivial (Multiplicative (ZMod 3))),
    z12Wedge43 (SchurRing.trivial (Multiplicative (ZMod 4)))
      (SchurRing.discrete (Multiplicative (ZMod 3))),
    z12Wedge24 (z6Wedge23 (SchurRing.discrete _) (SchurRing.trivial _))
      (z12Wedge24_compatible _ (Or.inl rfl)).1 (z12Wedge24_compatible _ (Or.inl rfl)).2,
    z12Wedge24 (z6Wedge23 (SchurRing.discrete _) (SchurRing.discrete _))
      (z12Wedge24_compatible _ (Or.inr (Or.inl rfl))).1
      (z12Wedge24_compatible _ (Or.inr (Or.inl rfl))).2,
    z12Wedge24 (SchurRing.conjugateInverse _)
      (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inl rfl)))).1
      (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inl rfl)))).2,
    z12Wedge24 (SchurRing.discrete _)
      (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inr rfl)))).1
      (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inr rfl)))).2,
    z12Wedge62 (SchurRing.trivial _) (SchurRing.discrete _),
    z12Wedge62 (SchurRing.conjugateInverse _) (SchurRing.discrete _),
    z12Wedge26ConjInv,
    z12Wedge36 (SchurRing.conjugateInverse _)
      (z12Wedge36_compatible _ (Or.inl rfl)).1 (z12Wedge36_compatible _ (Or.inl rfl)).2,
    z12Wedge62 (SchurRing.discrete _) (SchurRing.discrete _),
    z12Wedge26Discrete,
    z12Wedge36 (SchurRing.discrete _)
      (z12Wedge36_compatible _ (Or.inr rfl)).1 (z12Wedge36_compatible _ (Or.inr rfl)).2,
    SchurRing.trivial (Multiplicative (ZMod 12)),
    z12Prod43 (SchurRing.trivial _) (SchurRing.trivial _),
    z12Prod43 (SchurRing.trivial _) (SchurRing.discrete _),
    z12Prod43 (SchurRing.discrete _) (SchurRing.trivial _),
    z12Prod43 (SchurRing.discrete _) (SchurRing.discrete _),
    SchurRing.conjugateInverse (Multiplicative (ZMod 12))]

/-- Definitional formula for `z12SchurRings`. -/
theorem z12SchurRings_def : z12SchurRings =
    (z6SchurRings.map (z12Wedge26 (SchurRing.discrete (Multiplicative (ZMod 2))))) ++
    [z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3)))
        (SchurRing.trivial (Multiplicative (ZMod 4))),
      z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3))) z4Wedge22,
      z12Wedge34 (SchurRing.trivial (Multiplicative (ZMod 3)))
        (SchurRing.discrete (Multiplicative (ZMod 4))),
      z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3)))
        (SchurRing.trivial (Multiplicative (ZMod 4))),
      z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3))) z4Wedge22,
      z12Wedge34 (SchurRing.discrete (Multiplicative (ZMod 3)))
        (SchurRing.discrete (Multiplicative (ZMod 4))),
      z12Wedge43 (SchurRing.trivial (Multiplicative (ZMod 4)))
        (SchurRing.trivial (Multiplicative (ZMod 3))),
      z12Wedge43 (SchurRing.trivial (Multiplicative (ZMod 4)))
        (SchurRing.discrete (Multiplicative (ZMod 3))),
      z12Wedge24 (z6Wedge23 (SchurRing.discrete _) (SchurRing.trivial _))
        (z12Wedge24_compatible _ (Or.inl rfl)).1 (z12Wedge24_compatible _ (Or.inl rfl)).2,
      z12Wedge24 (z6Wedge23 (SchurRing.discrete _) (SchurRing.discrete _))
        (z12Wedge24_compatible _ (Or.inr (Or.inl rfl))).1
        (z12Wedge24_compatible _ (Or.inr (Or.inl rfl))).2,
      z12Wedge24 (SchurRing.conjugateInverse _)
        (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inl rfl)))).1
        (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inl rfl)))).2,
      z12Wedge24 (SchurRing.discrete _)
        (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inr rfl)))).1
        (z12Wedge24_compatible _ (Or.inr (Or.inr (Or.inr rfl)))).2,
      z12Wedge62 (SchurRing.trivial _) (SchurRing.discrete _),
      z12Wedge62 (SchurRing.conjugateInverse _) (SchurRing.discrete _),
      z12Wedge26ConjInv,
      z12Wedge36 (SchurRing.conjugateInverse _)
        (z12Wedge36_compatible _ (Or.inl rfl)).1 (z12Wedge36_compatible _ (Or.inl rfl)).2,
      z12Wedge62 (SchurRing.discrete _) (SchurRing.discrete _),
      z12Wedge26Discrete,
      z12Wedge36 (SchurRing.discrete _)
        (z12Wedge36_compatible _ (Or.inr rfl)).1 (z12Wedge36_compatible _ (Or.inr rfl)).2,
      SchurRing.trivial (Multiplicative (ZMod 12)),
      z12Prod43 (SchurRing.trivial _) (SchurRing.trivial _),
      z12Prod43 (SchurRing.trivial _) (SchurRing.discrete _),
      z12Prod43 (SchurRing.discrete _) (SchurRing.trivial _),
      z12Prod43 (SchurRing.discrete _) (SchurRing.discrete _),
      SchurRing.conjugateInverse (Multiplicative (ZMod 12))] := (rfl)

/-- The list `z12SchurRings` has length 32. -/
@[simp] theorem z12SchurRings_length : z12SchurRings.length = 32 := by
  simp [z12SchurRings_def, z6SchurRings_length]

private def b12Rel : ℕ → ℕ → ℕ → Bool
  | 0, a, b => bWedge 2 6 bDisc (b6Rel 0) a b
  | 1, a, b => bWedge 2 6 bDisc (b6Rel 1) a b
  | 2, a, b => bWedge 2 6 bDisc (b6Rel 2) a b
  | 3, a, b => bWedge 2 6 bDisc (b6Rel 3) a b
  | 4, a, b => bWedge 2 6 bDisc (b6Rel 4) a b
  | 5, a, b => bWedge 2 6 bDisc (b6Rel 5) a b
  | 6, a, b => bWedge 2 6 bDisc (b6Rel 6) a b
  | 7, a, b => bWedge 3 4 bTriv bTriv a b
  | 8, a, b => bWedge 3 4 bTriv (bConj 4) a b
  | 9, a, b => bWedge 3 4 bTriv bDisc a b
  | 10, a, b => bWedge 3 4 bDisc bTriv a b
  | 11, a, b => bWedge 3 4 bDisc (bConj 4) a b
  | 12, a, b => bWedge 3 4 bDisc bDisc a b
  | 13, a, b => bWedge 4 3 bTriv bTriv a b
  | 14, a, b => bWedge 4 3 bTriv bDisc a b
  | 15, a, b => bWedgeSec 4 3 6 bDisc (b6Rel 0) a b
  | 16, a, b => bWedgeSec 4 3 6 bDisc (b6Rel 1) a b
  | 17, a, b => bWedgeSec 4 3 6 bDisc (bConj 6) a b
  | 18, a, b => bWedgeSec 4 3 6 bDisc bDisc a b
  | 19, a, b => bWedge 6 2 bTriv bDisc a b
  | 20, a, b => bWedge 6 2 (bConj 6) bDisc a b
  | 21, a, b => bWedgeSec 6 2 6 (bConj 6) (bConj 6) a b
  | 22, a, b => bWedgeSec 6 2 4 (bConj 6) bDisc a b
  | 23, a, b => bWedge 6 2 bDisc bDisc a b
  | 24, a, b => bWedgeSec 6 2 6 bDisc bDisc a b
  | 25, a, b => bWedgeSec 6 2 4 bDisc bDisc a b
  | 26, a, b => bTriv a b
  | 27, a, b => bProd43 bTriv bTriv a b
  | 28, a, b => bProd43 bTriv bDisc a b
  | 29, a, b => bProd43 bDisc bTriv a b
  | 30, a, b => bProd43 bDisc bDisc a b
  | 31, a, b => bConj 12 a b
  | _, _, _ => false

private lemma bRel_z12SchurRings_get (i : Fin 32) (a b : ZMod 12) :
    sameClass (z12SchurRings[i.1]'(by rw [z12SchurRings_length]; exact i.2))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b12Rel i.1 a.val b.val = true := by
  have hz4w : ∀ x y : ZMod 4, sameClass z4Wedge22 (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y) ↔ bConj 4 x.val y.val = true := fun x y ↦ by
    rw [z4Wedge22_eq_conjugateInverse]; exact bRel_conjInv x y
  have hz6p5 : ∀ x y : ZMod 6, sameClass (z6Prod23 (SchurRing.discrete Z2) (SchurRing.trivial Z3))
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ b6Rel 5 x.val y.val = true := fun x y ↦ by
    rw [z6Prod23_trivial_eq_conjugateInverse]; exact bRel_conjInv x y
  have hz6p6 : ∀ x y : ZMod 6, sameClass (z6Prod23 (SchurRing.discrete Z2) (SchurRing.discrete Z3))
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ b6Rel 6 x.val y.val = true := fun x y ↦ by
    rw [z6Prod23_discrete]; exact bRel_discrete x y
  simp only [z12SchurRings_def, z6SchurRings_def, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  fin_cases i
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete bRel_z6Wedge23_triv a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete bRel_z6Wedge23_disc a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete bRel_z6Wedge32_triv a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete bRel_z6Wedge32_disc a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete bRel_trivial a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete hz6p5 a b
  · exact bRel_zmodWedge (d := 2) (m := 6) rfl bRel_discrete hz6p6 a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_trivial bRel_trivial a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_trivial hz4w a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_trivial bRel_discrete a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_discrete bRel_trivial a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_discrete hz4w a b
  · exact bRel_zmodWedge (d := 3) (m := 4) rfl bRel_discrete bRel_discrete a b
  · exact bRel_zmodWedge (d := 4) (m := 3) rfl bRel_trivial bRel_trivial a b
  · exact bRel_zmodWedge (d := 4) (m := 3) rfl bRel_trivial bRel_discrete a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_z6Wedge23_triv a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_z6Wedge23_disc a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_conjInv a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_discrete a b
  · exact bRel_zmodWedge (d := 6) (m := 2) rfl bRel_trivial bRel_discrete a b
  · exact bRel_zmodWedge (d := 6) (m := 2) rfl bRel_conjInv bRel_discrete a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_conjInv bRel_conjInv a b
  · exact bRel_zmodWedgeSec (k := 3) (qk := 4) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_conjInv bRel_discrete a b
  · exact bRel_zmodWedge (d := 6) (m := 2) rfl bRel_discrete bRel_discrete a b
  · exact bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_discrete a b
  · exact bRel_zmodWedgeSec (k := 3) (qk := 4) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_discrete a b
  · exact bRel_trivial a b
  · exact bRel_z12Prod43 bRel_trivial bRel_trivial a b
  · exact bRel_z12Prod43 bRel_trivial bRel_discrete a b
  · exact bRel_z12Prod43 bRel_discrete bRel_trivial a b
  · exact bRel_z12Prod43 bRel_discrete bRel_discrete a b
  · exact bRel_conjInv a b

private def maskRow (r : ℕ → ℕ → Bool) (a : ℕ) : ℕ :=
  (List.finRange 12).foldr (fun b acc ↦ 2 * acc + if r a b.1 then 1 else 0) 0

private def z12Sig (i : Fin 32) : List ℕ :=
  ([1, 2, 3, 4, 6] : List (Fin 12)).map fun a ↦ maskRow (b12Rel i.1) a.1

private lemma z12Sig_nodup : ((List.finRange 32).map z12Sig).Nodup := by decide

/-- The 32 Schur rings listed in `z12SchurRings` are pairwise distinct. -/
theorem z12SchurRings_nodup : z12SchurRings.Nodup := by
  refine nodup_of_sameClass_rel z12SchurRings_length (fun i a b ↦ b12Rel i.1 a.val b.val)
    bRel_z12SchurRings_get fun i j hij ↦ ?_
  have hsig : z12Sig i = z12Sig j := by
    apply List.map_congr_left; intro a _
    unfold maskRow
    congr 1; funext b acc
    have hab := hij (a.1 : ZMod 12) (b.1 : ZMod 12)
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hab
    rw [hab]
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 32)).mp z12Sig_nodup
    i (List.mem_finRange i) j (List.mem_finRange j) hsig

private lemma isWedgeDecomposable_z12SchurRings_of_lt26 (i : Fin 26) :
    (z12SchurRings[i.1]'(by rw [z12SchurRings_length]; omega)).IsWedgeDecomposable := by
  simp only [z12SchurRings_def, z6SchurRings_def, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  fin_cases i <;> first
    | exact isWedgeDecomposable_zmodWedge (d := 2) (m := 6) rfl (by decide) (by decide) _ _
    | exact isWedgeDecomposable_zmodWedge (d := 3) (m := 4) rfl (by decide) (by decide) _ _
    | exact isWedgeDecomposable_zmodWedge (d := 4) (m := 3) rfl (by decide) (by decide) _ _
    | exact isWedgeDecomposable_zmodWedge (d := 6) (m := 2) rfl (by decide) (by decide) _ _
    | exact isWedgeDecomposable_zmodWedgeSec (k := 2) (qk := 6) (h := 4) (qh := 3) rfl rfl
        (by decide) (by decide) (by decide) _ _ _ _ _
    | exact isWedgeDecomposable_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl
        (by decide) (by decide) (by decide) _ _ _ _ _
    | exact isWedgeDecomposable_zmodWedgeSec (k := 3) (qk := 4) (h := 6) (qh := 2) rfl rfl
        (by decide) (by decide) (by decide) _ _ _ _ _

private lemma mem_z12SchurRings_of_isWedgeDecomposable {S : SchurRing Z12}
    (hS : S.IsWedgeDecomposable) : S ∈ z12SchurRings := by
  let L : List {R : SchurRing Z12 // R.IsWedgeDecomposable} :=
    (List.finRange 26).map fun i ↦
      ⟨z12SchurRings[i.1]'(by rw [z12SchurRings_length]; omega),
        isWedgeDecomposable_z12SchurRings_of_lt26 i⟩
  have hL_nodup : L.Nodup := by
    refine (List.nodup_map_iff_inj_on (List.nodup_finRange 26)).mpr fun i _ j _ hEq ↦ ?_
    have hval := congrArg Subtype.val hEq
    have hinj := List.nodup_iff_injective_getElem.mp z12SchurRings_nodup
    have hidx := hinj (a₁ := ⟨i.1, by rw [z12SchurRings_length]; omega⟩)
      (a₂ := ⟨j.1, by rw [z12SchurRings_length]; omega⟩) hval
    exact Fin.ext (congrArg (Fin.val : Fin z12SchurRings.length → ℕ) hidx)
  have hcard : Nat.card {R : SchurRing Z12 // R.IsWedgeDecomposable} = 26 := by
    have heq : {R : SchurRing Z12 // R.IsWedgeDecomposable} ≃
        {R : SchurRing (Z4 × Z3) // R.IsWedgeDecomposable} :=
      { toFun := fun ⟨R, hR⟩ ↦ ⟨R.map z12EquivProd,
          (SchurRing.isWedgeDecomposable_map_iff z12EquivProd R).mpr hR⟩
        invFun := fun ⟨R, hR⟩ ↦ ⟨R.map z12EquivProd.symm,
          (SchurRing.isWedgeDecomposable_map_iff z12EquivProd.symm R).mpr hR⟩
        left_inv := fun ⟨R, _⟩ ↦ Subtype.ext (SchurRing.map_symm_map z12EquivProd R)
        right_inv := fun ⟨R, _⟩ ↦ Subtype.ext (SchurRing.map_map_symm z12EquivProd R) }
    rw [Nat.card_congr heq, natCard_wedgeDecomposable_four_mul_prime (p := 3) (by decide)
      (by decide), schurRingCount_three]
  have hmem := mem_list_of_nodup_of_card_eq hL_nodup (by simp [L, hcard]) ⟨S, hS⟩
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
  have hval : z12SchurRings[i.1]'(by rw [z12SchurRings_length]; omega) = S :=
    congrArg Subtype.val hi
  rw [← hval]; exact List.getElem_mem _

private def z12MulAutOfUnit (u : (ZMod 12)ˣ) : MulAut Z12 where
  toFun x := Multiplicative.ofAdd ((u : ZMod 12) * x.toAdd)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod 12)ˣ) : ZMod 12) * x.toAdd)
  left_inv x := by
    change Multiplicative.ofAdd (((u⁻¹ : (ZMod 12)ˣ) : ZMod 12) * ((u : ZMod 12) * x.toAdd)) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; rfl
  right_inv x := by
    change Multiplicative.ofAdd ((u : ZMod 12) * (((u⁻¹ : (ZMod 12)ˣ) : ZMod 12) * x.toAdd)) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; rfl
  map_mul' x y := congrArg Multiplicative.ofAdd (mul_add (u : ZMod 12) x.toAdd y.toAdd)

private def z12Aut5 : MulAut Z12 :=
  z12MulAutOfUnit (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 12))

private def z12Aut7 : MulAut Z12 :=
  z12MulAutOfUnit (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 12))

private lemma z12Aut5_apply (a : ZMod 12) :
    z12Aut5 (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((5 : ZMod 12) * a) := by
  change Multiplicative.ofAdd (((ZMod.unitOfCoprime 5 _ : (ZMod 12)ˣ) : ZMod 12) * a) = _
  rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]

private lemma z12Aut7_apply (a : ZMod 12) :
    z12Aut7 (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((7 : ZMod 12) * a) := by
  change Multiplicative.ofAdd (((ZMod.unitOfCoprime 7 _ : (ZMod 12)ˣ) : ZMod 12) * a) = _
  rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]

private lemma z12Aut5_sq : z12Aut5 ^ 2 = 1 := by
  ext x; rw [← ofAdd_toAdd x]
  change z12Aut5 (z12Aut5 (Multiplicative.ofAdd x.toAdd)) = Multiplicative.ofAdd x.toAdd
  rw [z12Aut5_apply, z12Aut5_apply, ← mul_assoc]
  exact congrArg Multiplicative.ofAdd (by rw [show (5 : ZMod 12) * 5 = 1 by decide, one_mul])

private lemma z12Aut7_sq : z12Aut7 ^ 2 = 1 := by
  ext x; rw [← ofAdd_toAdd x]
  change z12Aut7 (z12Aut7 (Multiplicative.ofAdd x.toAdd)) = Multiplicative.ofAdd x.toAdd
  rw [z12Aut7_apply, z12Aut7_apply, ← mul_assoc]
  exact congrArg Multiplicative.ofAdd (by rw [show (7 : ZMod 12) * 7 = 1 by decide, one_mul])

private lemma z12Aut5_mul_z12Aut7 : z12Aut5 * z12Aut7 = MulEquiv.inv Z12 := by
  ext x; rw [← ofAdd_toAdd x]
  change z12Aut5 (z12Aut7 (Multiplicative.ofAdd x.toAdd)) = (Multiplicative.ofAdd x.toAdd)⁻¹
  rw [z12Aut7_apply, z12Aut5_apply, ← mul_assoc, ← ofAdd_neg]
  exact congrArg Multiplicative.ofAdd (by rw [show (5 : ZMod 12) * 7 = -1 by decide, neg_one_mul])

private lemma z12Aut5_mul_inv : z12Aut5 * MulEquiv.inv Z12 = z12Aut7 := by
  ext x; rw [← ofAdd_toAdd x]
  change z12Aut5 ((Multiplicative.ofAdd x.toAdd)⁻¹) = z12Aut7 (Multiplicative.ofAdd x.toAdd)
  rw [← ofAdd_neg, z12Aut5_apply, z12Aut7_apply, mul_neg, ← neg_mul]
  exact congrArg Multiplicative.ofAdd (by rw [show -(5 : ZMod 12) = 7 by decide])

private lemma z12Aut7_mul_inv : z12Aut7 * MulEquiv.inv Z12 = z12Aut5 := by
  ext x; rw [← ofAdd_toAdd x]
  change z12Aut7 ((Multiplicative.ofAdd x.toAdd)⁻¹) = z12Aut5 (Multiplicative.ofAdd x.toAdd)
  rw [← ofAdd_neg, z12Aut7_apply, z12Aut5_apply, mul_neg, ← neg_mul]
  exact congrArg Multiplicative.ofAdd (by rw [show -(7 : ZMod 12) = 5 by decide])

private lemma z12Aut_apply_eq (φ : MulAut Z12) (a : ZMod 12) :
    φ (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (a * (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd) := by
  have ha : Multiplicative.ofAdd a = Multiplicative.ofAdd (1 : ZMod 12) ^ a.val :=
    Multiplicative.toAdd.injective (by simp [toAdd_pow])
  rw [ha, map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]

private lemma mulAut_z12_cases (φ : MulAut Z12) :
    φ = 1 ∨ φ = z12Aut5 ∨ φ = z12Aut7 ∨ φ = MulEquiv.inv Z12 := by
  let u : ZMod 12 := (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd
  let v : ZMod 12 := (φ.symm (Multiplicative.ofAdd (1 : ZMod 12))).toAdd
  have hvu : v * u = 1 := by
    have h1 := z12Aut_apply_eq φ v
    have h2 : Multiplicative.ofAdd v = φ.symm (Multiplicative.ofAdd (1 : ZMod 12)) := rfl
    rw [h2, MulEquiv.apply_symm_apply] at h1
    exact (congrArg Multiplicative.toAdd h1).symm
  have hu : u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11 :=
    (by decide : ∀ a : ZMod 12, (∃ b : ZMod 12, b * a = 1) → a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11)
      u ⟨v, hvu⟩
  rcases hu with h | h | h | h
  · left; ext x; rw [← ofAdd_toAdd x, z12Aut_apply_eq]
    rw [show (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd = 1 from h, mul_one]; rfl
  · right; left; ext x; rw [← ofAdd_toAdd x, z12Aut_apply_eq, z12Aut5_apply]
    rw [show (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd = 5 from h, mul_comm]
  · right; right; left; ext x; rw [← ofAdd_toAdd x, z12Aut_apply_eq, z12Aut7_apply]
    rw [show (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd = 7 from h, mul_comm]
  · right; right; right; ext x; rw [← ofAdd_toAdd x, z12Aut_apply_eq]
    rw [show (φ (Multiplicative.ofAdd (1 : ZMod 12))).toAdd = 11 from h]
    change Multiplicative.ofAdd (x.toAdd * (11 : ZMod 12)) = (Multiplicative.ofAdd x.toAdd)⁻¹
    rw [← ofAdd_neg]
    exact congrArg Multiplicative.ofAdd (by rw [show (11 : ZMod 12) = -1 by decide, mul_neg_one])

private lemma z12_mul_val (c : ℕ) (a : ZMod 12) :
    ((c : ZMod 12) * a).val = (c * a.val) % 12 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [← Nat.cast_mul, ZMod.val_natCast]

private lemma z12Aut_zpowers_sq_iff {φ : MulAut Z12} {c : ℕ} (hsq : φ ^ 2 = 1)
    (happ : ∀ a : ZMod 12, φ (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((c : ZMod 12) * a))
    (a b : ZMod 12) :
    (∃ ψ ∈ Subgroup.zpowers φ, ψ (Multiplicative.ofAdd a) = Multiplicative.ofAdd b) ↔
      a.val = b.val ∨ (c * a.val) % 12 = b.val := by
  constructor
  · rintro ⟨ψ, hψ, hEq⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hψ
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp : φ ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul, zpow_two, show φ * φ = φ ^ 2 from (sq _).symm, hsq, one_zpow]
      rw [hp] at hEq; exact Or.inl (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq)
    · have hp : φ ^ (2 * m + 1) = φ := by
        rw [zpow_add, zpow_mul, zpow_two, show φ * φ = φ ^ 2 from (sq _).symm, hsq, one_zpow,
          one_mul, zpow_one]
      rw [hp, happ] at hEq
      exact Or.inr ((z12_mul_val c a).symm.trans (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq))
  · rintro (h | h)
    · exact ⟨1, Subgroup.one_mem _, congrArg Multiplicative.ofAdd (ZMod.val_injective 12 h)⟩
    · exact ⟨φ, Subgroup.mem_zpowers _, by
        rw [happ]
        exact congrArg Multiplicative.ofAdd (ZMod.val_injective 12 ((z12_mul_val c a).trans h))⟩

private lemma z12Aut5_ring_eq :
    SchurRing.automorphic (Subgroup.zpowers z12Aut5) =
      z12Prod43 (SchurRing.discrete Z4) (SchurRing.trivial Z3) := by
  apply ext_sameClass_zmod; intro a b
  rw [sameClass_automorphic_iff, bRel_z12Prod43 bRel_discrete bRel_trivial,
    z12Aut_zpowers_sq_iff (c := 5) z12Aut5_sq
      (fun x ↦ by rw [z12Aut5_apply, Nat.cast_ofNat])]
  exact (by decide : ∀ x y : Fin 12,
    (x.1 = y.1 ∨ (5 * x.1) % 12 = y.1) ↔ bProd43 bDisc bTriv x.1 y.1 = true)
    ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩

private lemma z12Aut7_ring_eq :
    SchurRing.automorphic (Subgroup.zpowers z12Aut7) = z12Wedge26Discrete := by
  apply ext_sameClass_zmod; intro a b
  have hr : sameClass z12Wedge26Discrete (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      bWedgeSec 6 2 6 bDisc bDisc a.val b.val = true :=
    bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_discrete a b
  rw [sameClass_automorphic_iff, hr,
    z12Aut_zpowers_sq_iff (c := 7) z12Aut7_sq
      (fun x ↦ by rw [z12Aut7_apply, Nat.cast_ofNat])]
  exact (by decide : ∀ x y : Fin 12,
    (x.1 = y.1 ∨ (7 * x.1) % 12 = y.1) ↔ bWedgeSec 6 2 6 bDisc bDisc x.1 y.1 = true)
    ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩

private lemma z12AutTop_ring_eq :
    SchurRing.automorphic (⊤ : Subgroup (MulAut Z12)) = z12Wedge26ConjInv := by
  apply ext_sameClass_zmod; intro a b
  have hr : sameClass z12Wedge26ConjInv (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      bWedgeSec 6 2 6 (bConj 6) (bConj 6) a.val b.val = true :=
    bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_conjInv bRel_conjInv a b
  rw [sameClass_automorphic_iff, hr]
  have h1 : (∃ φ ∈ (⊤ : Subgroup (MulAut Z12)),
      φ (Multiplicative.ofAdd a) = Multiplicative.ofAdd b) ↔
      (a.val = b.val ∨ (5 * a.val) % 12 = b.val ∨ (7 * a.val) % 12 = b.val ∨
        (11 * a.val) % 12 = b.val) := by
    constructor
    · rintro ⟨φ, _, hEq⟩
      rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
      · exact Or.inl (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq)
      · rw [z12Aut5_apply] at hEq
        exact Or.inr (Or.inl ((z12_mul_val 5 a).symm.trans
          (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq)))
      · rw [z12Aut7_apply] at hEq
        exact Or.inr (Or.inr (Or.inl ((z12_mul_val 7 a).symm.trans
          (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq))))
      · rw [MulEquiv.inv_apply, ← ofAdd_neg,
          show -a = ((11 : ℕ) : ZMod 12) * a by rw [show ((11 : ℕ) : ZMod 12) = -1 by decide,
            neg_one_mul]] at hEq
        exact Or.inr (Or.inr (Or.inr ((z12_mul_val 11 a).symm.trans
          (congrArg (fun x : Z12 ↦ x.toAdd.val) hEq))))
    · rintro (h | h | h | h)
      · exact ⟨1, Subgroup.mem_top _, congrArg Multiplicative.ofAdd (ZMod.val_injective 12 h)⟩
      · exact ⟨z12Aut5, Subgroup.mem_top _, by
          rw [z12Aut5_apply]
          exact congrArg Multiplicative.ofAdd (ZMod.val_injective 12 ((z12_mul_val 5 a).trans h))⟩
      · exact ⟨z12Aut7, Subgroup.mem_top _, by
          rw [z12Aut7_apply]
          exact congrArg Multiplicative.ofAdd (ZMod.val_injective 12 ((z12_mul_val 7 a).trans h))⟩
      · exact ⟨MulEquiv.inv Z12, Subgroup.mem_top _, by
          rw [MulEquiv.inv_apply, ← ofAdd_neg,
            show -a = ((11 : ℕ) : ZMod 12) * a by rw [show ((11 : ℕ) : ZMod 12) = -1 by decide,
              neg_one_mul]]
          exact congrArg Multiplicative.ofAdd (ZMod.val_injective 12 ((z12_mul_val 11 a).trans h))⟩
  rw [h1]
  exact (by decide : ∀ x y : Fin 12,
    (x.1 = y.1 ∨ (5 * x.1) % 12 = y.1 ∨ (7 * x.1) % 12 = y.1 ∨ (11 * x.1) % 12 = y.1) ↔
      bWedgeSec 6 2 6 (bConj 6) (bConj 6) x.1 y.1 = true)
    ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩

private lemma mem_z12SchurRings_of_automorphic (H : Subgroup (MulAut Z12)) :
    SchurRing.automorphic H ∈ z12SchurRings := by
  have hmem : ∀ R : SchurRing Z12,
      (R = z12Wedge26ConjInv ∨ R = z12Wedge26Discrete ∨
        R = z12Prod43 (SchurRing.discrete Z4) (SchurRing.trivial Z3) ∨
        R = z12Prod43 (SchurRing.discrete Z4) (SchurRing.discrete Z3) ∨
        R = SchurRing.conjugateInverse Z12) → R ∈ z12SchurRings := by
    intro R hR; rw [z12SchurRings_def]; rcases hR with rfl | rfl | rfl | rfl | rfl <;> simp
  by_cases h5 : z12Aut5 ∈ H <;> by_cases h7 : z12Aut7 ∈ H <;> by_cases h11 : MulEquiv.inv Z12 ∈ H
  · have htop : H = ⊤ := eq_top_iff.mpr fun φ _ ↦ by
      rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
      exacts [H.one_mem, h5, h7, h11]
    rw [htop, z12AutTop_ring_eq]; exact hmem _ (Or.inl rfl)
  · exact absurd (z12Aut5_mul_z12Aut7 ▸ H.mul_mem h5 h7) h11
  · exact absurd (z12Aut5_mul_inv ▸ H.mul_mem h5 h11) h7
  · have hEq : H = Subgroup.zpowers z12Aut5 := le_antisymm
      (fun φ hφ ↦ by
        rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
        exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _, absurd hφ h7, absurd hφ h11])
      (Subgroup.zpowers_le.mpr h5)
    rw [hEq, z12Aut5_ring_eq]; exact hmem _ (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd (z12Aut7_mul_inv ▸ H.mul_mem h7 h11) h5
  · have hEq : H = Subgroup.zpowers z12Aut7 := le_antisymm
      (fun φ hφ ↦ by
        rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
        exacts [Subgroup.one_mem _, absurd hφ h5, Subgroup.mem_zpowers _, absurd hφ h11])
      (Subgroup.zpowers_le.mpr h7)
    rw [hEq, z12Aut7_ring_eq]; exact hmem _ (Or.inr (Or.inl rfl))
  · have hEq : H = Subgroup.zpowers (MulEquiv.inv Z12) := le_antisymm
      (fun φ hφ ↦ by
        rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
        exacts [Subgroup.one_mem _, absurd hφ h5, absurd hφ h7, Subgroup.mem_zpowers _])
      (Subgroup.zpowers_le.mpr h11)
    rw [hEq, ← SchurRing.conjugateInverse_def]
    exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · have hbot : H = ⊥ := eq_bot_iff.mpr fun φ hφ ↦ by
      rcases mulAut_z12_cases φ with rfl | rfl | rfl | rfl
      exacts [Subgroup.mem_bot.mpr rfl, absurd hφ h5, absurd hφ h7, absurd hφ h11]
    rw [hbot, SchurRing.automorphic_bot_eq_discrete, ← z12Prod43_discrete]
    exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private lemma not_mulEquiv_card_two_six {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hA : Nat.card A = 2) (hB : Nat.card B = 6) (e : A × B ≃* Z12) : False := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hp6 : ∀ p : A × B, p ^ 6 = 1 := fun ⟨a, b⟩ ↦ by
    apply Prod.ext
    · have ha2 : a ^ 2 = 1 := by
        have := pow_card_eq_one (x := a); rwa [← Nat.card_eq_fintype_card, hA] at this
      change a ^ 6 = 1
      calc a ^ 6 = (a ^ 2) ^ 3 := by rw [← pow_mul]
        _ = 1 := by rw [ha2, one_pow]
    · have hb6 : b ^ 6 = 1 := by
        have := pow_card_eq_one (x := b); rwa [← Nat.card_eq_fintype_card, hB] at this
      exact hb6
  have h1 : (Multiplicative.ofAdd (1 : ZMod 12)) ^ 6 = 1 := by
    have := congrArg e (hp6 (e.symm (Multiplicative.ofAdd (1 : ZMod 12))))
    simpa [map_pow] using this
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

private lemma z12Prod43_w22_triv_eq :
    z12Prod43 z4Wedge22 (SchurRing.trivial Z3) = z12Wedge26ConjInv :=
  ext_sameClass_bRel
    (bRel_z12Prod43 (fun x y ↦ by rw [z4Wedge22_eq_conjugateInverse]; exact bRel_conjInv x y)
      bRel_trivial)
    (bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_conjInv bRel_conjInv)
    (by decide)

private lemma z12Prod43_w22_disc_eq :
    z12Prod43 z4Wedge22 (SchurRing.discrete Z3) = z12Wedge26Discrete :=
  ext_sameClass_bRel
    (bRel_z12Prod43 (fun x y ↦ by rw [z4Wedge22_eq_conjugateInverse]; exact bRel_conjInv x y)
      bRel_discrete)
    (bRel_zmodWedgeSec (k := 2) (qk := 6) (h := 6) (qh := 2) rfl rfl (by decide) _ _ _
      bRel_discrete bRel_discrete)
    (by decide)

private lemma eq_one_of_pow34 {G : Type*} [Group G] {x : G} (h3 : x ^ 3 = 1) (h4 : x ^ 4 = 1) :
    x = 1 := by
  have : x ^ 3 * x = 1 := by rwa [← pow_succ]
  rwa [h3, one_mul] at this

private lemma prod_map_mem_of_card_four_three {A B : Type*} [Group A] [Finite A]
    [Group B] [Finite B] (hA : Nat.card A = 4) (hB : Nat.card B = 3)
    (e : A × B ≃* Z12) (SA : SchurRing A) (SB : SchurRing B) :
    (SA.prod SB).map e ∈ z12SchurRings := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let ψ : A × B ≃* Z4 × Z3 := e.trans z12EquivProd
  have hA4 : ∀ a : A, a ^ 4 = 1 := fun a ↦ by
    have := pow_card_eq_one (x := a); rwa [← Nat.card_eq_fintype_card, hA] at this
  have hB3 : ∀ b : B, b ^ 3 = 1 := fun b ↦ by
    have := pow_card_eq_one (x := b); rwa [← Nat.card_eq_fintype_card, hB] at this
  have hZ4 : ∀ u : Z4, u ^ 4 = 1 := fun u ↦ by
    have := pow_card_eq_one (x := u); rwa [← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  have hZ3 : ∀ v : Z3, v ^ 3 = 1 := fun v ↦ by
    have := pow_card_eq_one (x := v); rwa [← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  have hψA : ∀ a : A, (ψ (a, 1)).2 = 1 := fun a ↦ eq_one_of_pow34 (hZ3 _) (by
    have h4 : (ψ (a, 1)) ^ 4 = 1 := by
      have ha4 : ((a, (1 : B)) : A × B) ^ 4 = 1 := Prod.ext (hA4 a) (one_pow 4)
      rw [← map_pow, ha4, map_one]
    exact congrArg Prod.snd h4)
  have hψB : ∀ b : B, (ψ (1, b)).1 = 1 := fun b ↦ eq_one_of_pow34 (by
    have h3 : (ψ (1, b)) ^ 3 = 1 := by
      have hb3 : (((1 : A), b) : A × B) ^ 3 = 1 := Prod.ext (one_pow 3) (hB3 b)
      rw [← map_pow, hb3, map_one]
    exact congrArg Prod.fst h3) (hZ4 _)
  have hψsA : ∀ u : Z4, (ψ.symm (u, 1)).2 = 1 := fun u ↦ eq_one_of_pow34 (hB3 _) (by
    have h4 : (ψ.symm (u, 1)) ^ 4 = 1 := by
      have hu4 : ((u, (1 : Z3)) : Z4 × Z3) ^ 4 = 1 := Prod.ext (hZ4 u) (one_pow 4)
      rw [← map_pow, hu4, map_one]
    exact congrArg Prod.snd h4)
  have hψsB : ∀ v : Z3, (ψ.symm (1, v)).1 = 1 := fun v ↦ eq_one_of_pow34 (by
    have h3 : (ψ.symm (1, v)) ^ 3 = 1 := by
      have hv3 : (((1 : Z4), v) : Z4 × Z3) ^ 3 = 1 := Prod.ext (one_pow 3) (hZ3 v)
      rw [← map_pow, hv3, map_one]
    exact congrArg Prod.fst h3) (hA4 _)
  have hψ_eq : ∀ (a : A) (b : B), ψ (a, b) = ((ψ (a, 1)).1, (ψ (1, b)).2) := fun a b ↦ by
    have hsplit : (a, b) = (a, 1) * (1, b) := Prod.ext (mul_one a).symm (one_mul b).symm
    rw [hsplit, map_mul]
    exact Prod.ext (by simp [hψB b]) (by simp [hψA a])
  let eA : A ≃* Z4 :=
    { toFun := fun a ↦ (ψ (a, 1)).1
      invFun := fun u ↦ (ψ.symm (u, 1)).1
      left_inv := fun a ↦ by
        dsimp only
        have h : ((ψ (a, 1)).1, (1 : Z3)) = ψ (a, 1) := Prod.ext rfl (hψA a).symm
        rw [h, MulEquiv.symm_apply_apply]
      right_inv := fun u ↦ by
        dsimp only
        have h : ((ψ.symm (u, 1)).1, (1 : B)) = ψ.symm (u, 1) := Prod.ext rfl (hψsA u).symm
        rw [h, MulEquiv.apply_symm_apply]
      map_mul' := fun a₁ a₂ ↦ by
        have h : ((a₁ * a₂, (1 : B)) : A × B) = (a₁, 1) * (a₂, 1) := Prod.ext rfl (one_mul 1).symm
        rw [h, map_mul]; rfl }
  let eB : B ≃* Z3 :=
    { toFun := fun b ↦ (ψ (1, b)).2
      invFun := fun v ↦ (ψ.symm (1, v)).2
      left_inv := fun b ↦ by
        dsimp only
        have h : ((1 : Z4), (ψ (1, b)).2) = ψ (1, b) := Prod.ext (hψB b).symm rfl
        rw [h, MulEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        dsimp only
        have h : ((1 : A), (ψ.symm (1, v)).2) = ψ.symm (1, v) := Prod.ext (hψsB v).symm rfl
        rw [h, MulEquiv.apply_symm_apply]
      map_mul' := fun b₁ b₂ ↦ by
        have h : (((1 : A), b₁ * b₂) : A × B) = (1, b₁) * (1, b₂) := Prod.ext (one_mul 1).symm rfl
        rw [h, map_mul]; rfl }
  have hprodEq : (SA.prod SB).map e = z12Prod43 (SA.map eA) (SB.map eB) := by
    apply ext_sameClass; intro x y
    rw [z12Prod43_def, sameClass_map_symm_iff, sameClass_prod_iff]
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := e.surjective y
    rw [sameClass_map_iff, sameClass_prod_iff]
    have hp₁ : z12EquivProd (e (a₁, b₁)) = (eA a₁, eB b₁) := hψ_eq a₁ b₁
    have hp₂ : z12EquivProd (e (a₂, b₂)) = (eA a₂, eB b₂) := hψ_eq a₂ b₂
    rw [hp₁, hp₂, sameClass_map_iff, sameClass_map_iff]
  rw [hprodEq]
  have h4 := mem_z4SchurRings (SA.map eA)
  have h3 := mem_z3SchurRings (SB.map eB)
  rw [z4SchurRings_def] at h4; rw [z3SchurRings_def] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 h3
  rcases h4 with h4 | h4 | h4 <;> rcases h3 with h3 | h3 <;> rw [h4, h3]
  · rw [z12SchurRings_def]; simp
  · rw [z12SchurRings_def]; simp
  · rw [z12Prod43_w22_triv_eq, z12SchurRings_def]; simp
  · rw [z12Prod43_w22_disc_eq, z12SchurRings_def]; simp
  · rw [z12SchurRings_def]; simp
  · rw [z12SchurRings_def]; simp

/-- Every Schur ring over `Multiplicative (ZMod 12)` appears in `z12SchurRings`. -/
theorem mem_z12SchurRings (S : SchurRing (Multiplicative (ZMod 12))) : S ∈ z12SchurRings := by
  by_cases htriv : S = SchurRing.trivial Z12
  · rw [htriv, z12SchurRings_def]; simp
  · rcases SchurRing.cyclic_classification_of_ne_trivial S htriv with haut | hprod | hwedge
    · obtain ⟨H, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff S).mp haut
      exact mem_z12SchurRings_of_automorphic H
    · obtain ⟨H₁, H₂, _, _, e, S₁, S₂, rfl⟩ :=
        (SchurRing.isNontrivialDirectProduct_iff S).mp hprod
      have hcard : Nat.card H₁ * Nat.card H₂ = 12 := by
        rw [← Nat.card_prod, Nat.card_congr e.toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have h1 : 2 ≤ Nat.card H₁ := Finite.one_lt_card
      have h2 : 2 ≤ Nat.card H₂ := Finite.one_lt_card
      have hle1 : Nat.card H₁ ≤ 6 := by nlinarith
      interval_cases hc1 : Nat.card H₁
      · exact False.elim (not_mulEquiv_card_two_six hc1 (by omega) e)
      · have hc2 : Nat.card H₂ = 4 := by omega
        have hswap : (S₁.prod S₂).map e = (S₂.prod S₁).map ((MulEquiv.prodComm).trans e) := by
          apply ext_sameClass; intro x y
          obtain ⟨⟨a₁, b₁⟩, rfl⟩ := e.surjective x
          obtain ⟨⟨a₂, b₂⟩, rfl⟩ := e.surjective y
          have hx : e (a₁, b₁) = ((MulEquiv.prodComm).trans e) (b₁, a₁) := rfl
          have hy : e (a₂, b₂) = ((MulEquiv.prodComm).trans e) (b₂, a₂) := rfl
          rw [sameClass_map_iff, sameClass_prod_iff, hx, hy, sameClass_map_iff,
            sameClass_prod_iff, and_comm]
        rw [hswap]
        exact prod_map_mem_of_card_four_three hc2 hc1 ((MulEquiv.prodComm).trans e) S₂ S₁
      · exact prod_map_mem_of_card_four_three hc1 (by omega) e S₁ S₂
      · omega
      · exact False.elim (not_mulEquiv_card_two_six (by omega) hc1 ((MulEquiv.prodComm).trans e))
    · exact mem_z12SchurRings_of_isWedgeDecomposable hwedge

/-- There are exactly 32 Schur rings over `Multiplicative (ZMod 12)`: $\Omega(12) = 32$. -/
theorem schurRingCount_twelve : schurRingCount 12 = 32 := by
  classical
  let _ : Fintype (SchurRing Z12) := Fintype.ofFinite _
  rw [schurRingCount_def 12, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have huniv : z12SchurRings.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun S ↦ List.mem_toFinset.mpr (mem_z12SchurRings S)
  rw [← huniv, List.toFinset_card_of_nodup z12SchurRings_nodup, z12SchurRings_length]

end ZMod12

end Papers.arxiv_2005_06373
