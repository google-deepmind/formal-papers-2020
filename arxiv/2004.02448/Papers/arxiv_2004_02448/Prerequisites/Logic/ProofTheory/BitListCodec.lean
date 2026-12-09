module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "A limitation on the KPT
   interpolation", arXiv:2004.02448, https://arxiv.org/abs/2004.02448, DOI:
   https://doi.org/10.23638/lmcs-16(3:9)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Binary Natural Number and Self-Delimiting Bit-List Codecs in Polynomial Time

Canonical LSB-first binary natural number encoding (`Computability.natToBitsLSB`,
`Computability.bitsToNat`, `Computability.bitsLt`), self-delimiting two-bit escaped list framing
(`Computability.encodeBoolList`, `Computability.encodeBoolListList`, `Computability.segCount`,
`Computability.segGet`, `Computability.decodeBoolListList`), and polynomial-time equality
(`Computability.listBeq`), together with `ComputableInPolyTime` realizations over `Turing.FinTM2`.

## Main declarations

- **Binary natural number codec (`Computability`)**: `natToBitsLSB`, `bitsToNat`,
  `bitsToNat_natToBitsLSB`, `natToBitsLSB_bitsToNat_of_canonical`, `bitsLt`, `bitsLt_eq_decide`,
  `computableInPolyTime_natToBitsLSB_unary`, `computableInPolyTime_bitsLt`.
- **Self-delimiting list codec (`Computability`)**: `encodeBoolList`, `encodeBoolListList`,
  `segCount`, `segGet`, `decodeBoolListList`, `decodeBoolListList_encodeBoolListList`,
  `encodeBoolListList_injective`, `encodeBoolList_injective`, `computableInPolyTime_segCount`,
  `computableInPolyTime_segGet`, `computableInPolyTime_encodeBoolList`,
  `computableInPolyTime_encodeBoolListList`, `computableInPolyTime_encodeBoolList_cons`.
- **List equality (`Computability`)**: `listBeq`, `listBeq_iff`, `computableInPolyTime_listBeq`.
-/

public section

namespace Computability

section PolyHelpers
private abbrev idB : List Bool → List Bool := id

private abbrev U : ℕ → List Unit := unaryUnit

private abbrev B : Bool → List Bool := encodeBool

private abbrev P := @encodeProdList

private abbrev PT {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ

private lemma ptId {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : PT ea ea id :=
  computableInPolyTime_id ea

private lemma ptK {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : PT ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma ptFst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (P ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma ptSnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (P ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
section
variable {α αΓ : Type} {ea : α → List αΓ}
private lemma ptLen {f : α → List Bool} (hf : PT ea idB f) : PT ea U (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idB)

private lemma ptAdd {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea U (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma ptSub {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea U (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ptMul {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea U (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ptDiv {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea U (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ptMod {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea U (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ptSucc {f : α → ℕ} (hf : PT ea U f) : PT ea U (fun x ↦ f x + 1) :=
  hf.comp computableInPolyTime_succ_unary

private lemma ptEq {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea B (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ptLe {f g : α → ℕ} (hf : PT ea U f) (hg : PT ea U g) :
    PT ea B (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma ptGetD {f : α → List Bool} {g : α → ℕ} (hf : PT ea idB f) (hg : PT ea U g) :
    PT ea B (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma ptHeadD {f : α → List Bool} (hf : PT ea idB f) :
    PT ea B (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptApp {f g : α → List Bool} (hf : PT ea idB f) (hg : PT ea idB g) :
    PT ea idB (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ptCons {b : α → Bool} {f : α → List Bool} (hb : PT ea B b) (hf : PT ea idB f) :
    PT ea idB (fun x ↦ b x :: f x) := (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma ptBitL {b : α → Bool} (hb : PT ea B b) : PT ea idB (fun x ↦ [b x]) :=
  hb.comp computableInPolyTime_list_encodeBool_to_list

private lemma ptRep {n : α → ℕ} {b : α → Bool} (hn : PT ea U n) (hb : PT ea B b) :
    PT ea idB (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private abbrev ptIte := @ComputableInPolyTime.ite
end
end PolyHelpers

section BinaryAndListCodecs

/-- LSB-first binary encoding of `n : ℕ` without trailing `false` bits (`0 ↦ []`). -/
def natToBitsLSB : ℕ → List Bool
  | 0 => [] | n + 1 => decide ((n + 1) % 2 = 1) :: natToBitsLSB ((n + 1) / 2)
termination_by n => n
decreasing_by omega

/-- Definitional unfolding of `Computability.natToBitsLSB`. -/
lemma natToBitsLSB_def (n : ℕ) :
    natToBitsLSB n = if n = 0 then [] else decide (n % 2 = 1) :: natToBitsLSB (n / 2) := by
  cases n <;> rw [natToBitsLSB] <;> rfl

/-- `natToBitsLSB 0 = []`. -/
@[simp, grind =] lemma natToBitsLSB_zero : natToBitsLSB 0 = [] := by rw [natToBitsLSB]

/-- `natToBitsLSB` unfolding for positive `n`. -/
@[simp, grind =] lemma natToBitsLSB_succ (n : ℕ) :
    natToBitsLSB (n + 1) = decide ((n + 1) % 2 = 1) :: natToBitsLSB ((n + 1) / 2) := by
  rw [natToBitsLSB]

/-- Decodes an LSB-first Boolean list into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Definitional unfolding of `Computability.bitsToNat`. -/
lemma bitsToNat_def (L : List Bool) : bitsToNat L = match L with
    | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs := by cases L <;> rfl

/-- `bitsToNat [] = 0`. -/
@[simp, grind =] lemma bitsToNat_nil : bitsToNat [] = 0 := by rfl

/-- Recursive step for `Computability.bitsToNat`. -/
@[simp, grind =] lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

private lemma bitsToNat_div (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) / 2 = bitsToNat bs := by cases b <;> simp [bitsToNat_cons]; omega

private lemma bitsToNat_mod (b : Bool) (bs : List Bool) :
    decide (bitsToNat (b :: bs) % 2 = 1) = b := by cases b <;> simp [bitsToNat_cons]

/-- `bitsToNat` is a left inverse to `natToBitsLSB`. -/
@[simp, grind =] theorem bitsToNat_natToBitsLSB (k : ℕ) : bitsToNat (natToBitsLSB k) = k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToBitsLSB_succ, bitsToNat_cons, ih ((m + 1) / 2) (by omega)]
      cases hmod : (m + 1) % 2 == 1 <;> simp_all <;> omega

/-- `natToBitsLSB` is injective. -/
theorem natToBitsLSB_injective : Function.Injective natToBitsLSB := fun _ _ h ↦ by
  simpa using congrArg bitsToNat h

/-- Every `natToBitsLSB k` has length at most `k`. -/
theorem length_natToBitsLSB_le (k : ℕ) : (natToBitsLSB k).length ≤ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToBitsLSB_succ, List.length_cons]; have := ih ((m + 1) / 2) (by omega); omega

/-- Helper decomposition for canonical LSB bit-lists. -/
theorem canonical_cons {b : Bool} {bs : List Bool}
    (h : b :: bs = [] ∨ (b :: bs).getLast? = some true) :
    (bs = [] ∨ bs.getLast? = some true) ∧ (bs = [] → b = true) := by
  rcases h with h0 | hl
  · cases h0
  · cases bs with
    | nil => exact ⟨Or.inl rfl, fun _ ↦ by simpa using hl⟩
    | cons _ _ =>
      exact ⟨Or.inr (by rwa [List.getLast?_cons_of_ne_nil (by simp)] at hl), fun h ↦ by cases h⟩

/-- Every bit string `natToBitsLSB k` is either `[]` or ends in `true`. -/
theorem natToBitsLSB_canonical (k : ℕ) :
    natToBitsLSB k = [] ∨ (natToBitsLSB k).getLast? = some true := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Or.inl natToBitsLSB_zero
    | succ m =>
      rw [natToBitsLSB_succ]; rcases ih ((m + 1) / 2) (by omega) with h0 | hl
      · obtain rfl : m = 0 := by by_contra hm; rw [natToBitsLSB_def] at h0; split_ifs at h0; omega
        exact Or.inr (by simp)
      · exact Or.inr (by rwa [List.getLast?_cons_of_ne_nil fun h ↦ by rw [h] at hl; cases hl])

/-- Any canonical bit list `L` (`L = []` or `L.getLast? = some true`) satisfies
`natToBitsLSB (bitsToNat L) = L`. -/
theorem natToBitsLSB_bitsToNat_of_canonical {L : List Bool}
    (hL : L = [] ∨ L.getLast? = some true) : natToBitsLSB (bitsToNat L) = L := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hcan, hnil⟩ := canonical_cons hL; have ih' := ih hcan
    cases bs with
    | nil => simp [hnil rfl]
    | cons c cs =>
      rw [natToBitsLSB_def]; split_ifs with h0
      · have : 0 < bitsToNat (c :: cs) :=
          Nat.pos_of_ne_zero fun hz ↦ by rw [hz, natToBitsLSB_zero] at ih'; cases ih'
        rw [bitsToNat_cons] at h0; omega
      · rw [bitsToNat_div, bitsToNat_mod, ih']

/-- Bitwise agreement `(natToBitsLSB (bitsToNat L))[i]?.getD false = L[i]?.getD false`. -/
@[simp, grind =] theorem getD_natToBitsLSB_bitsToNat (L : List Bool) (i : ℕ) :
    (natToBitsLSB (bitsToNat L))[i]?.getD false = L[i]?.getD false := by
  induction L generalizing i with
  | nil => simp
  | cons b bs ih =>
    rw [natToBitsLSB_def]; split_ifs with h0
    · have hb : b = false := by cases b <;> simp [bitsToNat_cons] at h0 ⊢
      have hbs : bitsToNat bs = 0 := by rw [bitsToNat_cons, hb] at h0; omega
      cases i <;> [simp [hb]; simpa [hbs] using ih _]
    · rw [bitsToNat_div, bitsToNat_mod]; cases i <;> [simp; simpa using ih _]

/-- Appending trailing `false` bits does not alter `bitsToNat`. -/
@[simp, grind =] lemma bitsToNat_append_replicate_false (L : List Bool) (n : ℕ) :
    bitsToNat (L ++ List.replicate n false) = bitsToNat L := by
  induction L with
  | nil => induction n with | zero => simp | succ _ ih => simpa [List.replicate_succ] using ih
  | cons _ _ ih => simp [ih]

/-- `bitsToNat (L ++ [c]) = bitsToNat L + 2 ^ L.length * (if c then 1 else 0)`. -/
lemma bitsToNat_append_singleton (L : List Bool) (c : Bool) :
    bitsToNat (L ++ [c]) = bitsToNat L + 2 ^ L.length * (if c then 1 else 0) := by
  induction L with
  | nil => cases c <;> simp
  | cons _ _ ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, pow_succ']
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega

/-- Upper bound `bitsToNat L < 2 ^ L.length`. -/
theorem bitsToNat_lt_two_pow (L : List Bool) : bitsToNat L < 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons b _ ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

private def leadingTrueCount (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun i ↦ (List.range (i + 1)).all fun t ↦ L.getD t false).length

private lemma leadingTrueCount_rep (c : ℕ) (bits : List Bool) :
    leadingTrueCount (List.replicate c true ++ false :: bits) = c := by
  let L := List.replicate c true ++ false :: bits
  have h1 : ∀ i < c, ((List.range (i + 1)).all fun t ↦ L.getD t false) = true := fun i hi ↦
    List.all_eq_true.mpr fun t ht ↦ by
      have ht' : t < c := by simp at ht; omega
      simp [L, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [ht'] : t < (List.replicate c true).length), ht']
  have h2 : ∀ j, ((List.range (c + j + 1)).all fun t ↦ L.getD t false) = false := fun j ↦
    Bool.eq_false_iff.mpr fun h ↦ by
      have := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
      simp [L, List.getD_eq_getElem?_getD] at this
  rw [leadingTrueCount, show L.length = c + (1 + bits.length) by simp [L]; omega, List.range_add,
    List.filter_append, List.length_append, List.filter_eq_self.mpr fun i hi ↦ h1 i
      (List.mem_range.mp hi), List.length_range, List.filter_map,
    List.filter_eq_nil_iff.mpr fun j _ ↦ by simpa using h2 j]; simp

/-- `natToBitsLSB` is computable in polynomial time from unary natural numbers `unaryUnit`. -/
theorem computableInPolyTime_natToBitsLSB_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) natToBitsLSB := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ let c := leadingTrueCount p.2
    let bits := (List.range (p.2.length - (c + 1))).map fun i ↦ p.2.getD (c + 1 + i) false
    if decide (c = 0) then p.2
    else List.replicate (c / 2) true ++ false :: (bits ++ [decide (c % 2 = 1)])
  let init : ℕ → List Bool := fun k ↦ List.replicate k true ++ [false]
  have hinv : ∀ k j, j ≤ k → ∃ c bits, iterUnary step init k j =
      List.replicate c true ++ false :: bits ∧ bits ++ natToBitsLSB c = natToBitsLSB k ∧
      bits.length ≤ j ∧ (c = 0 ∨ c + j ≤ k) := fun k j hj ↦ by
    induction j with
    | zero => exact ⟨k, [], by simp [init], by simp, le_rfl, Or.inr (by simp)⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨c, bits, hst, hbits, _, hcle⟩
      rw [iterUnary_succ, hst]; dsimp only [step]; rw [leadingTrueCount_rep]
      have hmap : (List.range ((List.replicate c true ++ false :: bits).length - (c + 1))).map
          (fun i ↦ (List.replicate c true ++ false :: bits).getD (c + 1 + i) false) = bits :=
        List.ext_getElem (by simp; omega) fun i hi _ ↦ by
          simp at hi; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right
            (by simp; omega : (List.replicate c true).length ≤ c + 1 + i),
            show c + 1 + i - c = i + 1 by omega, show i < bits.length by omega]
      rw [hmap]
      cases c with
      | zero => exact ⟨0, bits, by simp, hbits, by omega, Or.inl rfl⟩
      | succ m =>
        refine ⟨(m + 1) / 2, bits ++ [decide ((m + 1) % 2 = 1)], by simp, ?_, by simp; omega, ?_⟩
        · rw [List.append_assoc, List.singleton_append, ← natToBitsLSB_succ, hbits]
        · rcases hcle with h0 | _ <;> [cases h0; exact Or.inr (by omega)]
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) idB
  have hc : PT encS unaryUnit (fun p ↦ leadingTrueCount p.2) := ptSnd.comp
    ((ptLen (ptId idB)).count_lt ((ptSucc ptSnd).forall_lt (ptGetD (ptFst.comp ptFst) ptSnd)))
  have hbits := (ptSub (ptLen ptSnd) (ptSucc hc)).build_bool_list
    (ptGetD (ptFst.comp ptSnd) (ptAdd (ptFst.comp (ptSucc hc)) ptSnd))
  have hstep : PT encS idB step := (ptIte (ptEq hc (ptK encS unaryUnit 0)) ptSnd
    (ptApp (ptRep (ptDiv hc (ptK encS unaryUnit 2)) (ptK encS encodeBool true))
      (ptCons (ptK encS encodeBool false) (ptApp hbits (ptBitL (ptEq (ptMod hc (ptK encS
        unaryUnit 2)) (ptK encS unaryUnit 1))))))).of_eq fun _ ↦ rfl
  have hinit : PT unaryUnit idB init := ptApp
    (ptRep (ptId unaryUnit) (ptK unaryUnit encodeBool true)) (ptK unaryUnit idB [false])
  have hiter := (ptId unaryUnit).iterate_unary hinit hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun k j hj ↦ by
      rcases hinv k j hj with ⟨c, _, hst', _, _, hcle⟩; rw [hst']
      simp only [List.length_append, List.length_replicate, List.length_cons, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
        at hj ⊢; rcases hcle with rfl | _ <;> omega
  refine (hiter.comp computableInPolyTime_list_tail).of_eq fun k ↦ ?_
  rcases hinv k k le_rfl with ⟨c, bits, hst', hbits', _, hcle⟩
  have hc0 : c = 0 := by rcases hcle with h0 | _ <;> [exact h0; omega]
  subst hc0; dsimp only [Function.comp_apply, id_eq]; rw [hst']; simpa using hbits'

/-- Strict binary numeric comparison `b₁ < b₂` computed bit-by-bit LSB-first. -/
def bitsLt (b₁ b₂ : List Bool) : Bool :=
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    [if p.1.1.1.getD p.1.2 false == p.1.1.2.getD p.1.2 false then p.2.headD false
      else p.1.1.2.getD p.1.2 false]
  (iterUnary step (fun _ ↦ [false]) (b₁, b₂) (max b₁.length b₂.length)).headD false

/-- Definitional unfolding of `Computability.bitsLt`. -/
lemma bitsLt_def (b₁ b₂ : List Bool) :
    bitsLt b₁ b₂ = (iterUnary (fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦
      [if p.1.1.1.getD p.1.2 false == p.1.1.2.getD p.1.2 false then p.2.headD false
        else p.1.1.2.getD p.1.2 false]) (fun _ ↦ [false])
      (b₁, b₂) (max b₁.length b₂.length)).headD false := by rfl

/-- `bitsLt b₁ b₂` agrees identically with `decide (bitsToNat b₁ < bitsToNat b₂)`. -/
@[simp, grind =] theorem bitsLt_eq_decide (b₁ b₂ : List Bool) :
    bitsLt b₁ b₂ = decide (bitsToNat b₁ < bitsToNat b₂) := by
  let pref (L : List Bool) (k : ℕ) : List Bool := (List.range k).map fun i ↦ L.getD i false
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    [if p.1.1.1.getD p.1.2 false == p.1.1.2.getD p.1.2 false then p.2.headD false
      else p.1.1.2.getD p.1.2 false]
  have hinv : ∀ k, iterUnary step (fun _ ↦ [false]) (b₁, b₂) k =
      [decide (bitsToNat (pref b₁ k) < bitsToNat (pref b₂ k))] := fun k ↦ by
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      rw [iterUnary_succ, ih]; simp only [step, List.headD_cons, pref, List.range_succ,
        List.map_append, List.map_cons, List.map_nil, bitsToNat_append_singleton, List.length_map,
        List.length_range]
      have h1 := bitsToNat_lt_two_pow ((List.range k).map fun i ↦ b₁.getD i false)
      have h2 := bitsToNat_lt_two_pow ((List.range k).map fun i ↦ b₂.getD i false)
      simp only [List.length_map, List.length_range, List.getD_eq_getElem?_getD] at h1 h2 ⊢
      cases b₁[k]?.getD false <;> cases b₂[k]?.getD false <;> simp <;> omega
  have hpref : ∀ (L : List Bool) {k : ℕ}, L.length ≤ k → bitsToNat (pref L k) = bitsToNat L :=
    fun L k hk ↦ by
      rw [show pref L k = L ++ List.replicate (k - L.length) false from
        List.ext_getElem (by simp [pref]; omega) fun i hi _ ↦ by
          simp only [pref, List.length_map, List.length_range, List.getElem_map,
            List.getElem_range] at hi ⊢
          by_cases hiL : i < L.length
          · simp [List.getD_eq_getElem?_getD, hiL]
          · rw [List.getElem_append_right (Nat.not_lt.mp hiL)]
            simp [List.getD_eq_getElem?_getD, hiL],
        bitsToNat_append_replicate_false]
  rw [bitsLt_def]; change (iterUnary step _ _ _).headD false = _
  rw [hinv, List.headD_cons, hpref b₁ (le_max_left _ _), hpref b₂ (le_max_right _ _)]

/-- `bitsLt` is computable in polynomial time. -/
theorem computableInPolyTime_bitsLt :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ bitsLt p.1 p.2) := by
  let enc := encodeProdList idB idB; let encS := encodeProdList (encodeProdList enc unaryUnit) idB
  let hl1 := ptLen (ptFst (ea := idB) (eb := idB))
  let hl2 := ptLen (ptSnd (ea := idB) (eb := idB))
  have hbound : PT enc unaryUnit (fun p ↦ max p.1.length p.2.length) :=
    (ptIte (ptLe hl1 hl2) hl2 hl1).of_eq fun p ↦ by
      by_cases h : p.1.length ≤ p.2.length <;> simp [h]; omega
  have hx := ptGetD (ptFst.comp (ptFst.comp ptFst)) (ptFst.comp ptSnd : PT encS _ _)
  have hy := ptGetD (ptFst.comp (ptFst.comp ptSnd)) (ptFst.comp ptSnd : PT encS _ _)
  exact ((hbound.iterate_unary (ptK enc idB [false]) (ptBitL (ptIte (hx.beq_bool hy)
    (ptHeadD ptSnd) hy)) (Polynomial.C 1) fun _ j _ ↦ by
      cases j <;> [simp; (rw [iterUnary_succ]; simp)]).comp
        computableInPolyTime_list_headD).of_eq fun _ ↦ bitsLt_def _ _

/-- Self-delimiting binary encoding of `L : List Bool`: `[false, b]` per bit, `[true, true]`. -/
def encodeBoolList (L : List Bool) : List Bool := (L.flatMap fun b ↦ [false, b]) ++ [true, true]

/-- Definitional unfolding of `Computability.encodeBoolList`. -/
lemma encodeBoolList_def (L : List Bool) :
    encodeBoolList L = (L.flatMap fun b ↦ [false, b]) ++ [true, true] := by rfl

/-- Exact length of `encodeBoolList L`. -/
@[simp, grind =] lemma length_encodeBoolList (L : List Bool) :
    (encodeBoolList L).length = 2 * L.length + 2 := by
  rw [encodeBoolList_def]; induction L with | nil => simp | cons _ _ ih => simp at ih ⊢; omega

/-- Self-delimiting concatenation encoding of `List (List Bool)`. -/
def encodeBoolListList (Ls : List (List Bool)) : List Bool := Ls.flatMap encodeBoolList

/-- Definitional unfolding of `Computability.encodeBoolListList`. -/
lemma encodeBoolListList_def (Ls : List (List Bool)) :
    encodeBoolListList Ls = Ls.flatMap encodeBoolList := by rfl

/-- `encodeBoolListList [] = []`. -/
@[simp, grind =] lemma encodeBoolListList_nil : encodeBoolListList [] = [] := by rfl

/-- `encodeBoolListList (L :: Ls) = encodeBoolList L ++ encodeBoolListList Ls`. -/
@[simp, grind =] lemma encodeBoolListList_cons (L : List Bool) (Ls : List (List Bool)) :
    encodeBoolListList (L :: Ls) = encodeBoolList L ++ encodeBoolListList Ls := by rfl

/-- `encodeBoolListList` distributes over list concatenation (`++`). -/
@[simp, grind =] theorem encodeBoolListList_append (Ls₁ Ls₂ : List (List Bool)) :
    encodeBoolListList (Ls₁ ++ Ls₂) = encodeBoolListList Ls₁ ++ encodeBoolListList Ls₂ := by
  simp only [encodeBoolListList_def, List.flatMap_append]

/-- Number of self-delimiting segments encoded in `L : List Bool`. -/
def segCount (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun k ↦ L.getD (2 * k) false).length

/-- Definitional unfolding of `Computability.segCount`. -/
lemma segCount_def (L : List Bool) : segCount L =
    ((List.range (L.length / 2)).filter fun k ↦ L.getD (2 * k) false).length := by rfl

private def segBefore (L : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun j ↦ L.getD (2 * j) false).length

/-- Extracts the `i`-th segment from a self-delimiting `encodeBoolListList` bitstring. -/
def segGet (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun k ↦
    if decide (segBefore L k = i) && !(L.getD (2 * k) false) then
      [L.getD (2 * k + 1) false] else []

/-- Definitional unfolding of `Computability.segGet`. -/
lemma segGet_def (L : List Bool) (i : ℕ) :
    segGet L i = (List.range (L.length / 2)).flatMap fun k ↦
      if decide (((List.range k).filter fun j ↦ L.getD (2 * j) false).length = i) &&
          !(L.getD (2 * k) false) then [L.getD (2 * k + 1) false] else [] := by rfl

/-- Decodes a self-delimiting `encodeBoolListList` bitstring back into `List (List Bool)`. -/
def decodeBoolListList (L : List Bool) : List (List Bool) :=
  (List.range (segCount L)).map (segGet L)

/-- Definitional unfolding of `Computability.decodeBoolListList`. -/
lemma decodeBoolListList_def (L : List Bool) :
    decodeBoolListList L = (List.range (segCount L)).map (segGet L) := by rfl

private lemma getD_pair_even (a b : Bool) (z : List Bool) (k : ℕ) :
    (a :: b :: z).getD (2 * k.succ) false = z.getD (2 * k) false := by
  rw [show 2 * k.succ = 2 * k + 2 by omega]; rfl

private lemma getD_pair_odd (a b : Bool) (z : List Bool) (k : ℕ) :
    (a :: b :: z).getD (2 * k.succ + 1) false = z.getD (2 * k + 1) false := by
  rw [show 2 * k.succ + 1 = 2 * k + 1 + 2 by omega]; rfl

private lemma segCount_pair (a b : Bool) (z : List Bool) :
    segCount (a :: b :: z) = (if a then 1 else 0) + segCount z := by
  simp only [segCount, show (a :: b :: z).length / 2 = z.length / 2 + 1 by simp; omega,
    List.range_succ_eq_map, List.filter_cons, List.filter_map, Function.comp_def, getD_pair_even]
  rw [show (a :: b :: z).getD (2 * 0) false = a from rfl]; cases a <;> simp [Nat.add_comm]

private lemma segBefore_pair (a b : Bool) (z : List Bool) (k : ℕ) :
    segBefore (a :: b :: z) (k + 1) = (if a then 1 else 0) + segBefore z k := by
  simp only [segBefore, List.range_succ_eq_map, List.filter_cons, List.filter_map,
    Function.comp_def, getD_pair_even]
  rw [show (a :: b :: z).getD (2 * 0) false = a from rfl]; cases a <;> simp [Nat.add_comm]

private lemma segGet_pair_false (b : Bool) (z : List Bool) (i : ℕ) :
    segGet (false :: b :: z) i = if i = 0 then b :: segGet z 0 else segGet z i := by
  simp only [segGet, show (false :: b :: z).length / 2 = z.length / 2 + 1 by simp; omega,
    List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, segBefore_pair, getD_pair_even,
    getD_pair_odd, show segBefore (false :: b :: z) 0 = 0 from rfl,
    show (false :: b :: z).getD (2 * 0) false = false from rfl,
    show (false :: b :: z).getD (2 * 0 + 1) false = b from rfl]; cases i <;> simp

private lemma segGet_pair_true (b : Bool) (z : List Bool) (i : ℕ) :
    segGet (true :: b :: z) i = match i with | 0 => [] | i' + 1 => segGet z i' := by
  simp only [segGet, show (true :: b :: z).length / 2 = z.length / 2 + 1 by simp; omega,
    List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, segBefore_pair, getD_pair_even,
    getD_pair_odd, show (true :: b :: z).getD (2 * 0) false = true from rfl,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  cases i with
  | zero => exact List.flatMap_eq_nil_iff.mpr fun _ _ ↦ by simp
  | succ i' =>
    dsimp only; simp only [show ∀ k, (1 + segBefore z k = i' + 1) ↔ segBefore z k = i' by omega]

private lemma segCount_cons (x y : List Bool) :
    segCount (encodeBoolList x ++ y) = 1 + segCount y := by
  rw [encodeBoolList_def]; induction x with
  | nil => exact segCount_pair true true y | cons _ _ ih => simpa [segCount_pair] using ih

private lemma segGet_cons (x y : List Bool) (i : ℕ) :
    segGet (encodeBoolList x ++ y) i = match i with | 0 => x | i' + 1 => segGet y i' := by
  rw [encodeBoolList_def]; induction x with
  | nil => exact segGet_pair_true true y i
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [segGet_pair_false]; cases i <;> simpa [List.append_assoc] using ih

/-- `segCount (encodeBoolListList Ls) = Ls.length`. -/
@[simp, grind =] theorem segCount_encodeBoolListList (Ls : List (List Bool)) :
    segCount (encodeBoolListList Ls) = Ls.length := by
  induction Ls with
  | nil => simp [segCount]
  | cons x xs ih => rw [encodeBoolListList_cons, segCount_cons, ih, List.length_cons]; omega

/-- `segGet (encodeBoolListList Ls) i = Ls.getD i []`. -/
@[simp, grind =] theorem segGet_encodeBoolListList (Ls : List (List Bool)) (i : ℕ) :
    segGet (encodeBoolListList Ls) i = Ls.getD i [] := by
  induction Ls generalizing i with
  | nil => simp [segGet]
  | cons _ _ ih =>
    rw [encodeBoolListList_cons, segGet_cons]; cases i <;> simp [List.getD_eq_getElem?_getD, ih]

/-- `decodeBoolListList` is a left inverse to `encodeBoolListList`. -/
@[simp, grind =] theorem decodeBoolListList_encodeBoolListList (Ls : List (List Bool)) :
    decodeBoolListList (encodeBoolListList Ls) = Ls := by
  rw [decodeBoolListList_def, segCount_encodeBoolListList]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi; simp [List.getD_eq_getElem?_getD, hi]

/-- `encodeBoolListList` is injective. -/
theorem encodeBoolListList_injective : Function.Injective encodeBoolListList := fun _ _ h ↦ by
  simpa using congrArg decodeBoolListList h

/-- `encodeBoolList` is injective. -/
theorem encodeBoolList_injective : Function.Injective encodeBoolList := fun a b h ↦
  (List.cons.inj (encodeBoolListList_injective (by simpa using congrArg id h :
    encodeBoolListList [a] = encodeBoolListList [b]))).1

/-- Decidable equality check on `List Bool`. -/
def listBeq (a b : List Bool) : Bool := a == b

/-- Definitional unfolding of `Computability.listBeq`. -/
lemma listBeq_def (a b : List Bool) : listBeq a b = (a == b) := by rfl

/-- Boolean equivalence `listBeq a b = true ↔ a = b`. -/
@[simp, grind =] theorem listBeq_iff {a b : List Bool} : listBeq a b = true ↔ a = b := by
  simp [listBeq_def]

/-- `listBeq` is computable in polynomial time. -/
theorem computableInPolyTime_listBeq :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ listBeq p.1 p.2) := by
  let h1 := ptFst (ea := idB) (eb := idB); let h2 := ptSnd (ea := idB) (eb := idB)
  refine ((ptEq (ptLen h1) (ptLen h2)).and ((ptLen h1).forall_lt
    ((ptGetD (ptFst.comp h1) ptSnd).beq_bool (ptGetD (ptFst.comp h2) ptSnd)))).of_eq
      fun ⟨a, b⟩ ↦ by
    rw [listBeq_def, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨fun ⟨hl, hg⟩ ↦ List.ext_getElem hl fun i hi _ ↦ by
      simpa [List.getD_eq_getElem?_getD, hi, hl ▸ hi] using hg i hi,
      by rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- `segCount` is computable in polynomial time. -/
theorem computableInPolyTime_segCount :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit segCount :=
  ((ptDiv (ptLen (ptId idB)) (ptK idB unaryUnit 2)).count_lt
    (ptGetD ptFst (ptMul (ptK _ unaryUnit 2) ptSnd))).of_eq fun _ ↦ by simp [segCount_def]

/-- `segGet` is computable in polynomial time. -/
theorem computableInPolyTime_segGet :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ segGet p.1 p.2) := by
  let enc := encodeProdList idB unaryUnit; let encK := encodeProdList enc unaryUnit
  have hbef := ptEq ((ptSnd (ea := enc) (eb := unaryUnit)).count_lt
    (ptGetD (ptFst.comp (ptFst.comp ptFst)) (ptMul (ptK _ unaryUnit 2) ptSnd)))
    (ptFst.comp ptSnd)
  have h2k := ptMul (ptK encK unaryUnit 2) (ptSnd (ea := enc) (eb := unaryUnit))
  exact ((ptDiv (ptLen (ptFst (ea := idB) (eb := unaryUnit)))
      (ptK enc unaryUnit 2)).build_flatMap_bool
    (ptIte (hbef.and (ptGetD (ptFst.comp ptFst) h2k).not)
      (ptBitL (ptGetD (ptFst.comp ptFst) (ptSucc h2k))) (ptK encK idB []))).of_eq fun ⟨_, _⟩ ↦ rfl

/-- `encodeBoolList` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBoolList :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) encodeBoolList := by
  let enc := encodeProdList idB unaryUnit
  refine (ptApp ((ptLen (ptId idB)).build_flatMap_bool
    (ptCons (ptK enc encodeBool false) (ptBitL (ptGetD ptFst ptSnd))))
    (ptK idB idB [true, true])).of_eq fun L ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [encodeBoolList_def]; congr 1
  induction L with
  | nil => simp
  | cons _ _ ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
    simpa [List.flatMap_map, Function.comp_def] using ih

/-- `encodeBoolListList` is computable in polynomial time under its canonical encoding. -/
theorem computableInPolyTime_encodeBoolListList :
    ComputableInPolyTime encodeBoolListList (id : List Bool → List Bool) encodeBoolListList :=
  (computableInPolyTime_id idB).reencode fun _ ↦ rfl

/-- Prepending `encodeBoolList x` onto a segment encoding is computable in polynomial time. -/
theorem computableInPolyTime_encodeBoolList_cons :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ encodeBoolList p.1 ++ p.2) :=
  ptApp (ptFst.comp computableInPolyTime_encodeBoolList) ptSnd

end BinaryAndListCodecs

end Computability
