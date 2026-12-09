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

public import PaperLib.Computability.Complexity.NPFormula
public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.FormulaOps

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Cook–Reckhow Propositional Proof Systems and Truth-Table System

Canonical Cook–Reckhow propositional proof systems (`ProofComplexity.IsCookReckhow`
on polynomial-time functions `P : List Bool → List Bool` with range `TAUT`) and propositional
proof verifiers (`ProofComplexity.IsPropProofVerifier` on `V : List Bool × List Bool → Bool`),
their equivalence (`IsCookReckhow.toVerifier`, `IsPropProofVerifier.toCookReckhow`),
the canonical truth-table verifier `ProofComplexity.truthTableVerify`, and non-vacuity witnesses.

## Main declarations

- `ProofComplexity.IsCookReckhow`, `ProofComplexity.IsPropProofVerifier`,
  `ProofComplexity.Proves`, `ProofComplexity.IsPropProofVerifier.sound`,
  `ProofComplexity.IsPropProofVerifier.exists_proof`,
  `ProofComplexity.IsCookReckhow.toVerifier`,
  `ProofComplexity.IsPropProofVerifier.toCookReckhow`: Cook–Reckhow propositional proof systems and
  binary proof verifiers.
- `ProofComplexity.truthTableVerify`, `ProofComplexity.truthTableVerify_eq_true_iff`,
  `ProofComplexity.instIsPropProofVerifierTruthTableVerify`,
  `ProofComplexity.truthTableVerify_proves_tautology`,
  `ProofComplexity.exists_propProofVerifier_witness`: polynomial-time truth-table verifier,
  completeness/soundness characterization, and non-vacuity.
-/

public section

namespace ProofComplexity

open BooleanCircuit BooleanCircuit.Formula Computability

/-- A Cook–Reckhow propositional proof system is a deterministic polynomial-time computable
function `P : List Bool → List Bool` whose range equals the set of encoded propositional
tautologies (`encodeFormula φ` with `φ.IsTautology`). -/
class IsCookReckhow (P : List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time computability of `P`. -/
  polyTime : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) P
  /-- Range characterization: `Set.range P` equals encoded tautologies. -/
  range_eq : Set.range P = {w : List Bool | ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsTautology}

/-- Binary Cook–Reckhow propositional proof verifier `V : List Bool × List Bool → Bool` accepting
`(encodeFormula φ, π)` in deterministic polynomial time, sound and complete for propositional
tautologies over `Formula ℕ`. -/
class IsPropProofVerifier (V : List Bool × List Bool → Bool) : Prop where
  /-- Deterministic polynomial-time computability of `V`. -/
  polyTime : ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) encodeBool V
  /-- Soundness: every accepted pair encodes a propositional tautology. -/
  sound_raw : ∀ w π : List Bool, V (w, π) = true →
    ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsTautology
  /-- Completeness: every tautology admits at least one accepting proof bitstring. -/
  complete : ∀ φ : Formula ℕ, φ.IsTautology → ∃ π : List Bool, V (encodeFormula φ, π) = true

/-- Proof relation `Proves V φ π`: bitstring `π` is accepted by `V` as a proof of `φ`. -/
def Proves (V : List Bool × List Bool → Bool) (φ : Formula ℕ) (π : List Bool) : Prop :=
  V (encodeFormula φ, π) = true

/-- Definitional unfolding of `ProofComplexity.Proves`. -/
lemma proves_def (V : List Bool × List Bool → Bool) (φ : Formula ℕ) (π : List Bool) :
    Proves V φ π = (V (encodeFormula φ, π) = true) := by rfl

/-- Equivalence characterization of `ProofComplexity.Proves`. -/
@[simp, grind =] lemma proves_iff (V : List Bool × List Bool → Bool) (φ : Formula ℕ)
    (π : List Bool) : Proves V φ π ↔ V (encodeFormula φ, π) = true := Iff.rfl

/-- Every formula accepted by a sound proof verifier `V` is a propositional tautology. -/
theorem IsPropProofVerifier.sound {V : List Bool × List Bool → Bool} [hV : IsPropProofVerifier V]
    {φ : Formula ℕ} {π : List Bool} (h : Proves V φ π) : φ.IsTautology := by
  obtain ⟨ψ, heq, hψ⟩ := hV.sound_raw (encodeFormula φ) π h
  obtain rfl := encodeFormula_injective heq
  exact hψ

/-- Every propositional tautology has an accepting proof in `V`. -/
theorem IsPropProofVerifier.exists_proof {V : List Bool × List Bool → Bool}
    [hV : IsPropProofVerifier V] {φ : Formula ℕ} (h : φ.IsTautology) :
    ∃ π : List Bool, Proves V φ π := hV.complete φ h

/-- Converts a Cook–Reckhow map `P : List Bool → List Bool` into its canonical binary proof
verifier `(w, π) ↦ P π == w`. -/
def verifierOfCookReckhow (P : List Bool → List Bool) (p : List Bool × List Bool) : Bool :=
  listBeq (P p.2) p.1

/-- Definitional unfolding of `ProofComplexity.verifierOfCookReckhow`. -/
lemma verifierOfCookReckhow_def (P : List Bool → List Bool) (p : List Bool × List Bool) :
    verifierOfCookReckhow P p = listBeq (P p.2) p.1 := by rfl

/-- Every Cook–Reckhow propositional proof system yields a binary proof verifier accepting the
exact same proof strings `π`. -/
theorem IsCookReckhow.toVerifier {P : List Bool → List Bool}
    (hP : IsCookReckhow P) : IsPropProofVerifier (verifierOfCookReckhow P) where
  polyTime :=
    ((computableInPolyTime_snd (id : List Bool → List Bool)
        (id : List Bool → List Bool)).comp hP.polyTime |>.prodMk
      (computableInPolyTime_fst (id : List Bool → List Bool)
        (id : List Bool → List Bool))).comp computableInPolyTime_listBeq
  sound_raw w π h := by
    rw [verifierOfCookReckhow_def, listBeq_iff] at h
    have hw : w ∈ Set.range P := ⟨π, h⟩
    rw [hP.range_eq] at hw
    exact hw
  complete φ htaut := by
    have hmem : encodeFormula φ ∈ Set.range P := by
      rw [hP.range_eq]; exact ⟨φ, rfl, htaut⟩
    rcases hmem with ⟨π, hπ⟩
    exact ⟨π, by rw [verifierOfCookReckhow_def, listBeq_iff, hπ]⟩

/-- Wraps a binary proof verifier `V` into a single-argument Cook–Reckhow map decoding `(w, π)`
via `decodePairFst`/`decodePairSnd`. -/
def cookReckhowOfVerifier (V : List Bool × List Bool → Bool) (z : List Bool) : List Bool :=
  let w := decodePairFst z
  let π := decodePairSnd z
  if V (w, π) then w else encodeFormula .top

/-- Definitional unfolding of `ProofComplexity.cookReckhowOfVerifier`. -/
lemma cookReckhowOfVerifier_def (V : List Bool × List Bool → Bool) (z : List Bool) :
    cookReckhowOfVerifier V z =
      if V (decodePairFst z, decodePairSnd z) then decodePairFst z else encodeFormula .top := by
  rfl

/-- Every binary proof verifier induces a Cook–Reckhow propositional proof system. -/
theorem IsPropProofVerifier.toCookReckhow {V : List Bool × List Bool → Bool}
    (hV : IsPropProofVerifier V) : IsCookReckhow (cookReckhowOfVerifier V) where
  polyTime :=
    let hPair := computableInPolyTime_decodePairFst.prodMk computableInPolyTime_decodePairSnd
    ComputableInPolyTime.ite (hPair.comp hV.polyTime) computableInPolyTime_decodePairFst
      (computableInPolyTime_const _ _ (encodeFormula .top))
  range_eq := by
    ext w; constructor
    · rintro ⟨z, rfl⟩
      dsimp only [cookReckhowOfVerifier]
      split_ifs with h
      · exact hV.sound_raw _ _ h
      · exact ⟨.top, rfl, isTautology_top⟩
    · rintro ⟨φ, rfl, htaut⟩
      obtain ⟨π, hπ⟩ := hV.complete φ htaut
      refine ⟨encodeBoolPairPadded (encodeFormula φ) π π.length, ?_⟩
      obtain ⟨h1, h2⟩ := decodePair_encodeBoolPairPadded (encodeFormula φ) π le_rfl
      simp [cookReckhowOfVerifier, h1, h2, hπ]

/-- Polynomial-time truth-table verifier: checks well-formedness of `w`, checks that
`2 ^ φ.vars.card ≤ π.length` (using `pow2Capped`), and checks every truth assignment mask
`j < 2 ^ φ.vars.card`. -/
def truthTableVerify (p : List Bool × List Bool) : Bool :=
  let w := p.1; let π := p.2
  let V := varsOfFormulaBits w
  let N := pow2Capped (segCount V) π.length
  isWellFormedFormulaBits w && decide (N ≤ π.length) &&
    (List.range N).all fun j ↦ evalFormulaBits (subsetByMask V j) w

/-- Definitional unfolding of `ProofComplexity.truthTableVerify`. -/
lemma truthTableVerify_def (w π : List Bool) :
    truthTableVerify (w, π) =
      (isWellFormedFormulaBits w &&
        decide (pow2Capped (segCount (varsOfFormulaBits w)) π.length ≤ π.length) &&
        (List.range (pow2Capped (segCount (varsOfFormulaBits w)) π.length)).all
          fun j ↦ evalFormulaBits (subsetByMask (varsOfFormulaBits w) j) w) := by rfl

private lemma truthTableVerify_polyTime :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool truthTableVerify := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList idB idB
  let encU := encodeProdList enc unaryUnit
  have hw : ComputableInPolyTime enc idB (fun p ↦ p.1) := computableInPolyTime_fst idB idB
  have hπ : ComputableInPolyTime enc idB (fun p ↦ p.2) := computableInPolyTime_snd idB idB
  have hwf : ComputableInPolyTime enc encodeBool (fun p ↦ isWellFormedFormulaBits p.1) :=
    hw.comp computableInPolyTime_isWellFormedFormulaBits
  have hV : ComputableInPolyTime enc idB (fun p ↦ varsOfFormulaBits p.1) :=
    hw.comp computableInPolyTime_varsOfFormulaBits
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ segCount (varsOfFormulaBits p.1)) :=
    hV.comp computableInPolyTime_segCount
  have hcap : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.length) :=
    hπ.comp (computableInPolyTime_length idB)
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p ↦ pow2Capped (segCount (varsOfFormulaBits p.1)) p.2.length) :=
    (hm.prodMk hcap).comp computableInPolyTime_pow2Capped
  have hle : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (pow2Capped (segCount (varsOfFormulaBits p.1)) p.2.length ≤ p.2.length)) :=
    (hN.prodMk hcap).comp computableInPolyTime_le_unary
  have hV' : ComputableInPolyTime encU idB (fun q ↦ varsOfFormulaBits q.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hV
  have hj : ComputableInPolyTime encU unaryUnit (fun q ↦ q.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hsub : ComputableInPolyTime encU idB (fun q ↦ subsetByMask (varsOfFormulaBits q.1.1) q.2) :=
    (hV'.prodMk hj).comp computableInPolyTime_subsetByMask
  have hw' : ComputableInPolyTime encU idB (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hw
  have hev : ComputableInPolyTime encU encodeBool
      (fun q ↦ evalFormulaBits (subsetByMask (varsOfFormulaBits q.1.1) q.2) q.1.1) :=
    (hsub.prodMk hw').comp computableInPolyTime_evalFormulaBits
  exact ((hwf.and hle).and (hN.forall_lt hev)).of_eq fun _ ↦ rfl

private lemma eval_truthTable_of_vars {φ : Formula ℕ}
    (hall : ∀ j < 2 ^ φ.vars.card,
      evalFormulaBits (subsetByMask (varsOfFormulaBits (encodeFormula φ)) j)
        (encodeFormula φ) = true) :
    φ.IsTautology := by
  obtain ⟨L, _, hV, hiff⟩ := varsOfFormulaBits_spec φ
  have hcard : L.length = φ.vars.card := by
    have hs := segCount_varsOfFormulaBits φ
    rw [hV, segCount_encodeBoolListList] at hs; exact hs
  intro v
  let vals : List Bool := L.map fun b ↦ v (bitsToNat b)
  let j := bitsToNat vals
  have hj : j < 2 ^ φ.vars.card := by
    simpa [j, vals, List.length_map, hcard] using bitsToNat_lt_two_pow vals
  have hev := hall j hj
  rw [evalFormulaBits_encodeFormula] at hev
  rw [← hev]
  refine eval_congr_vars φ fun x hx ↦ ?_
  have hbx : natToBitsLSB x ∈ L := (hiff (natToBitsLSB x)).mpr ⟨x, hx, rfl⟩
  obtain ⟨r, hrL, hrx⟩ := List.mem_iff_getElem.mp hbx
  let r' : Fin L.length := ⟨r, hrL⟩
  have heqv : v x = listMemEncoded (subsetByMask (varsOfFormulaBits (encodeFormula φ)) j)
      (natToBitsLSB x) := by
    rw [Bool.eq_iff_iff, hV, listMemEncoded_iff, mem_decodeBoolListList_subsetByMask]
    constructor
    · intro hvx
      refine ⟨r', hrx, ?_⟩
      simp [j, vals, r', List.getD_eq_getElem?_getD, hrL, hrx, hvx, getD_natToBitsLSB_bitsToNat]
    · rintro ⟨s, hsx, hbit⟩
      have hg := getD_natToBitsLSB_bitsToNat vals s.val
      simp only [vals, List.getElem?_map, List.getElem?_eq_getElem s.isLt, Option.map_some,
        Option.getD_some, hsx, bitsToNat_natToBitsLSB] at hg
      simp only [j, List.getD_eq_getElem?_getD] at hbit
      rw [hg] at hbit
      exact hbit
  exact heqv

/-- Exact Boolean characterization of `truthTableVerify`. -/
theorem truthTableVerify_eq_true_iff (w π : List Bool) :
    truthTableVerify (w, π) = true ↔
      ∃ φ : Formula ℕ, w = encodeFormula φ ∧ 2 ^ φ.vars.card ≤ π.length ∧ φ.IsTautology := by
  constructor
  · intro h
    rw [truthTableVerify_def] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      isWellFormedFormulaBits_iff] at h
    obtain ⟨⟨⟨φ, rfl⟩, hle⟩, hall⟩ := h
    rw [segCount_varsOfFormulaBits, pow2Capped_eq] at hle hall
    have hpow : 2 ^ φ.vars.card ≤ π.length := by omega
    refine ⟨φ, rfl, hpow, eval_truthTable_of_vars fun j hj ↦ hall j (by omega)⟩
  · rintro ⟨φ, rfl, hpow, htaut⟩
    rw [truthTableVerify_def]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      isWellFormedFormulaBits_encodeFormula, true_and, segCount_varsOfFormulaBits, pow2Capped_eq]
    refine ⟨by omega, fun j _ ↦ ?_⟩
    rw [evalFormulaBits_encodeFormula]
    exact htaut _

/-- `truthTableVerify` is a Cook–Reckhow propositional proof verifier. -/
instance instIsPropProofVerifierTruthTableVerify : IsPropProofVerifier truthTableVerify where
  polyTime := truthTableVerify_polyTime
  sound_raw w π h :=
    let ⟨φ, heq, _, htaut⟩ := (truthTableVerify_eq_true_iff w π).mp h
    ⟨φ, heq, htaut⟩
  complete φ htaut :=
    ⟨List.replicate (2 ^ φ.vars.card) false,
      (truthTableVerify_eq_true_iff (encodeFormula φ) _).mpr
        ⟨φ, rfl, by simp, htaut⟩⟩

/-- Exact characterization of `Proves truthTableVerify φ π`. -/
theorem proves_truthTableVerify_iff (φ : Formula ℕ) (π : List Bool) :
    Proves truthTableVerify φ π ↔ 2 ^ φ.vars.card ≤ π.length ∧ φ.IsTautology := by
  change truthTableVerify (encodeFormula φ, π) = true ↔ _
  rw [truthTableVerify_eq_true_iff]
  exact ⟨fun ⟨ψ, heq, hpow, ht⟩ ↦
      let e := encodeFormula_injective heq
      e ▸ ⟨hpow, ht⟩,
    fun ⟨hpow, ht⟩ ↦ ⟨φ, rfl, hpow, ht⟩⟩

/-- Every tautology `φ` has a canonical truth-table proof of length `2 ^ φ.vars.card`. -/
theorem truthTableVerify_proves_tautology {φ : Formula ℕ} (h : φ.IsTautology) :
    Proves truthTableVerify φ (List.replicate (2 ^ φ.vars.card) false) :=
  (proves_truthTableVerify_iff φ _).mpr ⟨by simp, h⟩

/-- Concrete non-vacuity witness for `IsPropProofVerifier` and `IsCookReckhow`:
`truthTableVerify` proves `x ∨ ¬x` with a `2`-bit certificate and rejects the non-tautology `x`. -/
theorem exists_propProofVerifier_witness :
    ∃ (V : List Bool × List Bool → Bool) (_ : IsPropProofVerifier V)
      (_ : IsCookReckhow (cookReckhowOfVerifier V))
      (φ ψ : Formula ℕ) (π : List Bool),
      Proves V φ π ∧ ¬ ∃ π', Proves V ψ π' := by
  refine ⟨truthTableVerify, instIsPropProofVerifierTruthTableVerify,
    instIsPropProofVerifierTruthTableVerify.toCookReckhow,
    (Formula.var 0).sup (Formula.var 0).compl, Formula.var 0, List.replicate 2 false, ?_, ?_⟩
  · refine (proves_truthTableVerify_iff _ _).mpr ⟨by simp, fun v ↦ ?_⟩
    simp
  · rintro ⟨π', hπ'⟩
    exact Bool.false_ne_true
      (((proves_truthTableVerify_iff (Formula.var 0) π').mp hπ').2 (fun _ ↦ false))

end ProofComplexity
