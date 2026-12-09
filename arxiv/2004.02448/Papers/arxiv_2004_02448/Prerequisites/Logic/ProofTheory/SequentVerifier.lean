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

public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.BoundedDepthLK
public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.CookReckhow

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sequent-Calculus Embeddability (`ContainsLK32`) and Depth-$3/2$ Line-Proof Verifier

Formalizes the premise-list projection `BooleanCircuit.Formula.SeqLKTree.premises`, the
polynomial-time simulation predicate `ProofComplexity.IsPropProofVerifier.ContainsLK32` for
$\mathrm{LK}$ derivations with $\mathrm{Depth}_{3/2}$ cuts (`SeqLKTree.IsCut32DerivFrom`), and
the concrete polynomial-time line-proof Cook--Reckhow verifier `ProofComplexity.lk32CutVerify`
together with its soundness and line-checking rules.

## Main declarations

- `BooleanCircuit.Formula.SeqLKTree.premises`,
  `BooleanCircuit.Formula.SeqLKTree.IsDerivFrom.mem_premises`,
  `BooleanCircuit.Formula.SeqLKTree.IsDerivFrom.restrict_premises`: premise extraction and
  restriction for `SeqLKTree` derivations.
- `ProofComplexity.IsPropProofVerifier.ContainsLK32`,
  `ProofComplexity.IsPropProofVerifier.ContainsLK32.of_premises`: polynomial simulation of
  $\mathrm{LK}$ derivations with $\mathrm{Depth}_{3/2}$ cuts from verifier-proved premises.
- `ProofComplexity.lk32Line`, `ProofComplexity.lk32LineShift`, `ProofComplexity.lk32LineValid`,
  `ProofComplexity.lk32CutVerify`: line encoding, offset shifting, rule verification, and the
  polynomial-time line-proof Cook--Reckhow verifier for $\mathrm{LK}$ with $\mathrm{Depth}_{3/2}$
  cuts, together with polynomial-time computability, soundness, and rule validity lemmas.
-/

public section

namespace BooleanCircuit.Formula

section PremiseExtraction

variable {α : Type*}

/-- Collects the list of premise formulas introduced at `.premise` leaves of a `SeqLKTree α`
(with multiplicity matching the tree leaves). -/
def SeqLKTree.premises : SeqLKTree α → List (Formula α)
  | .premise φ => [φ]
  | .init _ | .botL | .topR => []
  | .weakL _ t | .weakR _ t | .contractL t | .contractR t
  | .focusL _ t | .focusR _ t | .moveFrontL _ t | .moveFrontR _ t
  | .complL t | .complR t | .infL t | .supR t => t.premises
  | .infR t₁ t₂ | .supL t₁ t₂ | .cut _ t₁ t₂ => t₁.premises ++ t₂.premises

/-- Definitional unfolding of `SeqLKTree.premises`. -/
lemma SeqLKTree.premises_def (t : SeqLKTree α) : t.premises = match t with
    | .premise φ => [φ]
    | .init _ | .botL | .topR => []
    | .weakL _ t | .weakR _ t | .contractL t | .contractR t
    | .focusL _ t | .focusR _ t | .moveFrontL _ t | .moveFrontR _ t
    | .complL t | .complR t | .infL t | .supR t => t.premises
    | .infR t₁ t₂ | .supL t₁ t₂ | .cut _ t₁ t₂ => t₁.premises ++ t₂.premises := by
  cases t <;> rfl

@[simp, grind =] lemma SeqLKTree.premises_premise (φ : Formula α) :
    (SeqLKTree.premise φ).premises = [φ] := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_init (φ : Formula α) :
    (SeqLKTree.init φ).premises = [] := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_botL :
    (SeqLKTree.botL : SeqLKTree α).premises = [] := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_topR :
    (SeqLKTree.topR : SeqLKTree α).premises = [] := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_weakL (φ : Formula α) (t : SeqLKTree α) :
    (SeqLKTree.weakL φ t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_weakR (φ : Formula α) (t : SeqLKTree α) :
    (SeqLKTree.weakR φ t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_contractL (t : SeqLKTree α) :
    (SeqLKTree.contractL t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_contractR (t : SeqLKTree α) :
    (SeqLKTree.contractR t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_focusL (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.focusL k t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_focusR (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.focusR k t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_moveFrontL (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.moveFrontL k t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_moveFrontR (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.moveFrontR k t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_complL (t : SeqLKTree α) :
    (SeqLKTree.complL t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_complR (t : SeqLKTree α) :
    (SeqLKTree.complR t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_infL (t : SeqLKTree α) :
    (SeqLKTree.infL t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_infR (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.infR t₁ t₂).premises = t₁.premises ++ t₂.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_supL (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.supL t₁ t₂).premises = t₁.premises ++ t₂.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_supR (t : SeqLKTree α) :
    (SeqLKTree.supR t).premises = t.premises := by rw [SeqLKTree.premises_def]

@[simp, grind =] lemma SeqLKTree.premises_cut (φ : Formula α) (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.cut φ t₁ t₂).premises = t₁.premises ++ t₂.premises := by rw [SeqLKTree.premises_def]

/-- Every formula in `t.premises` belongs to the ambient premise set `Γ₀` of a derivation. -/
theorem SeqLKTree.IsDerivFrom.mem_premises {Γ₀ : Set (Formula α)} {c s : Formula α → Prop}
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} (hd : t.IsDerivFrom Γ₀ c s Γ Δ)
    {γ : Formula α} (hγ : γ ∈ t.premises) : γ ∈ Γ₀ := by
  induction hd with
  | premise hφ _ => simp only [SeqLKTree.premises_premise, List.mem_singleton] at hγ; exact hγ ▸ hφ
  | init _ | botL _ | topR _ => simp at hγ
  | weakL _ _ ih | weakR _ _ ih | contractL _ ih | contractR _ ih
  | focusL _ _ ih | focusR _ _ ih | moveFrontL _ _ ih | moveFrontR _ _ ih
  | complL _ _ ih | complR _ _ ih | infL _ _ ih | supR _ _ ih => exact ih (by simpa using hγ)
  | infR _ _ _ ih₁ ih₂ | supL _ _ _ ih₁ ih₂ | cut _ _ _ _ ih₁ ih₂ =>
    simp only [SeqLKTree.premises_infR, SeqLKTree.premises_supL, SeqLKTree.premises_cut,
      List.mem_append] at hγ
    exact hγ.elim ih₁ ih₂

/-- Restricts any `SeqLKTree.IsDerivFrom` to the finite subset `{γ | γ ∈ t.premises}`. -/
theorem SeqLKTree.IsDerivFrom.restrict_premises {Γ₀ : Set (Formula α)} {c s : Formula α → Prop}
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} (hd : t.IsDerivFrom Γ₀ c s Γ Δ) :
    t.IsDerivFrom {γ | γ ∈ t.premises} c s Γ Δ := by
  induction hd with
  | premise _ hsf => exact .premise (by simp) hsf
  | init hsf => exact .init hsf
  | botL hsf => exact .botL hsf
  | topR hsf => exact .topR hsf
  | weakL hsf _ ih => exact .weakL hsf ih
  | weakR hsf _ ih => exact .weakR hsf ih
  | contractL _ ih => exact .contractL ih
  | contractR _ ih => exact .contractR ih
  | focusL hk _ ih => exact .focusL hk ih
  | focusR hk _ ih => exact .focusR hk ih
  | moveFrontL hk _ ih => exact .moveFrontL hk ih
  | moveFrontR hk _ ih => exact .moveFrontR hk ih
  | complL hsf _ ih => exact .complL hsf ih
  | complR hsf _ ih => exact .complR hsf ih
  | infL hsf _ ih => exact .infL hsf ih
  | infR hsf _ _ ih₁ ih₂ =>
    exact .infR hsf (ih₁.mono (fun _ h ↦ List.mem_append_left _ h) (fun _ ↦ id) (fun _ ↦ id))
      (ih₂.mono (fun _ h ↦ List.mem_append_right _ h) (fun _ ↦ id) (fun _ ↦ id))
  | supL hsf _ _ ih₁ ih₂ =>
    exact .supL hsf (ih₁.mono (fun _ h ↦ List.mem_append_left _ h) (fun _ ↦ id) (fun _ ↦ id))
      (ih₂.mono (fun _ h ↦ List.mem_append_right _ h) (fun _ ↦ id) (fun _ ↦ id))
  | supR hsf _ ih => exact .supR hsf ih
  | cut hcf hsf _ _ ih₁ ih₂ =>
    exact .cut hcf hsf (ih₁.mono (fun _ h ↦ List.mem_append_left _ h) (fun _ ↦ id) (fun _ ↦ id))
      (ih₂.mono (fun _ h ↦ List.mem_append_right _ h) (fun _ ↦ id) (fun _ ↦ id))

end PremiseExtraction

end BooleanCircuit.Formula

namespace ProofComplexity

open BooleanCircuit BooleanCircuit.Formula Computability

/-! ### Simulation of Bounded-Depth Sequent Calculus (`ContainsLK32`) -/

/-- A binary proof verifier `V` contains $\mathrm{LK}_{3/2}$ if a fixed polynomial bounds the
`V`-proof length of any formula `φ` derived via `SeqLKTree.IsCut32DerivFrom Γ₀ [] [φ]` in terms
of `t.formulaBitSum` and the lengths of `V`-proofs of `t`'s premises. -/
def IsPropProofVerifier.ContainsLK32 (V : List Bool × List Bool → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ (Γ₀ : Set (Formula ℕ)) (t : SeqLKTree ℕ) (φ : Formula ℕ)
    (P : Formula ℕ → List Bool),
    t.IsCut32DerivFrom Γ₀ [] [φ] →
    (∀ γ ∈ Γ₀, Proves V γ (P γ)) →
    ∃ π : List Bool,
      π.length ≤ q.eval (t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum) ∧
      Proves V φ π

/-- Definitional unfolding of `ProofComplexity.IsPropProofVerifier.ContainsLK32`. -/
lemma isPropProofVerifier_containsLK32_def (V : List Bool × List Bool → Bool) :
    IsPropProofVerifier.ContainsLK32 V =
      (∃ q : Polynomial ℕ, ∀ (Γ₀ : Set (Formula ℕ)) (t : SeqLKTree ℕ) (φ : Formula ℕ)
        (P : Formula ℕ → List Bool),
        t.IsCut32DerivFrom Γ₀ [] [φ] →
        (∀ γ ∈ Γ₀, Proves V γ (P γ)) →
        ∃ π : List Bool,
          π.length ≤ q.eval (t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum) ∧
          Proves V φ π) := by rfl

/-- Equivalence characterization of `ProofComplexity.IsPropProofVerifier.ContainsLK32`. -/
@[simp, grind =] lemma isPropProofVerifier_containsLK32_iff
    {V : List Bool × List Bool → Bool} :
    IsPropProofVerifier.ContainsLK32 V ↔
      ∃ q : Polynomial ℕ, ∀ (Γ₀ : Set (Formula ℕ)) (t : SeqLKTree ℕ) (φ : Formula ℕ)
        (P : Formula ℕ → List Bool),
        t.IsCut32DerivFrom Γ₀ [] [φ] →
        (∀ γ ∈ Γ₀, Proves V γ (P γ)) →
        ∃ π : List Bool,
          π.length ≤ q.eval (t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum) ∧
          Proves V φ π := Iff.rfl

/-- Applying `ContainsLK32` requires proofs only for the formulas actually appearing in
`t.premises`. -/
theorem IsPropProofVerifier.ContainsLK32.of_premises {V : List Bool × List Bool → Bool}
    (hLK : IsPropProofVerifier.ContainsLK32 V) :
    ∃ q : Polynomial ℕ, ∀ (Γ₀ : Set (Formula ℕ)) (t : SeqLKTree ℕ) (φ : Formula ℕ)
      (P : Formula ℕ → List Bool),
      t.IsCut32DerivFrom Γ₀ [] [φ] →
      (∀ γ ∈ t.premises, Proves V γ (P γ)) →
      ∃ π : List Bool,
        π.length ≤ q.eval (t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum) ∧
        Proves V φ π := by
  obtain ⟨q, hq⟩ := hLK
  exact ⟨q, fun Γ₀ t φ P hd hP ↦ hq {γ | γ ∈ t.premises} t φ P
    (SeqLKTree.isCut32DerivFrom_iff.mpr
      (SeqLKTree.IsDerivFrom.restrict_premises (SeqLKTree.isCut32DerivFrom_iff.mp hd))) hP⟩

/-! ### Concrete Line-Proof Verifier `lk32CutVerify` -/

section PolyHelpers
private abbrev idB : List Bool → List Bool := id

private abbrev PT {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ

private lemma ptId {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : PT ea ea id :=
  computableInPolyTime_id ea

private lemma ptK {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : PT ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma ptFst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma ptSnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma ptLen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea unaryUnit (fun x ↦ (f x).length) := hf.comp (computableInPolyTime_length idB)

private lemma ptAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma ptMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ptSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ptLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma ptLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ptEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ptGetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : PT ea idB f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma ptDrop {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    {k : α → ℕ} (hf : PT ea idB f) (hk : PT ea unaryUnit k) :
    PT ea idB (fun x ↦ (f x).drop (k x)) :=
  ((ptSub (ptLen hf) hk).build_bool_list
    (ptGetD (ptFst.comp hf) (ptAdd (ptFst.comp hk) ptSnd))).of_eq fun x ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi
      simp [List.getD_eq_getElem?_getD, show k x + i < (f x).length by omega]

private lemma ptApp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : PT ea idB f) (hg : PT ea idB g) : PT ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ptEncSeg {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea idB (fun x ↦ encodeBoolList (f x)) := hf.comp computableInPolyTime_encodeBoolList

private lemma ptSegCount {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : PT ea idB f) : PT ea unaryUnit (fun x ↦ segCount (f x)) :=
  hf.comp computableInPolyTime_segCount

private lemma ptSegGet {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : PT ea idB f) (hi : PT ea unaryUnit i) : PT ea idB (fun x ↦ segGet (f x) (i x)) :=
  (hf.prodMk hi).comp computableInPolyTime_segGet

private lemma ptBeq {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : PT ea idB f) (hg : PT ea idB g) : PT ea encodeBool (fun x ↦ listBeq (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_listBeq

private abbrev ptIte := @ComputableInPolyTime.ite
end PolyHelpers

private def isCanonicalFormulaListBits (s : List Bool) : Bool :=
  listBeq ((List.range (segCount s)).flatMap fun r ↦ encodeBoolList (segGet s r)) s &&
    (List.range (segCount s)).all fun r ↦ isWellFormedFormulaBits (segGet s r)

private lemma isCanonicalFormulaListBits_iff {s : List Bool} :
    isCanonicalFormulaListBits s = true ↔
      ∃ L : List (Formula ℕ), s = encodeBoolListList (L.map encodeFormula) := by
  constructor
  · intro h
    simp only [isCanonicalFormulaListBits, Bool.and_eq_true, listBeq_iff, List.all_eq_true,
      List.mem_range, isWellFormedFormulaBits_iff] at h
    rcases h with ⟨hs, hwf⟩
    let L : List (Formula ℕ) :=
      (List.range (segCount s)).map fun r ↦ (decodeFormula (segGet s r)).getD .bot
    refine ⟨L, ?_⟩
    have hmap : L.map encodeFormula = (List.range (segCount s)).map (segGet s) := by
      simp only [L, List.map_map]
      refine List.map_congr_left fun r hr ↦ ?_
      obtain ⟨φ, hφ⟩ := hwf r (List.mem_range.mp hr)
      rw [Function.comp_apply, decodeFormula_eq_some_iff.mpr hφ, Option.getD_some, hφ]
    rw [← hs, encodeBoolListList_def, hmap, List.flatMap_map]
  · rintro ⟨L, rfl⟩
    simp only [isCanonicalFormulaListBits, Bool.and_eq_true, listBeq_iff, List.all_eq_true,
      List.mem_range, segCount_encodeBoolListList, List.length_map]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · have hmap : encodeBoolListList (L.map encodeFormula) =
          (List.range L.length).flatMap fun r ↦
            encodeBoolList ((L.map encodeFormula).getD r []) := by
        induction L with
        | nil => simp
        | cons φ L ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [List.map_cons, encodeBoolListList_cons, List.getD_cons_zero,
            Nat.succ_eq_add_one, List.getD_cons_succ]
          exact congrArg (encodeBoolList (encodeFormula φ) ++ ·) ih
      have hcongr : (List.range L.length).flatMap
          (fun r ↦ encodeBoolList ((L.map encodeFormula).getD r [])) =
          (List.range L.length).flatMap (fun r ↦ encodeBoolList
            (segGet (encodeBoolListList (L.map encodeFormula)) r)) := by
        have aux : ∀ Ls : List ℕ,
            Ls.flatMap (fun r ↦ encodeBoolList ((L.map encodeFormula).getD r [])) =
            Ls.flatMap (fun r ↦ encodeBoolList
              (segGet (encodeBoolListList (L.map encodeFormula)) r)) := fun Ls ↦ by
          induction Ls with
          | nil => rfl
          | cons a as iha =>
            rw [List.flatMap_cons, List.flatMap_cons, segGet_encodeBoolListList, iha]
        exact aux _
      rw [← hcongr, ← hmap]
    · have hget : segGet (encodeBoolListList (L.map encodeFormula)) r = encodeFormula L[r] := by
        simp [segGet_encodeBoolListList, List.getD_eq_getElem?_getD, hr]
      exact isWellFormedFormulaBits_iff.mpr ⟨L[r], hget⟩

private lemma pt_isCanonicalFormulaListBits :
    PT idB encodeBool isCanonicalFormulaListBits := by
  have h1 := ptBeq
    ((ptSegCount (ptId idB)).build_flatMap_bool (ptEncSeg (ptSegGet ptFst ptSnd))) (ptId idB)
  have h2 := (ptSegCount (ptId idB)).forall_lt
    ((ptSegGet ptFst ptSnd).comp computableInPolyTime_isWellFormedFormulaBits)
  exact (h1.and h2).of_eq fun _ ↦ rfl

private def moveFrontSegs (k : ℕ) (s : List Bool) : List Bool :=
  if k < segCount s then
    encodeBoolList (segGet s k) ++
      (List.range (segCount s)).flatMap fun r ↦
        if r == k then [] else encodeBoolList (segGet s r)
  else s

private lemma flatMap_drop_idx (Ls : List (List Bool)) (k : ℕ) (hk : k < Ls.length) :
    (List.range Ls.length).flatMap
        (fun r ↦ if r == k then [] else encodeBoolList (Ls.getD r [])) =
      encodeBoolListList (Ls.take k ++ Ls.drop (k + 1)) := by
  induction Ls generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [beq_self_eq_true, ↓reduceIte, List.nil_append, List.take_zero,
        List.drop_succ_cons, List.drop_zero]
      clear hk ih
      induction xs with
      | nil => simp
      | cons y ys ih' =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [List.getD_cons_succ, List.getD_cons_zero, encodeBoolListList_cons]
        exact congrArg (encodeBoolList y ++ ·) ih'
    | succ k' =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.succ_eq_add_one, List.getD_cons_zero, List.getD_cons_succ,
        List.take_succ_cons, List.drop_succ_cons, List.cons_append, encodeBoolListList_cons]
      split_ifs with h
      · exact absurd (beq_iff_eq.mp h) (by omega)
      · exact congrArg (encodeBoolList x ++ ·) (by simpa using ih k' (by simp at hk; omega))

private lemma moveFrontSegs_encode (k : ℕ) (L : List (Formula ℕ)) :
    moveFrontSegs k (encodeBoolListList (L.map encodeFormula)) =
      encodeBoolListList ((moveFront k L).map encodeFormula) := by
  rw [moveFrontSegs, moveFront_def, segCount_encodeBoolListList, List.length_map]
  split_ifs with hk
  · have hfl : (List.range L.length).flatMap
        (fun r ↦ if r == k then [] else encodeBoolList ((L.map encodeFormula).getD r [])) =
        encodeBoolListList ((L.map encodeFormula).take k ++ (L.map encodeFormula).drop (k + 1)) :=
      by simpa [List.length_map] using flatMap_drop_idx (L.map encodeFormula) k (by simpa using hk)
    simp only [segGet_encodeBoolListList]
    rw [hfl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.getD_some, List.map_cons, List.map_append, List.map_take,
      List.map_drop, encodeBoolListList_cons]
  · rfl

private lemma pt_moveFrontSegs :
    PT (encodeProdList unaryUnit idB) idB (fun p ↦ moveFrontSegs p.1 p.2) := by
  let enc := encodeProdList unaryUnit idB
  let encR := encodeProdList enc unaryUnit
  have hk : PT enc unaryUnit Prod.fst := ptFst
  have hs : PT enc idB Prod.snd := ptSnd
  have hbody : PT encR idB (fun q ↦
      if q.2 == q.1.1 then [] else encodeBoolList (segGet q.1.2 q.2)) :=
    ptIte (ptEq ptSnd (ptFst.comp hk)) (ptK encR idB [])
      (ptEncSeg (ptSegGet (ptFst.comp hs) ptSnd))
  have hfm := (ptSegCount hs).build_flatMap_bool hbody
  exact (ptIte (ptLt hk (ptSegCount hs))
    (ptApp (ptEncSeg (ptSegGet hs hk)) hfm) hs).of_eq fun x ↦ by
    simp only [moveFrontSegs]
    by_cases h : x.1 < segCount x.2 <;> simp [h]

private def dropFirstSeg (s : List Bool) : List Bool :=
  s.drop (2 * (segGet s 0).length + 2)

private lemma dropFirstSeg_encode (φ : Formula ℕ) (L : List (Formula ℕ)) :
    dropFirstSeg (encodeBoolListList ((φ :: L).map encodeFormula)) =
      encodeBoolListList (L.map encodeFormula) := by
  rw [dropFirstSeg, List.map_cons, segGet_encodeBoolListList, List.getD_cons_zero,
    encodeBoolListList_cons, ← length_encodeBoolList (encodeFormula φ), List.drop_left]

private lemma pt_dropFirstSeg : PT idB idB dropFirstSeg :=
  ptDrop (ptId idB)
    (ptAdd (ptMul (ptK idB unaryUnit 2) (ptLen (ptSegGet (ptId idB) (ptK idB unaryUnit 0))))
      (ptK idB unaryUnit 2))

private def checkLK32Nullary (lhs rhs : List Bool) (op : ℕ) (a : List Bool) : Bool :=
  (decide (op = 0) && isWellFormedFormulaBits a &&
    listBeq lhs (encodeBoolList a) && listBeq rhs (encodeBoolList a)) ||
  (decide (op = 1) && listBeq lhs (encodeBoolList botBits) && listBeq rhs []) ||
  (decide (op = 2) && listBeq lhs [] && listBeq rhs (encodeBoolList topBits))

private def checkLK32Struct (lhs rhs lhs1 rhs1 : List Bool) (i p1 op k : ℕ)
    (a : List Bool) : Bool :=
  decide (p1 < i) &&
  ((decide (op = 3) && isWellFormedFormulaBits a &&
      listBeq lhs (encodeBoolList a ++ lhs1) && listBeq rhs rhs1) ||
    (decide (op = 4) && isWellFormedFormulaBits a &&
      listBeq lhs lhs1 && listBeq rhs (encodeBoolList a ++ rhs1)) ||
    (decide (op = 5) && isWellFormedFormulaBits a && decide (1 ≤ segCount lhs) &&
      listBeq (segGet lhs 0) a && listBeq lhs1 (encodeBoolList a ++ lhs) && listBeq rhs rhs1) ||
    (decide (op = 6) && isWellFormedFormulaBits a && decide (1 ≤ segCount rhs) &&
      listBeq (segGet rhs 0) a && listBeq lhs lhs1 && listBeq rhs1 (encodeBoolList a ++ rhs)) ||
    (decide (op = 7) && decide (k < segCount lhs) &&
      listBeq lhs1 (moveFrontSegs k lhs) && listBeq rhs rhs1) ||
    (decide (op = 8) && decide (k < segCount rhs) &&
      listBeq lhs lhs1 && listBeq rhs1 (moveFrontSegs k rhs)) ||
    (decide (op = 9) && decide (k < segCount lhs1) &&
      listBeq lhs (moveFrontSegs k lhs1) && listBeq rhs rhs1) ||
    (decide (op = 10) && decide (k < segCount rhs1) &&
      listBeq lhs lhs1 && listBeq rhs (moveFrontSegs k rhs1)))

private def checkLK32Prop (lhs rhs lhs1 rhs1 lhs2 rhs2 : List Bool) (i p1 p2 op : ℕ)
    (a b : List Bool) : Bool :=
  decide (p1 < i) &&
  ((decide (op = 11) && isWellFormedFormulaBits a &&
      listBeq lhs (encodeBoolList (complBits a) ++ lhs1) &&
      listBeq rhs1 (encodeBoolList a ++ rhs)) ||
    (decide (op = 12) && isWellFormedFormulaBits a &&
      listBeq lhs1 (encodeBoolList a ++ lhs) &&
      listBeq rhs (encodeBoolList (complBits a) ++ rhs1)) ||
    (decide (op = 13) && isWellFormedFormulaBits a && isWellFormedFormulaBits b &&
      decide (1 ≤ segCount lhs) && listBeq (segGet lhs 0) (infBits a b) &&
      listBeq lhs1 (encodeBoolList a ++ encodeBoolList b ++ dropFirstSeg lhs) &&
      listBeq rhs rhs1) ||
    (decide (op = 14) && decide (p2 < i) && isWellFormedFormulaBits a &&
      isWellFormedFormulaBits b && decide (1 ≤ segCount rhs) &&
      listBeq (segGet rhs 0) (infBits a b) && listBeq lhs lhs1 && listBeq lhs lhs2 &&
      listBeq rhs1 (encodeBoolList a ++ dropFirstSeg rhs) &&
      listBeq rhs2 (encodeBoolList b ++ dropFirstSeg rhs)) ||
    (decide (op = 15) && decide (p2 < i) && isWellFormedFormulaBits a &&
      isWellFormedFormulaBits b && decide (1 ≤ segCount lhs) &&
      listBeq (segGet lhs 0) (supBits a b) &&
      listBeq lhs1 (encodeBoolList a ++ dropFirstSeg lhs) &&
      listBeq lhs2 (encodeBoolList b ++ dropFirstSeg lhs) &&
      listBeq rhs rhs1 && listBeq rhs rhs2) ||
    (decide (op = 16) && isWellFormedFormulaBits a && isWellFormedFormulaBits b &&
      decide (1 ≤ segCount rhs) && listBeq (segGet rhs 0) (supBits a b) &&
      listBeq lhs lhs1 &&
      listBeq rhs1 (encodeBoolList a ++ encodeBoolList b ++ dropFirstSeg rhs)))

private def checkLK32Cut (lhs rhs lhs1 rhs1 lhs2 rhs2 : List Bool) (i p1 p2 op : ℕ)
    (a : List Bool) : Bool :=
  decide (op = 17) && decide (p1 < i) && decide (p2 < i) && isDepth32Bits a &&
    decide (1 ≤ segCount rhs1) && listBeq (segGet rhs1 0) a &&
    decide (1 ≤ segCount lhs2) && listBeq (segGet lhs2 0) a &&
    listBeq lhs (lhs1 ++ dropFirstSeg lhs2) &&
    listBeq rhs (dropFirstSeg rhs1 ++ rhs2)

/-- Checks whether line `i` of a line-proof bitstring `π` encodes a valid propositional sequent
and follows from earlier lines `p1, p2 < i` by a nullary, structural, propositional, or
$\mathrm{Depth}_{3/2}$-cut rule. -/
def lk32LineValid (π : List Bool) (i : ℕ) : Bool :=
  let line := segGet π i
  let lhs := segGet line 0; let rhs := segGet line 1
  let op := (segGet line 2).length; let a := segGet line 3; let b := segGet line 4
  let k := (segGet line 5).length; let p1 := (segGet line 6).length
  let p2 := (segGet line 7).length
  let line1 := segGet π p1; let lhs1 := segGet line1 0; let rhs1 := segGet line1 1
  let line2 := segGet π p2; let lhs2 := segGet line2 0; let rhs2 := segGet line2 1
  isCanonicalFormulaListBits lhs && isCanonicalFormulaListBits rhs &&
    (checkLK32Nullary lhs rhs op a || checkLK32Struct lhs rhs lhs1 rhs1 i p1 op k a ||
      checkLK32Prop lhs rhs lhs1 rhs1 lhs2 rhs2 i p1 p2 op a b ||
      checkLK32Cut lhs rhs lhs1 rhs1 lhs2 rhs2 i p1 p2 op a)

/-- Concrete polynomial-time Cook--Reckhow proof verifier for line-based propositional
$\mathrm{LK}$ proofs with cuts restricted to $\mathrm{Depth}_{3/2}$ formulas (`IsDepth32`). -/
def lk32CutVerify (p : List Bool × List Bool) : Bool :=
  let w := p.1; let π := p.2; let N := segCount π
  isWellFormedFormulaBits w && decide (1 ≤ N) &&
    ((List.range N).all fun i ↦ lk32LineValid π i) &&
    listBeq (segGet (segGet π (N - 1)) 0) [] &&
    listBeq (segGet (segGet π (N - 1)) 1) (encodeBoolList w)

/-- Definitional unfolding of `ProofComplexity.lk32CutVerify`. -/
lemma lk32CutVerify_def (w π : List Bool) : lk32CutVerify (w, π) =
    let N := segCount π
    isWellFormedFormulaBits w && decide (1 ≤ N) &&
      ((List.range N).all fun i ↦ lk32LineValid π i) &&
      listBeq (segGet (segGet π (N - 1)) 0) [] &&
      listBeq (segGet (segGet π (N - 1)) 1) (encodeBoolList w) := by rfl

private lemma pt_lk32LineValid :
    PT (encodeProdList idB unaryUnit) encodeBool (fun q ↦ lk32LineValid q.1 q.2) := by
  let enc := encodeProdList idB unaryUnit
  let hπ : PT enc idB Prod.fst := ptFst; let hi : PT enc unaryUnit Prod.snd := ptSnd
  let hline := ptSegGet hπ hi
  let hlhs := ptSegGet hline (ptK enc unaryUnit 0); let hrhs := ptSegGet hline (ptK enc unaryUnit 1)
  let hop := ptLen (ptSegGet hline (ptK enc unaryUnit 2))
  let ha := ptSegGet hline (ptK enc unaryUnit 3); let hb := ptSegGet hline (ptK enc unaryUnit 4)
  let hk := ptLen (ptSegGet hline (ptK enc unaryUnit 5))
  let hp1 := ptLen (ptSegGet hline (ptK enc unaryUnit 6))
  let hp2 := ptLen (ptSegGet hline (ptK enc unaryUnit 7))
  let hline1 := ptSegGet hπ hp1; let hline2 := ptSegGet hπ hp2
  let hlhs1 := ptSegGet hline1 (ptK enc unaryUnit 0)
  let hrhs1 := ptSegGet hline1 (ptK enc unaryUnit 1)
  let hlhs2 := ptSegGet hline2 (ptK enc unaryUnit 0)
  let hrhs2 := ptSegGet hline2 (ptK enc unaryUnit 1)
  let hwfA := ha.comp computableInPolyTime_isWellFormedFormulaBits
  let hwfB := hb.comp computableInPolyTime_isWellFormedFormulaBits
  let hd32A := ha.comp computableInPolyTime_isDepth32Bits
  let hca := ptEncSeg ha; let hcb := ptEncSeg hb
  let hcc := ptEncSeg (ha.comp computableInPolyTime_complBits)
  let hiB := (ha.prodMk hb).comp computableInPolyTime_infBits
  let hsB := (ha.prodMk hb).comp computableInPolyTime_supBits
  let hmfL := (hk.prodMk hlhs).comp pt_moveFrontSegs
  let hmfR := (hk.prodMk hrhs).comp pt_moveFrontSegs
  let hmfL1 := (hk.prodMk hlhs1).comp pt_moveFrontSegs
  let hmfR1 := (hk.prodMk hrhs1).comp pt_moveFrontSegs
  let hdl := hlhs.comp pt_dropFirstSeg; let hdr := hrhs.comp pt_dropFirstSeg
  let hdl2 := hlhs2.comp pt_dropFirstSeg; let hdr1 := hrhs1.comp pt_dropFirstSeg
  let heq n := ptEq hop (ptK enc unaryUnit n)
  let h0 :=
    ((((heq 0 |>.and hwfA).and (ptBeq hlhs hca)).and (ptBeq hrhs hca)).or
      ((heq 1 |>.and (ptBeq hlhs (ptK enc idB (encodeBoolList botBits)))).and
        (ptBeq hrhs (ptK enc idB [])))).or
      ((heq 2 |>.and (ptBeq hlhs (ptK enc idB []))).and
        (ptBeq hrhs (ptK enc idB (encodeBoolList topBits))))
  let s3 := ((heq 3 |>.and hwfA).and (ptBeq hlhs (ptApp hca hlhs1))).and (ptBeq hrhs hrhs1)
  let s4 := ((heq 4 |>.and hwfA).and (ptBeq hlhs hlhs1)).and (ptBeq hrhs (ptApp hca hrhs1))
  let s5 := ((((heq 5 |>.and hwfA).and (ptLe (ptK enc unaryUnit 1) (ptSegCount hlhs))).and
      (ptBeq (ptSegGet hlhs (ptK enc unaryUnit 0)) ha)).and
      (ptBeq hlhs1 (ptApp hca hlhs))).and (ptBeq hrhs hrhs1)
  let s6 := ((((heq 6 |>.and hwfA).and (ptLe (ptK enc unaryUnit 1) (ptSegCount hrhs))).and
      (ptBeq (ptSegGet hrhs (ptK enc unaryUnit 0)) ha)).and
      (ptBeq hlhs hlhs1)).and (ptBeq hrhs1 (ptApp hca hrhs))
  let s7 := ((heq 7 |>.and (ptLt hk (ptSegCount hlhs))).and (ptBeq hlhs1 hmfL)).and
    (ptBeq hrhs hrhs1)
  let s8 := ((heq 8 |>.and (ptLt hk (ptSegCount hrhs))).and (ptBeq hlhs hlhs1)).and
    (ptBeq hrhs1 hmfR)
  let s9 := ((heq 9 |>.and (ptLt hk (ptSegCount hlhs1))).and (ptBeq hlhs hmfL1)).and
    (ptBeq hrhs hrhs1)
  let s10 := ((heq 10 |>.and (ptLt hk (ptSegCount hrhs1))).and (ptBeq hlhs hlhs1)).and
    (ptBeq hrhs hmfR1)
  let hS := (ptLt hp1 hi).and (((((((s3.or s4).or s5).or s6).or s7).or s8).or s9).or s10)
  let p11 := ((heq 11 |>.and hwfA).and (ptBeq hlhs (ptApp hcc hlhs1))).and
    (ptBeq hrhs1 (ptApp hca hrhs))
  let p12 := ((heq 12 |>.and hwfA).and (ptBeq hlhs1 (ptApp hca hlhs))).and
    (ptBeq hrhs (ptApp hcc hrhs1))
  let p13 := (((((heq 13 |>.and hwfA).and hwfB).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hlhs))).and
      (ptBeq (ptSegGet hlhs (ptK enc unaryUnit 0)) hiB)).and
      (ptBeq hlhs1 (ptApp hca (ptApp hcb hdl)))).and (ptBeq hrhs hrhs1)
  let p14 := ((((((((heq 14 |>.and (ptLt hp2 hi)).and hwfA).and hwfB).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hrhs))).and
      (ptBeq (ptSegGet hrhs (ptK enc unaryUnit 0)) hiB)).and
      (ptBeq hlhs hlhs1)).and (ptBeq hlhs hlhs2)).and
      (ptBeq hrhs1 (ptApp hca hdr))).and (ptBeq hrhs2 (ptApp hcb hdr))
  let p15 := ((((((((heq 15 |>.and (ptLt hp2 hi)).and hwfA).and hwfB).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hlhs))).and
      (ptBeq (ptSegGet hlhs (ptK enc unaryUnit 0)) hsB)).and
      (ptBeq hlhs1 (ptApp hca hdl))).and (ptBeq hlhs2 (ptApp hcb hdl))).and
      (ptBeq hrhs hrhs1)).and (ptBeq hrhs hrhs2)
  let p16 := (((((heq 16 |>.and hwfA).and hwfB).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hrhs))).and
      (ptBeq (ptSegGet hrhs (ptK enc unaryUnit 0)) hsB)).and
      (ptBeq hlhs hlhs1)).and (ptBeq hrhs1 (ptApp hca (ptApp hcb hdr)))
  let hP := (ptLt hp1 hi).and (((((p11.or p12).or p13).or p14).or p15).or p16)
  let hC :=
    ((((((((heq 17 |>.and (ptLt hp1 hi)).and (ptLt hp2 hi)).and hd32A).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hrhs1))).and
      (ptBeq (ptSegGet hrhs1 (ptK enc unaryUnit 0)) ha)).and
      (ptLe (ptK enc unaryUnit 1) (ptSegCount hlhs2))).and
      (ptBeq (ptSegGet hlhs2 (ptK enc unaryUnit 0)) ha)).and
      (ptBeq hlhs (ptApp hlhs1 hdl2))).and (ptBeq hrhs (ptApp hdr1 hrhs2))
  exact (((hlhs.comp pt_isCanonicalFormulaListBits).and
    (hrhs.comp pt_isCanonicalFormulaListBits)).and (((h0.or hS).or hP).or hC)).of_eq fun q ↦ by
    simp only [lk32LineValid, checkLK32Nullary, checkLK32Struct, checkLK32Prop, checkLK32Cut,
      Bool.and_assoc, Bool.or_assoc, List.append_assoc, Function.comp_apply]

/-- `lk32CutVerify` is computable in deterministic polynomial time. -/
theorem lk32CutVerify_polyTime :
    ComputableInPolyTime (encodeProdList id id) encodeBool lk32CutVerify := by
  let enc := encodeProdList idB idB
  have hw : PT enc idB Prod.fst := ptFst; have hπ : PT enc idB Prod.snd := ptSnd
  have hN := ptSegCount hπ
  have hlast := ptSegGet hπ (ptSub hN (ptK enc unaryUnit 1))
  exact (((((hw.comp computableInPolyTime_isWellFormedFormulaBits).and
    (ptLe (ptK enc unaryUnit 1) hN)).and
    (hN.forall_lt (((ptFst.comp hπ).prodMk ptSnd).comp pt_lk32LineValid))).and
    (ptBeq (ptSegGet hlast (ptK enc unaryUnit 0)) (ptK enc idB []))).and
    (ptBeq (ptSegGet hlast (ptK enc unaryUnit 1)) (ptEncSeg hw))).of_eq fun x ↦ by
    rw [lk32CutVerify_def]; simp only [Bool.and_assoc, Function.comp_apply]

private lemma encode_formulaList_inj {L₁ L₂ : List (Formula ℕ)}
    (h : encodeBoolListList (L₁.map encodeFormula) = encodeBoolListList (L₂.map encodeFormula)) :
    L₁ = L₂ :=
  List.map_injective_iff.mpr encodeFormula_injective (encodeBoolListList_injective h)

private lemma encode_formulaList_nil :
    encodeBoolListList (([] : List (Formula ℕ)).map encodeFormula) = [] := by simp

private lemma encode_formulaList_singleton (φ : Formula ℕ) :
    encodeBoolListList ([φ].map encodeFormula) = encodeBoolList (encodeFormula φ) := by simp

private lemma encode_formulaList_cons {φ : Formula ℕ} {L : List (Formula ℕ)} :
    encodeBoolList (encodeFormula φ) ++ encodeBoolListList (L.map encodeFormula) =
      encodeBoolListList ((φ :: L).map encodeFormula) := by
  rw [List.map_cons, encodeBoolListList_cons]

private lemma encode_formulaList_append {L₁ L₂ : List (Formula ℕ)} :
    encodeBoolListList (L₁.map encodeFormula) ++ encodeBoolListList (L₂.map encodeFormula) =
      encodeBoolListList ((L₁ ++ L₂).map encodeFormula) := by
  rw [← encodeBoolListList_append, List.map_append]

private lemma seg0_formulaList_pos {L : List (Formula ℕ)}
    (h : 1 ≤ segCount (encodeBoolListList (L.map encodeFormula))) :
    1 ≤ L.length ∧ segGet (encodeBoolListList (L.map encodeFormula)) 0 =
      encodeFormula (L.headD .bot) := by
  rw [segCount_encodeBoolListList, List.length_map] at h
  refine ⟨h, ?_⟩
  cases L with
  | nil => simp at h
  | cons ψ L' => rw [List.map_cons, segGet_encodeBoolListList, List.getD_cons_zero]; rfl

private lemma head_eq_of_seg0 {L : List (Formula ℕ)} {s : List Bool} {φ : Formula ℕ}
    (hs : s = encodeBoolListList (L.map encodeFormula))
    (hcnt : 1 ≤ segCount s) (hhd : segGet s 0 = encodeFormula φ) :
    ∃ L' : List (Formula ℕ), L = φ :: L' := by
  subst hs
  obtain ⟨hlen, hseg⟩ := seg0_formulaList_pos hcnt
  cases L with
  | nil => simp at hlen
  | cons ψ L' =>
    rw [hseg] at hhd
    exact ⟨L', congrArg (· :: L') (encodeFormula_injective hhd)⟩

private lemma line_sequentValid_of_check {π : List Bool}
    (hall : ∀ j < segCount π, lk32LineValid π j = true) :
    ∀ j < segCount π, ∃ Γ Δ : List (Formula ℕ),
      segGet (segGet π j) 0 = encodeBoolListList (Γ.map encodeFormula) ∧
      segGet (segGet π j) 1 = encodeBoolListList (Δ.map encodeFormula) ∧
      SequentValid Γ Δ := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have hline := hall j hj
    dsimp only [lk32LineValid] at hline
    simp only [Bool.and_eq_true, Bool.or_eq_true, isCanonicalFormulaListBits_iff] at hline
    rcases hline with ⟨⟨⟨Γ, hΓ⟩, ⟨Δ, hΔ⟩⟩, hrule⟩
    refine ⟨Γ, Δ, hΓ, hΔ, ?_⟩
    rcases hrule with ((h0 | hS) | hP) | hC
    · dsimp only [checkLK32Nullary] at h0
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, listBeq_iff,
        isWellFormedFormulaBits_iff] at h0
      rcases h0 with (⟨⟨⟨_, ⟨φ, hφ⟩⟩, hL⟩, hR⟩ | ⟨⟨_, hL⟩, hR⟩) | ⟨⟨_, hL⟩, hR⟩
      · rw [hφ] at hL hR
        rw [hΓ, ← encode_formulaList_singleton] at hL; rw [hΔ, ← encode_formulaList_singleton] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact (SeqLKTree.IsDerivFrom.init (seqOk := fun _ ↦ True) (cutOk := fun _ ↦ False)
          (Γ₀ := ∅) trivial).sound (fun _ h ↦ False.elim h)
      · rw [hΓ, botBits_eq, ← encode_formulaList_singleton] at hL
        rw [hΔ, ← encode_formulaList_nil] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact (SeqLKTree.IsDerivFrom.botL (seqOk := fun _ ↦ True) (cutOk := fun _ ↦ False)
          (Γ₀ := ∅) trivial).sound (fun _ h ↦ False.elim h)
      · rw [hΓ, ← encode_formulaList_nil] at hL
        rw [hΔ, topBits_eq, ← encode_formulaList_singleton] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact (SeqLKTree.IsDerivFrom.topR (seqOk := fun _ ↦ True) (cutOk := fun _ ↦ False)
          (Γ₀ := ∅) trivial).sound (fun _ h ↦ False.elim h)
    · dsimp only [checkLK32Struct] at hS
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, listBeq_iff,
        isWellFormedFormulaBits_iff] at hS
      rcases hS with ⟨hp1, hS⟩
      obtain ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, hv₁⟩ := ih _ hp1 (hp1.trans hj)
      rcases hS with ((((((h3 | h4) | h5) | h6) | h7) | h8) | h9) | h10
      · rcases h3 with ⟨⟨⟨_, ⟨φ, hφ⟩⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁, hφ, encode_formulaList_cons] at hL; rw [hΔ, hΔ₁] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦
          sequentValid_iff.mp hv₁ v fun χ hχ ↦ hv χ (List.mem_cons_of_mem _ hχ)
      · rcases h4 with ⟨⟨⟨_, ⟨φ, hφ⟩⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁] at hL; rw [hΔ, hΔ₁, hφ, encode_formulaList_cons] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦
          let ⟨ψ, hψ, he⟩ := sequentValid_iff.mp hv₁ v hv; ⟨ψ, List.mem_cons_of_mem _ hψ, he⟩
      · rcases h5 with ⟨⟨⟨⟨⟨_, ⟨φ, hφ⟩⟩, hcnt⟩, hhd⟩, hL⟩, hR⟩
        rw [hφ] at hhd hL
        obtain ⟨Γ', rfl⟩ := head_eq_of_seg0 hΓ hcnt hhd
        rw [hΓ₁, hΓ, encode_formulaList_cons] at hL; rw [hΔ, hΔ₁] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ sequentValid_iff.mp hv₁ v fun χ hχ ↦
          (List.mem_cons.mp hχ).elim (· ▸ hv _ List.mem_cons_self) (hv χ)
      · rcases h6 with ⟨⟨⟨⟨⟨_, ⟨φ, hφ⟩⟩, hcnt⟩, hhd⟩, hL⟩, hR⟩
        rw [hφ] at hhd hR
        obtain ⟨Δ', rfl⟩ := head_eq_of_seg0 hΔ hcnt hhd
        rw [hΓ, hΓ₁] at hL; rw [hΔ₁, hΔ, encode_formulaList_cons] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ by
          obtain ⟨ψ, hψ, he⟩ := sequentValid_iff.mp hv₁ v hv
          exact (List.mem_cons.mp hψ).elim (fun e ↦ ⟨_, List.mem_cons_self, e ▸ he⟩) (⟨ψ, ·, he⟩)
      · rcases h7 with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        rw [hΓ, moveFrontSegs_encode, hΓ₁] at hL; rw [hΔ, hΔ₁] at hR
        obtain hΓeq := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_moveFront_left_iff.mp (hΓeq ▸ hv₁)
      · rcases h8 with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁] at hL; rw [hΔ, moveFrontSegs_encode, hΔ₁] at hR
        obtain rfl := encode_formulaList_inj hL; obtain hΔeq := encode_formulaList_inj hR
        exact sequentValid_moveFront_right_iff.mp (hΔeq ▸ hv₁)
      · rcases h9 with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁, moveFrontSegs_encode] at hL; rw [hΔ, hΔ₁] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_moveFront_left_iff.mpr hv₁
      · rcases h10 with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁] at hL; rw [hΔ, hΔ₁, moveFrontSegs_encode] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_moveFront_right_iff.mpr hv₁
    · dsimp only [checkLK32Prop] at hP
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, listBeq_iff,
        isWellFormedFormulaBits_iff] at hP
      rcases hP with ⟨hp1, hP⟩
      obtain ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, hv₁⟩ := ih _ hp1 (hp1.trans hj)
      rcases hP with ((((h11 | h12) | h13) | h14) | h15) | h16
      · rcases h11 with ⟨⟨⟨_, ⟨φ, hφ⟩⟩, hL⟩, hR⟩
        rw [hΓ, hΓ₁, hφ, complBits_encodeFormula, encode_formulaList_cons] at hL
        rw [hΔ₁, hΔ, hφ, encode_formulaList_cons] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ by
          have hc := hv _ List.mem_cons_self
          obtain ⟨ψ, hψ, he⟩ :=
            sequentValid_iff.mp hv₁ v fun χ hχ ↦ hv χ (List.mem_cons_of_mem _ hχ)
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · simp [he] at hc
          · exact ⟨ψ, hψ', he⟩
      · rcases h12 with ⟨⟨⟨_, ⟨φ, hφ⟩⟩, hL⟩, hR⟩
        rw [hΓ₁, hΓ, hφ, encode_formulaList_cons] at hL
        rw [hΔ, hΔ₁, hφ, complBits_encodeFormula, encode_formulaList_cons] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ by
          by_cases hf : φ.eval v = true
          · obtain ⟨ψ, hψ, he⟩ :=
              sequentValid_iff.mp hv₁ v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hf) (hv χ)
            exact ⟨ψ, List.mem_cons_of_mem _ hψ, he⟩
          · exact ⟨φ.compl, List.mem_cons_self, by simp [Bool.eq_false_iff.mpr hf]⟩
      · rcases h13 with ⟨⟨⟨⟨⟨⟨_, ⟨φ, hφ⟩⟩, ⟨ψ, hψ⟩⟩, hcnt⟩, hhd⟩, hL⟩, hR⟩
        rw [hφ, hψ, infBits_encodeFormula] at hhd
        obtain ⟨Γ', rfl⟩ := head_eq_of_seg0 hΓ hcnt hhd
        rw [hΓ, dropFirstSeg_encode, hΓ₁, hφ, hψ, List.append_assoc, encode_formulaList_cons,
          encode_formulaList_cons] at hL
        rw [hΔ, hΔ₁] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ by
          have hi := hv _ List.mem_cons_self
          rw [eval_inf] at hi
          have hi12 : φ.eval v = true ∧ ψ.eval v = true := by
            revert hi; cases φ.eval v <;> cases ψ.eval v <;> simp
          exact sequentValid_iff.mp hv₁ v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hi12.1)
            fun h' ↦ (List.mem_cons.mp h').elim (· ▸ hi12.2)
              (fun h'' ↦ hv χ (List.mem_cons_of_mem _ h''))
      · rcases h14 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp2⟩, ⟨φ, hφ⟩⟩, ⟨ψ, hψ⟩⟩, hcnt⟩, hhd⟩,
          hL1⟩, hL2⟩, hR1⟩, hR2⟩
        obtain ⟨Γ₂, Δ₂, hΓ₂, hΔ₂, hv₂⟩ := ih _ hp2 (hp2.trans hj)
        rw [hφ, hψ, infBits_encodeFormula] at hhd
        obtain ⟨Δ', rfl⟩ := head_eq_of_seg0 hΔ hcnt hhd
        rw [hΓ, hΓ₁] at hL1; rw [hΓ, hΓ₂] at hL2
        rw [hΔ₁, hΔ, dropFirstSeg_encode, hφ, encode_formulaList_cons] at hR1
        rw [hΔ₂, hΔ, dropFirstSeg_encode, hψ, encode_formulaList_cons] at hR2
        obtain rfl := encode_formulaList_inj hL1; obtain rfl := encode_formulaList_inj hL2
        obtain rfl := encode_formulaList_inj hR1; obtain rfl := encode_formulaList_inj hR2
        exact sequentValid_iff.mpr fun v hv ↦ by
          obtain ⟨χ₁, hχ₁, he₁⟩ := sequentValid_iff.mp hv₁ v hv
          obtain ⟨χ₂, hχ₂, he₂⟩ := sequentValid_iff.mp hv₂ v hv
          rcases List.mem_cons.mp hχ₁ with rfl | h₁
          · rcases List.mem_cons.mp hχ₂ with rfl | h₂
            · exact ⟨_, List.mem_cons_self, by simp [he₁, he₂]⟩
            · exact ⟨χ₂, List.mem_cons_of_mem _ h₂, he₂⟩
          · exact ⟨χ₁, List.mem_cons_of_mem _ h₁, he₁⟩
      · rcases h15 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp2⟩, ⟨φ, hφ⟩⟩, ⟨ψ, hψ⟩⟩, hcnt⟩, hhd⟩,
          hL1⟩, hL2⟩, hR1⟩, hR2⟩
        obtain ⟨Γ₂, Δ₂, hΓ₂, hΔ₂, hv₂⟩ := ih _ hp2 (hp2.trans hj)
        rw [hφ, hψ, supBits_encodeFormula] at hhd
        obtain ⟨Γ', rfl⟩ := head_eq_of_seg0 hΓ hcnt hhd
        rw [hΓ₁, hΓ, dropFirstSeg_encode, hφ, encode_formulaList_cons] at hL1
        rw [hΓ₂, hΓ, dropFirstSeg_encode, hψ, encode_formulaList_cons] at hL2
        rw [hΔ, hΔ₁] at hR1; rw [hΔ, hΔ₂] at hR2
        obtain rfl := encode_formulaList_inj hL1; obtain rfl := encode_formulaList_inj hL2
        obtain rfl := encode_formulaList_inj hR1; obtain rfl := encode_formulaList_inj hR2
        exact sequentValid_iff.mpr fun v hv ↦ by
          have hs := hv _ List.mem_cons_self
          rcases (by revert hs; simp only [eval_sup]; cases φ.eval v <;> cases ψ.eval v <;>
            simp : φ.eval v = true ∨ ψ.eval v = true) with h1 | h2
          · exact sequentValid_iff.mp hv₁ v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ h1)
              (fun h' ↦ hv χ (List.mem_cons_of_mem _ h'))
          · exact sequentValid_iff.mp hv₂ v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ h2)
              (fun h' ↦ hv χ (List.mem_cons_of_mem _ h'))
      · rcases h16 with ⟨⟨⟨⟨⟨⟨_, ⟨φ, hφ⟩⟩, ⟨ψ, hψ⟩⟩, hcnt⟩, hhd⟩, hL⟩, hR⟩
        rw [hφ, hψ, supBits_encodeFormula] at hhd
        obtain ⟨Δ', rfl⟩ := head_eq_of_seg0 hΔ hcnt hhd
        rw [hΓ, hΓ₁] at hL
        rw [hΔ₁, hΔ, dropFirstSeg_encode, hφ, hψ, List.append_assoc, encode_formulaList_cons,
          encode_formulaList_cons] at hR
        obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
        exact sequentValid_iff.mpr fun v hv ↦ by
          obtain ⟨χ, hχ, he⟩ := sequentValid_iff.mp hv₁ v hv
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact ⟨_, List.mem_cons_self, by simp [he]⟩
          · rcases List.mem_cons.mp hχ' with rfl | hχ''
            · exact ⟨_, List.mem_cons_self, by simp [he]⟩
            · exact ⟨χ, List.mem_cons_of_mem _ hχ'', he⟩
    · dsimp only [checkLK32Cut] at hC
      simp only [Bool.and_eq_true, decide_eq_true_eq, listBeq_iff, isDepth32Bits_iff] at hC
      rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp1⟩, hp2⟩, ⟨φ, hφ, _⟩⟩, hcnt1⟩, hhd1⟩, hcnt2⟩, hhd2⟩, hL⟩, hR⟩
      rw [hφ] at hhd1 hhd2
      obtain ⟨Γ₁, Δ₁, hΓ₁, hΔ₁, hv₁⟩ := ih _ hp1 (hp1.trans hj)
      obtain ⟨Γ₂, Δ₂, hΓ₂, hΔ₂, hv₂⟩ := ih _ hp2 (hp2.trans hj)
      obtain ⟨Δ₁', rfl⟩ := head_eq_of_seg0 hΔ₁ hcnt1 hhd1
      obtain ⟨Γ₂', rfl⟩ := head_eq_of_seg0 hΓ₂ hcnt2 hhd2
      rw [hΓ, hΓ₁, hΓ₂, dropFirstSeg_encode, encode_formulaList_append] at hL
      rw [hΔ, hΔ₁, hΔ₂, dropFirstSeg_encode, encode_formulaList_append] at hR
      obtain rfl := encode_formulaList_inj hL; obtain rfl := encode_formulaList_inj hR
      exact sequentValid_iff.mpr fun v hv ↦ by
        obtain ⟨ψ, hψ, he⟩ :=
          sequentValid_iff.mp hv₁ v fun χ hχ ↦ hv χ (List.mem_append_left _ hχ)
        rcases List.mem_cons.mp hψ with rfl | h₁
        · obtain ⟨χ, hχ, he₂⟩ := sequentValid_iff.mp hv₂ v fun η hη ↦
            (List.mem_cons.mp hη).elim (· ▸ he) (fun h' ↦ hv η (List.mem_append_right _ h'))
          exact ⟨χ, List.mem_append_right _ hχ, he₂⟩
        · exact ⟨ψ, List.mem_append_left _ h₁, he⟩

/-- `lk32CutVerify` only accepts encoded propositional tautologies. -/
theorem lk32CutVerify_sound_raw (w π : List Bool) (h : lk32CutVerify (w, π) = true) :
    ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsTautology := by
  rw [lk32CutVerify_def] at h; dsimp only at h
  simp only [Bool.and_eq_true, isWellFormedFormulaBits_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, listBeq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨φ, rfl⟩, hN⟩, hall⟩, hl⟩, hr⟩
  obtain ⟨Γ, Δ, hΓ, hΔ, hv⟩ := line_sequentValid_of_check hall (segCount π - 1) (by omega)
  rw [hΓ, ← encode_formulaList_nil] at hl
  rw [hΔ, ← encode_formulaList_singleton] at hr
  obtain rfl := encode_formulaList_inj hl; obtain rfl := encode_formulaList_inj hr
  exact ⟨φ, rfl, sequentValid_nil_singleton_iff.mp hv⟩

/-- Encodes a single `lk32CutVerify` proof line from sequents `Γ ⊢ Δ`, opcode `op`, auxiliary
formula bitstrings `a`, `b`, permutation index `k`, and premise line references `p1`, `p2`. -/
def lk32Line (Γ Δ : List (Formula ℕ)) (op : ℕ) (a b : List Bool) (k p1 p2 : ℕ) :
    List Bool :=
  encodeBoolListList
    [encodeBoolListList (Γ.map encodeFormula), encodeBoolListList (Δ.map encodeFormula),
     List.replicate op true, a, b, List.replicate k true,
     List.replicate p1 true, List.replicate p2 true]

/-- Shifts the two premise line indices of an encoded line `L` by `base`. -/
def lk32LineShift (base : ℕ) (L : List Bool) : List Bool :=
  encodeBoolListList
    [segGet L 0, segGet L 1, segGet L 2, segGet L 3, segGet L 4, segGet L 5,
     List.replicate (base + (segGet L 6).length) true,
     List.replicate (base + (segGet L 7).length) true]

/-- Left sequent segment of an encoded proof line `lk32Line`. -/
lemma lk32Line_seg0 (Γ Δ : List (Formula ℕ)) (op : ℕ) (a b : List Bool) (k p1 p2 : ℕ) :
    segGet (lk32Line Γ Δ op a b k p1 p2) 0 = encodeBoolListList (Γ.map encodeFormula) := by
  rw [lk32Line, segGet_encodeBoolListList]; rfl

/-- Right sequent segment of an encoded proof line `lk32Line`. -/
lemma lk32Line_seg1 (Γ Δ : List (Formula ℕ)) (op : ℕ) (a b : List Bool) (k p1 p2 : ℕ) :
    segGet (lk32Line Γ Δ op a b k p1 p2) 1 = encodeBoolListList (Δ.map encodeFormula) := by
  rw [lk32Line, segGet_encodeBoolListList]; rfl

/-- Left sequent segment of a shifted proof line `lk32LineShift`. -/
lemma lk32LineShift_seg0 (base : ℕ) (L : List Bool) :
    segGet (lk32LineShift base L) 0 = segGet L 0 := by
  rw [lk32LineShift, segGet_encodeBoolListList]; rfl

/-- Right sequent segment of a shifted proof line `lk32LineShift`. -/
lemma lk32LineShift_seg1 (base : ℕ) (L : List Bool) :
    segGet (lk32LineShift base L) 1 = segGet L 1 := by
  rw [lk32LineShift, segGet_encodeBoolListList]; rfl

/-- Bit-length upper bound for an encoded proof line `lk32Line` via total sequent bit-sum. -/
theorem length_lk32Line_le (Γ Δ : List (Formula ℕ)) (op : ℕ) (a b : List Bool) (k p1 p2 : ℕ) :
    (lk32Line Γ Δ op a b k p1 p2).length ≤
      8 * ((Γ.map fun χ ↦ (encodeFormula χ).length + 4).sum +
        (Δ.map fun χ ↦ (encodeFormula χ).length + 4).sum) +
      2 * a.length + 2 * b.length + 2 * op + 2 * k + 2 * p1 + 2 * p2 + 16 := by
  have hlen : ∀ L : List (Formula ℕ), (encodeBoolListList (L.map encodeFormula)).length ≤
      2 * (L.map fun χ ↦ (encodeFormula χ).length + 4).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons φ L ih =>
      simp only [List.map_cons, encodeBoolListList_cons, List.length_append, length_encodeBoolList,
        List.sum_cons]; omega
  have h1 := hlen Γ; have h2 := hlen Δ
  simp only [lk32Line, encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
    List.length_append, length_encodeBoolList, List.length_replicate] at h1 h2 ⊢
  omega

/-- Any decoded segment `segGet L i` has bit-length at most `L.length`. -/
theorem length_segGet_le (L : List Bool) (i : ℕ) : (segGet L i).length ≤ L.length := by
  rw [segGet_def]
  have hfm : ∀ Ls : List ℕ,
      (Ls.flatMap fun k ↦ if decide (((List.range k).filter
          fun j ↦ L.getD (2 * j) false).length = i) &&
          !(L.getD (2 * k) false) then [L.getD (2 * k + 1) false] else []).length ≤
        Ls.length := fun Ls ↦ by
    induction Ls with
    | nil => simp
    | cons hd _ ih =>
      rw [List.flatMap_cons, List.length_append]
      have h1 : (if decide (((List.range hd).filter fun j ↦ L.getD (2 * j) false).length = i) &&
          !(L.getD (2 * hd) false) then [L.getD (2 * hd + 1) false] else []).length ≤ 1 := by
        split_ifs <;> simp
      simp only [List.length_cons]; omega
  exact (hfm _).trans (by simp; omega)

/-- Bit-length upper bound for a shifted proof line `lk32LineShift`. -/
theorem length_lk32LineShift_le (base : ℕ) (L : List Bool) :
    (lk32LineShift base L).length ≤ 16 * L.length + 4 * base + 16 := by
  have h0 := length_segGet_le L 0; have h1 := length_segGet_le L 1
  have h2 := length_segGet_le L 2; have h3 := length_segGet_le L 3
  have h4 := length_segGet_le L 4; have h5 := length_segGet_le L 5
  have h6 := length_segGet_le L 6; have h7 := length_segGet_le L 7
  simp only [lk32LineShift, encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
    List.length_append, length_encodeBoolList, List.length_replicate]
  omega

/-- Deconstructs `Proves lk32CutVerify γ π` into line-count, line-validity, and conclusion
conditions. -/
theorem proves_lk32CutVerify_dest {γ : Formula ℕ} {π : List Bool}
    (hp : Proves lk32CutVerify γ π) :
    1 ≤ segCount π ∧ (∀ j < segCount π, lk32LineValid π j = true) ∧
      segGet (segGet π (segCount π - 1)) 0 = [] ∧
      segGet (segGet π (segCount π - 1)) 1 = encodeBoolList (encodeFormula γ) := by
  rw [proves_def, lk32CutVerify_def] at hp; dsimp only at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    listBeq_iff] at hp
  exact ⟨hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

/-- Introduces `Proves lk32CutVerify φ (encodeBoolListList lines)` from line validity and
conclusion checks. -/
theorem proves_lk32CutVerify_of_lines {φ : Formula ℕ} {lines : List (List Bool)}
    (hne : 1 ≤ lines.length)
    (hall : ∀ j < lines.length, lk32LineValid (encodeBoolListList lines) j = true)
    (hl : segGet (segGet (encodeBoolListList lines) (lines.length - 1)) 0 = [] ∧
      segGet (segGet (encodeBoolListList lines) (lines.length - 1)) 1 =
        encodeBoolList (encodeFormula φ)) :
    Proves lk32CutVerify φ (encodeBoolListList lines) := by
  rw [proves_def, lk32CutVerify_def]; dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, listBeq_iff,
    isWellFormedFormulaBits_encodeFormula, true_and, segCount_encodeBoolListList]
  exact ⟨⟨⟨hne, hall⟩, hl.1⟩, hl.2⟩

/-- Line validity is preserved under embedding a subproof `π₀` at offset `base` via
`lk32LineShift`. -/
theorem lk32LineValid_shift_congr {π₀ π : List Bool} {base j : ℕ}
    (hπ₀ : ∀ r < segCount π₀, segGet π (base + r) = lk32LineShift base (segGet π₀ r))
    (hj : j < segCount π₀) (hchk : lk32LineValid π₀ j = true) :
    lk32LineValid π (base + j) = true := by
  have hget : ∀ k, segGet (lk32LineShift base (segGet π₀ j)) k =
      [segGet (segGet π₀ j) 0, segGet (segGet π₀ j) 1, segGet (segGet π₀ j) 2,
       segGet (segGet π₀ j) 3, segGet (segGet π₀ j) 4, segGet (segGet π₀ j) 5,
       List.replicate (base + (segGet (segGet π₀ j) 6).length) true,
       List.replicate (base + (segGet (segGet π₀ j) 7).length) true].getD k [] := fun k ↦ by
    rw [lk32LineShift, segGet_encodeBoolListList]
  have hf : ∀ r < segCount π₀,
      segGet (segGet π (base + r)) 0 = segGet (segGet π₀ r) 0 ∧
      segGet (segGet π (base + r)) 1 = segGet (segGet π₀ r) 1 := fun r hr ↦ by
    rw [hπ₀ r hr]; exact ⟨lk32LineShift_seg0 base _, lk32LineShift_seg1 base _⟩
  dsimp only [lk32LineValid] at hchk ⊢
  rw [hπ₀ j hj, hget 0, hget 1, hget 2, hget 3, hget 4, hget 5, hget 6, hget 7]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate,
    Bool.and_eq_true, Bool.or_eq_true] at hchk ⊢
  refine ⟨hchk.1, ?_⟩
  rcases hchk.2 with ((h0 | hS) | hP) | hC
  · exact Or.inl (Or.inl (Or.inl h0))
  · dsimp only [checkLK32Struct] at hS ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS ⊢
    obtain ⟨hl1, hr1'⟩ := hf _ (hS.1.trans hj); rw [hl1, hr1']
    exact Or.inl (Or.inl (Or.inr ⟨by omega, hS.2⟩))
  · dsimp only [checkLK32Prop] at hP ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hP ⊢
    obtain ⟨hl1, hr1'⟩ := hf _ (hP.1.trans hj); rw [hl1, hr1']
    refine Or.inl (Or.inr ⟨by omega, ?_⟩)
    rcases hP.2 with ((((h11 | h12) | h13) | h14) | h15) | h16
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h11))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h12))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h13)))
    · obtain ⟨hl2, hr2'⟩ := hf _ (h14.1.1.1.1.1.1.1.1.2.trans hj); rw [hl2, hr2']
      exact Or.inl (Or.inl (Or.inr (by simp [h14,
        show base + (segGet (segGet π₀ j) 7).length < base + j by omega])))
    · obtain ⟨hl2, hr2'⟩ := hf _ (h15.1.1.1.1.1.1.1.1.2.trans hj); rw [hl2, hr2']
      exact Or.inl (Or.inr (by simp [h15,
        show base + (segGet (segGet π₀ j) 7).length < base + j by omega]))
    · exact Or.inr h16
  · dsimp only [checkLK32Cut] at hC ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC ⊢
    obtain ⟨hl1, hr1'⟩ := hf _ (hC.1.1.1.1.1.1.1.1.2.trans hj)
    obtain ⟨hl2, hr2'⟩ := hf _ (hC.1.1.1.1.1.1.1.2.trans hj)
    rw [hl1, hr1', hl2, hr2']
    exact Or.inr (by simp [hC, show base + (segGet (segGet π₀ j) 6).length < base + j by omega,
      show base + (segGet (segGet π₀ j) 7).length < base + j by omega])

private lemma lk32Line_canon_rule {π : List Bool} {idx : ℕ}
    {Γ Δ : List (Formula ℕ)} {op : ℕ} {a b : List Bool} {k p1 p2 : ℕ}
    (hidx : segGet π idx = lk32Line Γ Δ op a b k p1 p2)
    (hrule : let lhs := encodeBoolListList (Γ.map encodeFormula)
      let rhs := encodeBoolListList (Δ.map encodeFormula)
      let line1 := segGet π p1; let lhs1 := segGet line1 0; let rhs1 := segGet line1 1
      let line2 := segGet π p2; let lhs2 := segGet line2 0; let rhs2 := segGet line2 1
      checkLK32Nullary lhs rhs op a = true ∨
      checkLK32Struct lhs rhs lhs1 rhs1 idx p1 op k a = true ∨
      checkLK32Prop lhs rhs lhs1 rhs1 lhs2 rhs2 idx p1 p2 op a b = true ∨
      checkLK32Cut lhs rhs lhs1 rhs1 lhs2 rhs2 idx p1 p2 op a = true) :
    lk32LineValid π idx = true := by
  dsimp only [lk32LineValid]
  rw [hidx, lk32Line]
  simp only [segGet_encodeBoolListList, List.getD_cons_zero, List.getD_cons_succ,
    List.length_replicate, Bool.and_eq_true, Bool.or_eq_true, isCanonicalFormulaListBits_iff]
  refine ⟨⟨⟨Γ, rfl⟩, ⟨Δ, rfl⟩⟩, ?_⟩
  rcases hrule with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Line validity for the propositional identity axiom (`init`). -/
theorem lk32LineValid_init {π : List Bool} {idx : ℕ} {φ : Formula ℕ}
    (hidx : segGet π idx = lk32Line [φ] [φ] 0 (encodeFormula φ) [] 0 0 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inl (by simp [checkLK32Nullary]))

/-- Line validity for the $\bot$-left axiom (`botL`). -/
theorem lk32LineValid_botL {π : List Bool} {idx : ℕ}
    (hidx : segGet π idx = lk32Line [.bot] [] 1 [] [] 0 0 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inl (by simp [checkLK32Nullary, botBits_eq]))

/-- Line validity for the $\top$-right axiom (`topR`). -/
theorem lk32LineValid_topR {π : List Bool} {idx : ℕ}
    (hidx : segGet π idx = lk32Line [] [.top] 2 [] [] 0 0 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inl (by simp [checkLK32Nullary, topBits_eq]))

/-- Line validity for left weakening (`weakL`). -/
theorem lk32LineValid_weakL {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line (φ :: Γ) Δ 3 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [-encodeBoolListList_cons, -List.map_cons,
    checkLK32Struct, hp1, hl1, hr1, encode_formulaList_cons])))

/-- Line validity for right weakening (`weakR`). -/
theorem lk32LineValid_weakR {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ (φ :: Δ) 4 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [-encodeBoolListList_cons, -List.map_cons,
    checkLK32Struct, hp1, hl1, hr1, encode_formulaList_cons])))

/-- Line validity for left contraction (`contractL`). -/
theorem lk32LineValid_contractL {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList ((φ :: φ :: Γ).map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line (φ :: Γ) Δ 5 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [-encodeBoolListList_cons, -List.map_cons,
    checkLK32Struct, hp1, hl1, hr1, segCount_encodeBoolListList, segGet_encodeBoolListList,
    encode_formulaList_cons])))

/-- Line validity for right contraction (`contractR`). -/
theorem lk32LineValid_contractR {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((φ :: φ :: Δ).map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ (φ :: Δ) 6 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [-encodeBoolListList_cons, -List.map_cons,
    checkLK32Struct, hp1, hl1, hr1, segCount_encodeBoolListList, segGet_encodeBoolListList,
    encode_formulaList_cons])))

/-- Line validity for left front-extraction (`focusL`). -/
theorem lk32LineValid_focusL {π : List Bool} {idx p1 k : ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hk : k < Γ.length)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList ((moveFront k Γ).map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ Δ 7 [] [] k p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [checkLK32Struct, hp1, hl1, hr1,
    segCount_encodeBoolListList, moveFrontSegs_encode, hk])))

/-- Line validity for right front-extraction (`focusR`). -/
theorem lk32LineValid_focusR {π : List Bool} {idx p1 k : ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hk : k < Δ.length)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((moveFront k Δ).map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ Δ 8 [] [] k p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [checkLK32Struct, hp1, hl1, hr1,
    segCount_encodeBoolListList, moveFrontSegs_encode, hk])))

/-- Line validity for left front-move (`moveFrontL`). -/
theorem lk32LineValid_moveFrontL {π : List Bool} {idx p1 k : ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hk : k < Γ.length)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line (moveFront k Γ) Δ 9 [] [] k p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [checkLK32Struct, hp1, hl1, hr1,
    segCount_encodeBoolListList, moveFrontSegs_encode, hk])))

/-- Line validity for right front-move (`moveFrontR`). -/
theorem lk32LineValid_moveFrontR {π : List Bool} {idx p1 k : ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hk : k < Δ.length)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ (moveFront k Δ) 10 [] [] k p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inl (by simp [checkLK32Struct, hp1, hl1, hr1,
    segCount_encodeBoolListList, moveFrontSegs_encode, hk])))

/-- Line validity for left complementation (`complL`). -/
theorem lk32LineValid_complL {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx) (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((φ :: Δ).map encodeFormula))
    (hidx : segGet π idx = lk32Line (φ.compl :: Γ) Δ 11 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, -encodeFormula_compl, checkLK32Prop, hp1, hl1, hr1, complBits_encodeFormula,
    encode_formulaList_cons]))))

/-- Line validity for right complementation (`complR`). -/
theorem lk32LineValid_complR {π : List Bool} {idx p1 : ℕ} {φ : Formula ℕ} {Γ Δ : List (Formula ℕ)}
    (hp1 : p1 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList ((φ :: Γ).map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx = lk32Line Γ (φ.compl :: Δ) 12 (encodeFormula φ) [] 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, -encodeFormula_compl, checkLK32Prop, hp1, hl1, hr1, complBits_encodeFormula,
    encode_formulaList_cons]))))

/-- Line validity for left conjunction (`infL`). -/
theorem lk32LineValid_infL {π : List Bool} {idx p1 : ℕ} {φ ψ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList ((φ :: ψ :: Γ).map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx =
      lk32Line (φ.inf ψ :: Γ) Δ 13 (encodeFormula φ) (encodeFormula ψ) 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, checkLK32Prop, hp1, hl1, hr1, segCount_encodeBoolListList,
    segGet_encodeBoolListList, infBits_encodeFormula, dropFirstSeg_encode,
    encode_formulaList_cons]))))

/-- Line validity for right conjunction (`infR`). -/
theorem lk32LineValid_infR {π : List Bool} {idx p1 p2 : ℕ} {φ ψ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx) (hp2 : p2 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((φ :: Δ).map encodeFormula))
    (hl2 : segGet (segGet π p2) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr2 : segGet (segGet π p2) 1 = encodeBoolListList ((ψ :: Δ).map encodeFormula))
    (hidx : segGet π idx =
      lk32Line Γ (φ.inf ψ :: Δ) 14 (encodeFormula φ) (encodeFormula ψ) 0 p1 p2) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, checkLK32Prop, hp1, hp2, hl1, hr1, hl2, hr2, segCount_encodeBoolListList,
    segGet_encodeBoolListList, infBits_encodeFormula, dropFirstSeg_encode,
    encode_formulaList_cons]))))

/-- Line validity for left disjunction (`supL`). -/
theorem lk32LineValid_supL {π : List Bool} {idx p1 p2 : ℕ} {φ ψ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx) (hp2 : p2 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList ((φ :: Γ).map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hl2 : segGet (segGet π p2) 0 = encodeBoolListList ((ψ :: Γ).map encodeFormula))
    (hr2 : segGet (segGet π p2) 1 = encodeBoolListList (Δ.map encodeFormula))
    (hidx : segGet π idx =
      lk32Line (φ.sup ψ :: Γ) Δ 15 (encodeFormula φ) (encodeFormula ψ) 0 p1 p2) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, checkLK32Prop, hp1, hp2, hl1, hr1, hl2, hr2, segCount_encodeBoolListList,
    segGet_encodeBoolListList, supBits_encodeFormula, dropFirstSeg_encode,
    encode_formulaList_cons]))))

/-- Line validity for right disjunction (`supR`). -/
theorem lk32LineValid_supR {π : List Bool} {idx p1 : ℕ} {φ ψ : Formula ℕ}
    {Γ Δ : List (Formula ℕ)} (hp1 : p1 < idx)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((φ :: ψ :: Δ).map encodeFormula))
    (hidx : segGet π idx =
      lk32Line Γ (φ.sup ψ :: Δ) 16 (encodeFormula φ) (encodeFormula ψ) 0 p1 0) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inl (by simp [-encodeBoolListList_cons,
    -List.map_cons, checkLK32Prop, hp1, hl1, hr1, segCount_encodeBoolListList,
    segGet_encodeBoolListList, supBits_encodeFormula, dropFirstSeg_encode,
    encode_formulaList_cons]))))

/-- Line validity for multiplicative cut on a $\mathrm{Depth}_{3/2}$ formula (`cut`). -/
theorem lk32LineValid_cut {π : List Bool} {idx p1 p2 : ℕ} {φ : Formula ℕ}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula ℕ)} (hp1 : p1 < idx) (hp2 : p2 < idx) (hcut : φ.IsDepth32)
    (hl1 : segGet (segGet π p1) 0 = encodeBoolListList (Γ₁.map encodeFormula))
    (hr1 : segGet (segGet π p1) 1 = encodeBoolListList ((φ :: Δ₁).map encodeFormula))
    (hl2 : segGet (segGet π p2) 0 = encodeBoolListList ((φ :: Γ₂).map encodeFormula))
    (hr2 : segGet (segGet π p2) 1 = encodeBoolListList (Δ₂.map encodeFormula))
    (hidx : segGet π idx =
      lk32Line (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) 17 (encodeFormula φ) [] 0 p1 p2) :
    lk32LineValid π idx = true :=
  lk32Line_canon_rule hidx (Or.inr (Or.inr (Or.inr (by simp [-encodeBoolListList_cons,
    -List.map_cons, checkLK32Cut, hp1, hp2, hl1, hr1, hl2, hr2, segCount_encodeBoolListList,
    segGet_encodeBoolListList, isDepth32Bits_iff.mpr ⟨φ, rfl, hcut⟩, dropFirstSeg_encode]))))

end ProofComplexity
