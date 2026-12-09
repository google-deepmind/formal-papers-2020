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

public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.SequentVerifier

/-!
# $\mathrm{LK}_{3/2}$ Derivation Compilation and Cook--Reckhow Completeness

Compiles any `SeqLKTree ℕ` derivation tree with $\mathrm{Depth}_{3/2}$ cuts and `lk32CutVerify`
premise proofs into a flat polynomial-size `lk32CutVerify` line proof, establishing
`ProofComplexity.containsLK32_lk32CutVerify`,
`ProofComplexity.instIsPropProofVerifierLk32CutVerify`, and the concrete non-vacuity witness
`ProofComplexity.exists_lk32CutVerify_witness`.

## Main declarations

- `ProofComplexity.containsLK32_lk32CutVerify`: quadratic simulation of `SeqLKTree.IsCut32DerivFrom`
  by `lk32CutVerify`.
- `ProofComplexity.instIsPropProofVerifierLk32CutVerify`: `IsPropProofVerifier lk32CutVerify`
  instance.
- `ProofComplexity.exists_lk32CutVerify_witness`: concrete non-vacuity witness accepting
  `x₀ ∨ ¬x₀` and rejecting `x₀`.
-/

public section

namespace ProofComplexity

open BooleanCircuit BooleanCircuit.Formula Computability

private structure CompiledBlock where
  lhs : List (Formula ℕ)
  rhs : List (Formula ℕ)
  lines : List (List Bool)

private def compileUnary (base : ℕ) (c : CompiledBlock) (op : ℕ) (a b : List Bool) (k : ℕ)
    (mk : List (Formula ℕ) → List (Formula ℕ) → List (Formula ℕ) × List (Formula ℕ)) :
    CompiledBlock :=
  let res := mk c.lhs c.rhs
  ⟨res.1, res.2, c.lines ++ [lk32Line res.1 res.2 op a b k (base + c.lines.length - 1) 0]⟩

private def compileBinary (base : ℕ) (c₁ c₂ : CompiledBlock) (op : ℕ) (a b : List Bool) (k : ℕ)
    (mk : CompiledBlock → CompiledBlock → List (Formula ℕ) × List (Formula ℕ)) :
    CompiledBlock :=
  let res := mk c₁ c₂
  let p1 := base + c₁.lines.length - 1
  let p2 := base + c₁.lines.length + c₂.lines.length - 1
  ⟨res.1, res.2, c₁.lines ++ c₂.lines ++ [lk32Line res.1 res.2 op a b k p1 p2]⟩

private def unMoveFront (k : ℕ) : List (Formula ℕ) → List (Formula ℕ)
  | [] => []
  | x :: rest => rest.take k ++ x :: rest.drop k

private lemma unMoveFront_moveFront {k : ℕ} {L : List (Formula ℕ)} (hk : k < L.length) :
    unMoveFront k (moveFront k L) = L := by
  rw [moveFront_def, dite_eq_left_of_eq_true (eq_true hk), unMoveFront]
  have htake : (L.take k ++ L.drop (k + 1)).take k = L.take k := by
    rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp)]
  have hdrop : (L.take k ++ L.drop (k + 1)).drop k = L.drop (k + 1) := by
    rw [List.drop_append_of_le_length (by simp; omega)]; simp
  rw [htake, hdrop, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

private def compileLK32Node (P : Formula ℕ → List Bool) (base : ℕ) :
    SeqLKTree ℕ → CompiledBlock
  | .premise φ =>
    let M := segCount (P φ)
    ⟨[], [φ], (List.range M).map fun i ↦ lk32LineShift base (segGet (P φ) i)⟩
  | .init φ => ⟨[φ], [φ], [lk32Line [φ] [φ] 0 (encodeFormula φ) [] 0 0 0]⟩
  | .botL => ⟨[.bot], [], [lk32Line [.bot] [] 1 [] [] 0 0 0]⟩
  | .topR => ⟨[], [.top], [lk32Line [] [.top] 2 [] [] 0 0 0]⟩
  | .weakL φ t =>
    compileUnary base (compileLK32Node P base t) 3 (encodeFormula φ) [] 0 fun Γ Δ ↦ (φ :: Γ, Δ)
  | .weakR φ t =>
    compileUnary base (compileLK32Node P base t) 4 (encodeFormula φ) [] 0 fun Γ Δ ↦ (Γ, φ :: Δ)
  | .contractL t =>
    let c := compileLK32Node P base t
    compileUnary base c 5 (encodeFormula (c.lhs.headD .bot)) [] 0 fun Γ Δ ↦ (Γ.tail, Δ)
  | .contractR t =>
    let c := compileLK32Node P base t
    compileUnary base c 6 (encodeFormula (c.rhs.headD .bot)) [] 0 fun Γ Δ ↦ (Γ, Δ.tail)
  | .focusL k t => compileUnary base (compileLK32Node P base t) 7 [] [] k fun Γ Δ ↦
    (unMoveFront k Γ, Δ)
  | .focusR k t => compileUnary base (compileLK32Node P base t) 8 [] [] k fun Γ Δ ↦
    (Γ, unMoveFront k Δ)
  | .moveFrontL k t => compileUnary base (compileLK32Node P base t) 9 [] [] k fun Γ Δ ↦
    (moveFront k Γ, Δ)
  | .moveFrontR k t => compileUnary base (compileLK32Node P base t) 10 [] [] k fun Γ Δ ↦
    (Γ, moveFront k Δ)
  | .complL t =>
    let c := compileLK32Node P base t
    let φ := c.rhs.headD .bot
    compileUnary base c 11 (encodeFormula φ) [] 0 fun Γ Δ ↦ (φ.compl :: Γ, Δ.tail)
  | .complR t =>
    let c := compileLK32Node P base t
    let φ := c.lhs.headD .bot
    compileUnary base c 12 (encodeFormula φ) [] 0 fun Γ Δ ↦ (Γ.tail, φ.compl :: Δ)
  | .infL t =>
    let c := compileLK32Node P base t
    let φ := c.lhs.headD .bot; let ψ := c.lhs.tail.headD .bot
    compileUnary base c 13 (encodeFormula φ) (encodeFormula ψ) 0 fun Γ Δ ↦
      ((φ.inf ψ) :: Γ.tail.tail, Δ)
  | .infR t₁ t₂ =>
    let c₁ := compileLK32Node P base t₁
    let c₂ := compileLK32Node P (base + c₁.lines.length) t₂
    compileBinary base c₁ c₂ 14 (encodeFormula (c₁.rhs.headD .bot))
      (encodeFormula (c₂.rhs.headD .bot)) 0 fun a b ↦
      (a.lhs, ((a.rhs.headD .bot).inf (b.rhs.headD .bot)) :: a.rhs.tail)
  | .supL t₁ t₂ =>
    let c₁ := compileLK32Node P base t₁
    let c₂ := compileLK32Node P (base + c₁.lines.length) t₂
    compileBinary base c₁ c₂ 15 (encodeFormula (c₁.lhs.headD .bot))
      (encodeFormula (c₂.lhs.headD .bot)) 0 fun a b ↦
      (((a.lhs.headD .bot).sup (b.lhs.headD .bot)) :: a.lhs.tail, a.rhs)
  | .supR t =>
    let c := compileLK32Node P base t
    let φ := c.rhs.headD .bot; let ψ := c.rhs.tail.headD .bot
    compileUnary base c 16 (encodeFormula φ) (encodeFormula ψ) 0 fun Γ Δ ↦
      (Γ, (φ.sup ψ) :: Δ.tail.tail)
  | .cut φ t₁ t₂ =>
    let c₁ := compileLK32Node P base t₁
    let c₂ := compileLK32Node P (base + c₁.lines.length) t₂
    compileBinary base c₁ c₂ 17 (encodeFormula φ) [] 0 fun a b ↦
      (a.lhs ++ b.lhs.tail, a.rhs.tail ++ b.rhs)

private lemma segCount_le_length (L : List Bool) : segCount L ≤ L.length := by
  rw [segCount_def]; exact (List.length_filter_le _ _).trans (by simp; omega)

private lemma compileLK32Node_eq {Γ₀ : Set (Formula ℕ)} {P : Formula ℕ → List Bool}
    (hP : ∀ γ ∈ Γ₀, Proves lk32CutVerify γ (P γ))
    {t : SeqLKTree ℕ} {Γ Δ : List (Formula ℕ)}
    (hd : t.IsDerivFrom Γ₀ IsDepth32 (fun _ ↦ True) Γ Δ) (base : ℕ) :
    let c := compileLK32Node P base t
    c.lhs = Γ ∧ c.rhs = Δ ∧ 1 ≤ c.lines.length ∧
      c.lines.length ≤ t.nodeCount + (t.premises.map fun γ ↦ (P γ).length).sum := by
  induction hd generalizing base with
  | @premise φ hγ _ =>
    obtain ⟨hN, _, _, _⟩ := proves_lk32CutVerify_dest (hP φ hγ)
    refine ⟨rfl, rfl, by simp [compileLK32Node, hN], ?_⟩
    simp only [compileLK32Node, List.length_map, List.length_range, SeqLKTree.nodeCount_premise,
      SeqLKTree.premises_premise, List.map_singleton, List.sum_singleton]
    exact (segCount_le_length _).trans (by omega)
  | init _ | botL _ | topR _ => simp [compileLK32Node]
  | weakL _ _ ih | weakR _ _ ih | moveFrontL _ _ ih | moveFrontR _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih base
    simp only [compileLK32Node, compileUnary, List.length_append, List.length_cons, List.length_nil,
      SeqLKTree.nodeCount_weakL, SeqLKTree.nodeCount_weakR, SeqLKTree.nodeCount_moveFrontL,
      SeqLKTree.nodeCount_moveFrontR, SeqLKTree.premises_weakL, SeqLKTree.premises_weakR,
      SeqLKTree.premises_moveFrontL, SeqLKTree.premises_moveFrontR]
    exact ⟨by simp [h1], by simp [h2], by omega, by omega⟩
  | contractL _ ih | contractR _ ih | complL _ _ ih | complR _ _ ih | infL _ _ ih
  | supR _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih base
    simp only [compileLK32Node, compileUnary, List.length_append, List.length_cons, List.length_nil,
      SeqLKTree.nodeCount_contractL, SeqLKTree.nodeCount_contractR, SeqLKTree.nodeCount_complL,
      SeqLKTree.nodeCount_complR, SeqLKTree.nodeCount_infL, SeqLKTree.nodeCount_supR,
      SeqLKTree.premises_contractL, SeqLKTree.premises_contractR, SeqLKTree.premises_complL,
      SeqLKTree.premises_complR, SeqLKTree.premises_infL, SeqLKTree.premises_supR]
    exact ⟨by simp [h1, h2], by simp [h1, h2], by omega, by omega⟩
  | focusL hk _ ih | focusR hk _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih base
    simp only [compileLK32Node, compileUnary, List.length_append, List.length_cons, List.length_nil,
      SeqLKTree.nodeCount_focusL, SeqLKTree.nodeCount_focusR, SeqLKTree.premises_focusL,
      SeqLKTree.premises_focusR]
    exact ⟨by simp [h1, unMoveFront_moveFront hk], by simp [h2, unMoveFront_moveFront hk],
      by omega, by omega⟩
  | @infR φ ψ t₁ t₂ Γ₁ Δ₁ _ _ _ ih₁ ih₂ =>
    obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := ih₁ base
    obtain ⟨h1₂, h2₂, h3₂, h4₂⟩ := ih₂ (base + (compileLK32Node P base t₁).lines.length)
    simp only [compileLK32Node, compileBinary, List.length_append, List.length_cons,
      List.length_nil, SeqLKTree.nodeCount_infR, SeqLKTree.premises_infR, List.map_append,
      List.sum_append]
    exact ⟨by simp [h1₁], by simp [h2₁, h2₂], by omega, by omega⟩
  | @supL φ ψ t₁ t₂ Γ₁ Δ₁ _ _ _ ih₁ ih₂ =>
    obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := ih₁ base
    obtain ⟨h1₂, h2₂, h3₂, h4₂⟩ := ih₂ (base + (compileLK32Node P base t₁).lines.length)
    simp only [compileLK32Node, compileBinary, List.length_append, List.length_cons,
      List.length_nil, SeqLKTree.nodeCount_supL, SeqLKTree.premises_supL, List.map_append,
      List.sum_append]
    exact ⟨by simp [h1₁, h1₂], by simp [h2₁], by omega, by omega⟩
  | @cut φ t₁ t₂ Γ₁ Γ₂ Δ₁ Δ₂ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨h1₁, h2₁, h3₁, h4₁⟩ := ih₁ base
    obtain ⟨h1₂, h2₂, h3₂, h4₂⟩ := ih₂ (base + (compileLK32Node P base t₁).lines.length)
    simp only [compileLK32Node, compileBinary, List.length_append, List.length_cons,
      List.length_nil, SeqLKTree.nodeCount_cut, SeqLKTree.premises_cut, List.map_append,
      List.sum_append]
    exact ⟨by simp [h1₁, h1₂], by simp [h2₁, h2₂], by omega, by omega⟩

private lemma segGet_wrap_eq {pre mid suf : List (List Bool)} {j : ℕ} (hj : j < mid.length) :
    segGet (encodeBoolListList (pre ++ mid ++ suf)) (pre.length + j) = mid[j] := by
  rw [segGet_encodeBoolListList, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]

private lemma compileUnary_valid {pre suf cLines : List (List Bool)}
    {Γ₁ Δ₁ Γ' Δ' : List (Formula ℕ)} (op : ℕ) (a b : List Bool) (k : ℕ) (hc : 1 ≤ cLines.length)
    (ih : ∀ suf' : List (List Bool),
      let π' := encodeBoolListList (pre ++ cLines ++ suf')
      (segGet (segGet π' (pre.length + cLines.length - 1)) 0 =
          encodeBoolListList (Γ₁.map encodeFormula) ∧
        segGet (segGet π' (pre.length + cLines.length - 1)) 1 =
          encodeBoolListList (Δ₁.map encodeFormula)) ∧
      (∀ j < cLines.length, lk32LineValid π' (pre.length + j) = true))
    (hchk : let p1 := pre.length + cLines.length - 1
      let idx := pre.length + cLines.length
      let lastL := lk32Line Γ' Δ' op a b k p1 0
      let π := encodeBoolListList (pre ++ (cLines ++ [lastL]) ++ suf)
      p1 < idx →
      segGet (segGet π p1) 0 = encodeBoolListList (Γ₁.map encodeFormula) →
      segGet (segGet π p1) 1 = encodeBoolListList (Δ₁.map encodeFormula) →
      segGet π idx = lastL →
      lk32LineValid π idx = true) :
    let lastL := lk32Line Γ' Δ' op a b k (pre.length + cLines.length - 1) 0
    let π := encodeBoolListList (pre ++ (cLines ++ [lastL]) ++ suf)
    (segGet (segGet π (pre.length + (cLines ++ [lastL]).length - 1)) 0 =
        encodeBoolListList (Γ'.map encodeFormula) ∧
      segGet (segGet π (pre.length + (cLines ++ [lastL]).length - 1)) 1 =
        encodeBoolListList (Δ'.map encodeFormula)) ∧
    (∀ j < (cLines ++ [lastL]).length, lk32LineValid π (pre.length + j) = true) := by
  let lastL := lk32Line Γ' Δ' op a b k (pre.length + cLines.length - 1) 0
  have hsub := ih ([lastL] ++ suf)
  rw [show pre ++ cLines ++ ([lastL] ++ suf) = pre ++ (cLines ++ [lastL]) ++ suf by
    simp [List.append_assoc]] at hsub
  have hlast : segGet (encodeBoolListList (pre ++ (cLines ++ [lastL]) ++ suf))
      (pre.length + cLines.length) = lastL := by
    simpa [List.length_append] using segGet_wrap_eq (pre := pre) (mid := cLines ++ [lastL])
      (suf := suf) (j := cLines.length) (by simp)
  have hidx : pre.length + (cLines ++ [lastL]).length - 1 = pre.length + cLines.length := by simp
  refine ⟨⟨by rw [hidx, hlast, lk32Line_seg0], by rw [hidx, hlast, lk32Line_seg1]⟩, fun j hj ↦ ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < cLines.length + 1) with hj1 | rfl
  · exact hsub.2 j hj1
  · exact hchk (by omega) hsub.1.1 hsub.1.2 hlast

private lemma compileBinary_valid {pre suf c1Lines c2Lines : List (List Bool)}
    {Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' : List (Formula ℕ)} (op : ℕ) (a b : List Bool) (k : ℕ)
    (hc1 : 1 ≤ c1Lines.length) (hc2 : 1 ≤ c2Lines.length)
    (ih1 : ∀ suf' : List (List Bool),
      let π' := encodeBoolListList (pre ++ c1Lines ++ suf')
      (segGet (segGet π' (pre.length + c1Lines.length - 1)) 0 =
          encodeBoolListList (Γ₁.map encodeFormula) ∧
        segGet (segGet π' (pre.length + c1Lines.length - 1)) 1 =
          encodeBoolListList (Δ₁.map encodeFormula)) ∧
      (∀ j < c1Lines.length, lk32LineValid π' (pre.length + j) = true))
    (ih2 : ∀ suf' : List (List Bool),
      let π' := encodeBoolListList ((pre ++ c1Lines) ++ c2Lines ++ suf')
      (segGet (segGet π' ((pre ++ c1Lines).length + c2Lines.length - 1)) 0 =
          encodeBoolListList (Γ₂.map encodeFormula) ∧
        segGet (segGet π' ((pre ++ c1Lines).length + c2Lines.length - 1)) 1 =
          encodeBoolListList (Δ₂.map encodeFormula)) ∧
      (∀ j < c2Lines.length, lk32LineValid π' ((pre ++ c1Lines).length + j) = true))
    (hchk : let p1 := pre.length + c1Lines.length - 1
      let p2 := pre.length + c1Lines.length + c2Lines.length - 1
      let idx := pre.length + c1Lines.length + c2Lines.length
      let lastL := lk32Line Γ' Δ' op a b k p1 p2
      let π := encodeBoolListList (pre ++ (c1Lines ++ c2Lines ++ [lastL]) ++ suf)
      p1 < idx → p2 < idx →
      segGet (segGet π p1) 0 = encodeBoolListList (Γ₁.map encodeFormula) →
      segGet (segGet π p1) 1 = encodeBoolListList (Δ₁.map encodeFormula) →
      segGet (segGet π p2) 0 = encodeBoolListList (Γ₂.map encodeFormula) →
      segGet (segGet π p2) 1 = encodeBoolListList (Δ₂.map encodeFormula) →
      segGet π idx = lastL →
      lk32LineValid π idx = true) :
    let lastL := lk32Line Γ' Δ' op a b k (pre.length + c1Lines.length - 1)
      (pre.length + c1Lines.length + c2Lines.length - 1)
    let π := encodeBoolListList (pre ++ (c1Lines ++ c2Lines ++ [lastL]) ++ suf)
    (segGet (segGet π (pre.length + (c1Lines ++ c2Lines ++ [lastL]).length - 1)) 0 =
        encodeBoolListList (Γ'.map encodeFormula) ∧
      segGet (segGet π (pre.length + (c1Lines ++ c2Lines ++ [lastL]).length - 1)) 1 =
        encodeBoolListList (Δ'.map encodeFormula)) ∧
    (∀ j < (c1Lines ++ c2Lines ++ [lastL]).length, lk32LineValid π (pre.length + j) = true) := by
  let p1 := pre.length + c1Lines.length - 1
  let p2 := pre.length + c1Lines.length + c2Lines.length - 1
  let lastL := lk32Line Γ' Δ' op a b k p1 p2
  have hsub₁ := ih1 (c2Lines ++ [lastL] ++ suf)
  rw [show pre ++ c1Lines ++ (c2Lines ++ [lastL] ++ suf) =
      pre ++ (c1Lines ++ c2Lines ++ [lastL]) ++ suf by simp [List.append_assoc]] at hsub₁
  have hsub₂ := ih2 ([lastL] ++ suf)
  rw [List.length_append, show (pre ++ c1Lines) ++ c2Lines ++ ([lastL] ++ suf) =
      pre ++ (c1Lines ++ c2Lines ++ [lastL]) ++ suf by simp [List.append_assoc]] at hsub₂
  have hlast : segGet (encodeBoolListList (pre ++ (c1Lines ++ c2Lines ++ [lastL]) ++ suf))
      (pre.length + c1Lines.length + c2Lines.length) = lastL := by
    simpa [List.length_append, Nat.add_assoc] using segGet_wrap_eq (pre := pre)
      (mid := c1Lines ++ c2Lines ++ [lastL]) (suf := suf)
      (j := c1Lines.length + c2Lines.length) (by simp)
  have hidx : pre.length + (c1Lines ++ c2Lines ++ [lastL]).length - 1 =
      pre.length + c1Lines.length + c2Lines.length := by simp; omega
  refine ⟨⟨by rw [hidx, hlast, lk32Line_seg0], by rw [hidx, hlast, lk32Line_seg1]⟩, fun j hj ↦ ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rcases lt_trichotomy j c1Lines.length with hj1 | hj1 | hj1
  · exact hsub₁.2 j hj1
  · subst hj1; simpa [lastL, p1, p2, Nat.add_assoc] using hsub₂.2 0 hc2
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < c1Lines.length + c2Lines.length + 1)
      with hj2 | rfl
    · simpa [lastL, p1, p2, Nat.add_assoc, show pre.length + c1Lines.length + (j - c1Lines.length) =
        pre.length + j by omega] using hsub₂.2 (j - c1Lines.length) (by omega)
    · rw [show pre.length + (c1Lines.length + c2Lines.length) =
        pre.length + c1Lines.length + c2Lines.length by omega]
      exact hchk (by omega) (by omega) hsub₁.1.1 hsub₁.1.2 hsub₂.1.1 hsub₂.1.2 hlast

private lemma compileLK32Node_valid {Γ₀ : Set (Formula ℕ)} {P : Formula ℕ → List Bool}
    (hP : ∀ γ ∈ Γ₀, Proves lk32CutVerify γ (P γ))
    {t : SeqLKTree ℕ} {Γ Δ : List (Formula ℕ)}
    (hd : t.IsDerivFrom Γ₀ IsDepth32 (fun _ ↦ True) Γ Δ) :
    ∀ (pre suf : List (List Bool)),
      let c := compileLK32Node P pre.length t
      let π := encodeBoolListList (pre ++ c.lines ++ suf)
      (segGet (segGet π (pre.length + c.lines.length - 1)) 0 =
          encodeBoolListList (Γ.map encodeFormula) ∧
        segGet (segGet π (pre.length + c.lines.length - 1)) 1 =
          encodeBoolListList (Δ.map encodeFormula)) ∧
      (∀ j < c.lines.length, lk32LineValid π (pre.length + j) = true) := by
  induction hd with
  | @premise φ hγ _ =>
    intro pre suf
    obtain ⟨hN, hall, hl, hr⟩ := proves_lk32CutVerify_dest (hP φ hγ)
    dsimp only [compileLK32Node]
    set M := segCount (P φ)
    set lines := (List.range M).map fun i ↦ lk32LineShift pre.length (segGet (P φ) i)
    set π := encodeBoolListList (pre ++ lines ++ suf)
    have hseg : ∀ r < M, segGet π (pre.length + r) = lk32LineShift pre.length (segGet (P φ) r) :=
      fun r hrM ↦ by rw [segGet_wrap_eq (by simp [lines, hrM])]; simp [lines]
    have hjM : M - 1 < M := by omega
    have hidx : pre.length + lines.length - 1 = pre.length + (M - 1) := by simp [lines]; omega
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · rw [hidx, hseg _ hjM, lk32LineShift_seg0, hl]; simp
    · rw [hidx, hseg _ hjM, lk32LineShift_seg1, hr]; simp
    · have hj' : j < M := by simpa [lines] using hj
      exact lk32LineValid_shift_congr hseg hj' (hall j hj')
  | @init φ _ =>
    intro pre suf
    dsimp only [compileLK32Node]
    have h0 : segGet (encodeBoolListList
        (pre ++ [lk32Line [φ] [φ] 0 (encodeFormula φ) [] 0 0 0] ++ suf)) pre.length =
        lk32Line [φ] [φ] 0 (encodeFormula φ) [] 0 0 0 := by
      simpa using segGet_wrap_eq (pre := pre)
        (mid := [lk32Line [φ] [φ] 0 (encodeFormula φ) [] 0 0 0]) (suf := suf) (j := 0) (by simp)
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg0]
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg1]
    · obtain rfl : j = 0 := by simp at hj; omega
      exact lk32LineValid_init h0
  | botL _ =>
    intro pre suf
    dsimp only [compileLK32Node]
    have h0 : segGet (encodeBoolListList
        (pre ++ [lk32Line [.bot] [] 1 [] [] 0 0 0] ++ suf)) pre.length =
        lk32Line [.bot] [] 1 [] [] 0 0 0 := by
      simpa using segGet_wrap_eq (pre := pre) (mid := [lk32Line [.bot] [] 1 [] [] 0 0 0])
        (suf := suf) (j := 0) (by simp)
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg0]
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg1]
    · obtain rfl : j = 0 := by simp at hj; omega
      exact lk32LineValid_botL h0
  | topR _ =>
    intro pre suf
    dsimp only [compileLK32Node]
    have h0 : segGet (encodeBoolListList
        (pre ++ [lk32Line [] [.top] 2 [] [] 0 0 0] ++ suf)) pre.length =
        lk32Line [] [.top] 2 [] [] 0 0 0 := by
      simpa using segGet_wrap_eq (pre := pre) (mid := [lk32Line [] [.top] 2 [] [] 0 0 0])
        (suf := suf) (j := 0) (by simp)
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg0]
    · simp only [List.length_singleton, Nat.add_sub_cancel]; rw [h0, lk32Line_seg1]
    · obtain rfl : j = 0 := by simp at hj; omega
      exact lk32LineValid_topR h0
  | @weakL φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2]
    exact compileUnary_valid 3 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_weakL hp1 hl1 hr1 hlast
  | @weakR φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2]
    exact compileUnary_valid 4 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_weakR hp1 hl1 hr1 hlast
  | @contractL φ t₁ Γ₁ Δ₁ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 5 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_contractL hp1 hl1 hr1 hlast
  | @contractR φ t₁ Γ₁ Δ₁ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 6 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_contractR hp1 hl1 hr1 hlast
  | @focusL k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, unMoveFront_moveFront hk]
    exact compileUnary_valid 7 [] [] k h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_focusL hp1 hk hl1 hr1 hlast
  | @focusR k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, unMoveFront_moveFront hk]
    exact compileUnary_valid 8 [] [] k h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_focusR hp1 hk hl1 hr1 hlast
  | @moveFrontL k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2]
    exact compileUnary_valid 9 [] [] k h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_moveFrontL hp1 hk hl1 hr1 hlast
  | @moveFrontR k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2]
    exact compileUnary_valid 10 [] [] k h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_moveFrontR hp1 hk hl1 hr1 hlast
  | @complL φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 11 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_complL hp1 hl1 hr1 hlast
  | @complR φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 12 (encodeFormula φ) [] 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_complR hp1 hl1 hr1 hlast
  | @infL φ ψ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 13 (encodeFormula φ) (encodeFormula ψ) 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_infL hp1 hl1 hr1 hlast
  | @infR φ ψ t₁ t₂ Γ₁ Δ₁ _ hd₁ hd₂ ih₁ ih₂ =>
    intro pre suf
    obtain ⟨h1₁, h2₁, h3₁, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    obtain ⟨_, h2₂, h3₂, _⟩ := compileLK32Node_eq hP hd₂
      (pre.length + (compileLK32Node P pre.length t₁).lines.length)
    simp only [compileLK32Node, compileBinary, h1₁, h2₁, h2₂, List.headD_cons, List.tail_cons]
    exact compileBinary_valid 14 (encodeFormula φ) (encodeFormula ψ) 0 h3₁ h3₂ (ih₁ pre)
      (by simpa [List.length_append] using ih₂ (pre ++ (compileLK32Node P pre.length t₁).lines))
      fun hp1 hp2 hl1 hr1 hl2 hr2 hlast ↦ lk32LineValid_infR hp1 hp2 hl1 hr1 hl2 hr2 hlast
  | @supL φ ψ t₁ t₂ Γ₁ Δ₁ _ hd₁ hd₂ ih₁ ih₂ =>
    intro pre suf
    obtain ⟨h1₁, h2₁, h3₁, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    obtain ⟨h1₂, _, h3₂, _⟩ := compileLK32Node_eq hP hd₂
      (pre.length + (compileLK32Node P pre.length t₁).lines.length)
    simp only [compileLK32Node, compileBinary, h1₁, h2₁, h1₂, List.headD_cons, List.tail_cons]
    exact compileBinary_valid 15 (encodeFormula φ) (encodeFormula ψ) 0 h3₁ h3₂ (ih₁ pre)
      (by simpa [List.length_append] using ih₂ (pre ++ (compileLK32Node P pre.length t₁).lines))
      fun hp1 hp2 hl1 hr1 hl2 hr2 hlast ↦ lk32LineValid_supL hp1 hp2 hl1 hr1 hl2 hr2 hlast
  | @supR φ ψ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro pre suf
    obtain ⟨h1, h2, h3, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons]
    exact compileUnary_valid 16 (encodeFormula φ) (encodeFormula ψ) 0 h3 (ih pre)
      fun hp1 hl1 hr1 hlast ↦ lk32LineValid_supR hp1 hl1 hr1 hlast
  | @cut φ t₁ t₂ Γ₁ Γ₂ Δ₁ Δ₂ hcut _ hd₁ hd₂ ih₁ ih₂ =>
    intro pre suf
    obtain ⟨h1₁, h2₁, h3₁, _⟩ := compileLK32Node_eq hP hd₁ pre.length
    obtain ⟨h1₂, h2₂, h3₂, _⟩ := compileLK32Node_eq hP hd₂
      (pre.length + (compileLK32Node P pre.length t₁).lines.length)
    simp only [compileLK32Node, compileBinary, h1₁, h2₁, h1₂, h2₂, List.tail_cons]
    exact compileBinary_valid 17 (encodeFormula φ) [] 0 h3₁ h3₂ (ih₁ pre)
      (by simpa [List.length_append] using ih₂ (pre ++ (compileLK32Node P pre.length t₁).lines))
      fun hp1 hp2 hl1 hr1 hl2 hr2 hlast ↦ lk32LineValid_cut hp1 hp2 hcut hl1 hr1 hl2 hr2 hlast

private def seqBits (Γ Δ : List (Formula ℕ)) : ℕ :=
  (Γ.map fun χ ↦ (encodeFormula χ).length + 4).sum +
    (Δ.map fun χ ↦ (encodeFormula χ).length + 4).sum

private lemma seqBits_moveFront_sum (k : ℕ) (L : List (Formula ℕ)) :
    ((moveFront k L).map fun χ ↦ (encodeFormula χ).length + 4).sum =
      (L.map fun χ ↦ (encodeFormula χ).length + 4).sum := by
  rw [map_moveFront, moveFront_def]
  split_ifs with hlt
  · let M := L.map fun χ ↦ (encodeFormula χ).length + 4
    have hsp := congrArg List.sum (show M = M.take k ++ M[k] :: M.drop (k + 1) by
      rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop])
    simp only [M, List.sum_cons, List.sum_append] at hsp ⊢; omega
  · rfl

private lemma seqBits_le_eight_formulaBitSum {Γ₀ : Set (Formula ℕ)} {c s : Formula ℕ → Prop}
    {t : SeqLKTree ℕ} {Γ Δ : List (Formula ℕ)} (hd : t.IsDerivFrom Γ₀ c s Γ Δ) :
    seqBits Γ Δ ≤ 8 * t.formulaBitSum := by
  induction hd with
  | premise _ _ | init _ => simp [seqBits]; omega
  | botL _ | topR _ => simp [seqBits]
  | weakL _ _ ih | weakR _ _ ih | contractL _ ih | contractR _ ih =>
    simp only [seqBits, List.map_cons, List.sum_cons, SeqLKTree.formulaBitSum_weakL,
      SeqLKTree.formulaBitSum_weakR, SeqLKTree.formulaBitSum_contractL,
      SeqLKTree.formulaBitSum_contractR] at ih ⊢; omega
  | focusL _ _ ih | moveFrontL _ _ ih =>
    simp only [seqBits, seqBits_moveFront_sum, SeqLKTree.formulaBitSum_focusL,
      SeqLKTree.formulaBitSum_moveFrontL] at ih ⊢; omega
  | focusR _ _ ih | moveFrontR _ _ ih =>
    simp only [seqBits, seqBits_moveFront_sum, SeqLKTree.formulaBitSum_focusR,
      SeqLKTree.formulaBitSum_moveFrontR] at ih ⊢; omega
  | complL _ _ ih | complR _ _ ih | infL _ _ ih | supR _ _ ih =>
    simp only [seqBits, List.map_cons, List.sum_cons, encodeFormula_compl, encodeFormula_inf,
      encodeFormula_sup, List.length_append, List.length_cons, List.length_nil,
      SeqLKTree.formulaBitSum_complL, SeqLKTree.formulaBitSum_complR,
      SeqLKTree.formulaBitSum_infL, SeqLKTree.formulaBitSum_supR] at ih ⊢; omega
  | infR _ _ _ ih₁ ih₂ | supL _ _ _ ih₁ ih₂ =>
    simp only [seqBits, List.map_cons, List.sum_cons, encodeFormula_inf, encodeFormula_sup,
      List.length_append, List.length_cons, List.length_nil, SeqLKTree.formulaBitSum_infR,
      SeqLKTree.formulaBitSum_supL] at ih₁ ih₂ ⊢; omega
  | cut _ _ _ _ ih₁ ih₂ =>
    simp only [seqBits, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      SeqLKTree.formulaBitSum_cut] at ih₁ ih₂ ⊢; omega

private lemma length_le_seqBits_side (L : List (Formula ℕ)) :
    L.length ≤ (L.map fun χ ↦ (encodeFormula χ).length + 4).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma length_lk32Line_uniform_le {Γ Δ : List (Formula ℕ)} {op k p1 p2 B : ℕ}
    {a b : List Bool} (hpos : 1 ≤ B) (hs : seqBits Γ Δ ≤ 8 * B)
    (ha : a.length ≤ 8 * B) (hb : b.length ≤ 8 * B) (hop : op ≤ 17) (hk : k ≤ 8 * B)
    (hp1 : p1 ≤ B) (hp2 : p2 ≤ B) :
    (lk32Line Γ Δ op a b k p1 p2).length ≤ 128 * B + 48 :=
  (length_lk32Line_le Γ Δ op a b k p1 p2).trans (by dsimp only [seqBits] at hs; omega)

private lemma compileLK32Node_lines_bound {Γ₀ : Set (Formula ℕ)}
    {P : Formula ℕ → List Bool} (hP : ∀ γ ∈ Γ₀, Proves lk32CutVerify γ (P γ))
    {t : SeqLKTree ℕ} {Γ Δ : List (Formula ℕ)}
    (hd : t.IsDerivFrom Γ₀ IsDepth32 (fun _ ↦ True) Γ Δ)
    (base B : ℕ) (hB : base + t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum ≤ B) :
    ∀ x ∈ (compileLK32Node P base t).lines, x.length ≤ 128 * B + 48 := by
  have hBpos : 1 ≤ B := by
    have := t.one_le_nodeCount.trans t.nodeCount_le_formulaBitSum; omega
  induction hd generalizing base with
  | @premise φ hγ _ =>
    intro x hx
    simp only [compileLK32Node, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hL : (segGet (P φ) i).length ≤ (P φ).length := length_segGet_le (P φ) i
    have hshift := length_lk32LineShift_le base (segGet (P φ) i)
    simp only [SeqLKTree.premises_premise, List.map_singleton, List.sum_singleton] at hB
    omega
  | init _ | botL _ | topR _ =>
    intro x hx
    simp only [compileLK32Node, List.mem_singleton] at hx; subst hx
    refine (length_lk32Line_le _ _ _ _ _ _ _ _).trans ?_
    simp [encodeFormula_bot, encodeFormula_top] at hB ⊢; omega
  | @weakL φ t₁ Γ₁ Δ₁ _ hd₁ ih | @weakR φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hn1 := t₁.nodeCount_le_formulaBitSum
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, List.map_cons, List.sum_cons] at hseq ⊢; simp at hB; omega)
        (by simp at hB; omega) (by simp) (by omega) (by omega) (by simp at hB; omega) (by omega)
  | @contractL φ t₁ Γ₁ Δ₁ hd₁ ih | @contractR φ t₁ Γ₁ Δ₁ hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hn1 := t₁.nodeCount_le_formulaBitSum
      simp only [seqBits, List.map_cons, List.sum_cons] at hseq
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, List.map_cons, List.sum_cons] at hseq ⊢; simp at hB; omega)
        (by simp at hB; omega) (by simp) (by omega) (by omega) (by simp at hB; omega) (by omega)
  | @focusL k t₁ Γ₁ Δ₁ hk hd₁ ih | @moveFrontL k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hk_le : k ≤ seqBits Γ₁ Δ₁ :=
        (hk.le.trans (length_le_seqBits_side Γ₁)).trans (Nat.le_add_right _ _)
      have hn1 := t₁.nodeCount_le_formulaBitSum
      try rw [unMoveFront_moveFront hk]
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, seqBits_moveFront_sum] at hseq hk_le ⊢; simp at hB; omega)
        (by simp) (by simp) (by omega)
        (by simp only [seqBits, seqBits_moveFront_sum] at hseq hk_le; simp at hB; omega)
        (by simp at hB; omega) (by omega)
  | @focusR k t₁ Γ₁ Δ₁ hk hd₁ ih | @moveFrontR k t₁ Γ₁ Δ₁ hk hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hk_le : k ≤ seqBits Γ₁ Δ₁ :=
        (hk.le.trans (length_le_seqBits_side Δ₁)).trans (Nat.le_add_left _ _)
      have hn1 := t₁.nodeCount_le_formulaBitSum
      try rw [unMoveFront_moveFront hk]
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, seqBits_moveFront_sum] at hseq hk_le ⊢; simp at hB; omega)
        (by simp) (by simp) (by omega)
        (by simp only [seqBits, seqBits_moveFront_sum] at hseq hk_le; simp at hB; omega)
        (by simp at hB; omega) (by omega)
  | @complL φ t₁ Γ₁ Δ₁ _ hd₁ ih | @complR φ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hn1 := t₁.nodeCount_le_formulaBitSum
      have hφ : (encodeFormula φ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq; simp at hB; omega
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, List.map_cons, List.sum_cons, encodeFormula_compl,
              List.length_append, List.length_cons, List.length_nil] at hseq ⊢; simp at hB; omega)
        hφ (by simp) (by omega) (by omega) (by simp at hB; omega) (by omega)
  | @infL φ ψ t₁ Γ₁ Δ₁ _ hd₁ ih | @supR φ ψ t₁ Γ₁ Δ₁ _ hd₁ ih =>
    intro x hx
    obtain ⟨h1, h2, _, h4⟩ := compileLK32Node_eq hP hd₁ base
    simp only [compileLK32Node, compileUnary, h1, h2, List.headD_cons, List.tail_cons,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact ih base (by simp at hB ⊢; omega) x hx1
    · have hseq := seqBits_le_eight_formulaBitSum hd₁
      have hn1 := t₁.nodeCount_le_formulaBitSum
      have hφ : (encodeFormula φ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq; simp at hB; omega
      have hψ : (encodeFormula ψ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq; simp at hB; omega
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, List.map_cons, List.sum_cons, encodeFormula_inf, encodeFormula_sup,
              List.length_append, List.length_cons, List.length_nil] at hseq ⊢; simp at hB; omega)
        hφ hψ (by omega) (by omega) (by simp at hB; omega) (by omega)
  | @infR φ ψ t₁ t₂ Γ₁ Δ₁ _ hd₁ hd₂ ih₁ ih₂ | @supL φ ψ t₁ t₂ Γ₁ Δ₁ _ hd₁ hd₂ ih₁ ih₂ =>
    intro x hx
    obtain ⟨h1₁, h2₁, _, h4₁⟩ := compileLK32Node_eq hP hd₁ base
    obtain ⟨h1₂, h2₂, _, h4₂⟩ := compileLK32Node_eq hP hd₂
      (base + (compileLK32Node P base t₁).lines.length)
    simp only [compileLK32Node, compileBinary, h1₁, h2₁, h1₂, h2₂, List.headD_cons, List.tail_cons,
      List.mem_append, List.mem_singleton] at hx
    have hn1 := t₁.nodeCount_le_formulaBitSum
    rcases hx with (hx1 | hx2) | rfl
    · exact ih₁ base (by simp at hB ⊢; omega) x hx1
    · exact ih₂ (base + (compileLK32Node P base t₁).lines.length) (by simp at hB; omega) x hx2
    · have hseq₁ := seqBits_le_eight_formulaBitSum hd₁
      have hseq₂ := seqBits_le_eight_formulaBitSum hd₂
      have hn2 := t₂.nodeCount_le_formulaBitSum
      have hφ : (encodeFormula φ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq₁; simp at hB; omega
      have hψ : (encodeFormula ψ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq₂; simp at hB; omega
      exact length_lk32Line_uniform_le hBpos
        (by simp only [seqBits, List.map_cons, List.sum_cons, encodeFormula_inf, encodeFormula_sup,
              List.length_append, List.length_cons, List.length_nil] at hseq₁ hseq₂ ⊢
            simp at hB; omega)
        hφ hψ (by omega) (by omega) (by simp at hB; omega) (by simp at hB; omega)
  | @cut φ t₁ t₂ Γ₁ Γ₂ Δ₁ Δ₂ _ _ hd₁ hd₂ ih₁ ih₂ =>
    intro x hx
    obtain ⟨h1₁, h2₁, _, h4₁⟩ := compileLK32Node_eq hP hd₁ base
    obtain ⟨h1₂, h2₂, _, h4₂⟩ := compileLK32Node_eq hP hd₂
      (base + (compileLK32Node P base t₁).lines.length)
    simp only [compileLK32Node, compileBinary, h1₁, h2₁, h1₂, h2₂, List.tail_cons,
      List.mem_append, List.mem_singleton] at hx
    have hn1 := t₁.nodeCount_le_formulaBitSum
    rcases hx with (hx1 | hx2) | rfl
    · exact ih₁ base (by simp at hB ⊢; omega) x hx1
    · exact ih₂ (base + (compileLK32Node P base t₁).lines.length) (by simp at hB; omega) x hx2
    · have hseq₁ := seqBits_le_eight_formulaBitSum hd₁
      have hseq₂ := seqBits_le_eight_formulaBitSum hd₂
      have hn2 := t₂.nodeCount_le_formulaBitSum
      have hseq' : seqBits (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) ≤ 8 * B := by
        simp only [seqBits, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          at hseq₁ hseq₂ ⊢
        simp at hB; omega
      have hφ : (encodeFormula φ).length ≤ 8 * B := by
        simp only [seqBits, List.map_cons, List.sum_cons] at hseq₁; simp at hB; omega
      exact length_lk32Line_uniform_le hBpos hseq' hφ (by simp) (by omega) (by omega)
        (by simp at hB; omega) (by simp at hB; omega)

private lemma length_encodeBoolListList_le_of_all {Ls : List (List Bool)} {M : ℕ}
    (hM : ∀ x ∈ Ls, x.length ≤ M) :
    (encodeBoolListList Ls).length ≤ Ls.length * (2 * M + 2) := by
  induction Ls with
  | nil => simp
  | cons x xs ih =>
    have hx := hM x List.mem_cons_self
    have hxs := ih fun y hy ↦ hM y (List.mem_cons_of_mem _ hy)
    calc (encodeBoolListList (x :: xs)).length
        = 2 * x.length + 2 + (encodeBoolListList xs).length := by
          simp [encodeBoolListList_cons, length_encodeBoolList]
      _ ≤ (2 * M + 2) + xs.length * (2 * M + 2) := by omega
      _ = (x :: xs).length * (2 * M + 2) := by simp; ring

/-- `lk32CutVerify` simulates `SeqLKTree.IsCut32DerivFrom` with a quadratic polynomial overhead
`256 * S ^ 2 + 98 * S`. -/
theorem containsLK32_lk32CutVerify : IsPropProofVerifier.ContainsLK32 lk32CutVerify := by
  rw [isPropProofVerifier_containsLK32_iff]
  refine ⟨Polynomial.C 256 * Polynomial.X ^ 2 + Polynomial.C 98 * Polynomial.X,
    fun Γ₀ t φ P hd hP ↦ ?_⟩
  have hd' := SeqLKTree.isCut32DerivFrom_iff.mp hd
  let c := compileLK32Node P 0 t
  let π := encodeBoolListList c.lines
  let S := t.formulaBitSum + (t.premises.map fun γ ↦ (P γ).length).sum
  obtain ⟨h1, h2, h3, h4⟩ := compileLK32Node_eq hP hd' 0
  have hn := t.nodeCount_le_formulaBitSum
  have hlines := compileLK32Node_lines_bound hP hd' 0 S (by simp [S])
  have hlen : π.length ≤ S * (256 * S + 98) :=
    (length_encodeBoolListList_le_of_all hlines).trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨π, ?_, ?_⟩
  · refine hlen.trans_eq ?_
    simp [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · have hval := compileLK32Node_valid hP hd' [] []
    simp only [List.nil_append, List.length_nil, Nat.zero_add, List.append_nil] at hval
    exact proves_lk32CutVerify_of_lines h3 hval.2 ⟨by simpa [c] using hval.1.1,
      by simpa [c] using hval.1.2⟩

/-- `lk32CutVerify` is a Cook--Reckhow propositional proof verifier. -/
instance instIsPropProofVerifierLk32CutVerify : IsPropProofVerifier lk32CutVerify where
  polyTime := lk32CutVerify_polyTime
  sound_raw := lk32CutVerify_sound_raw
  complete φ htaut := by
    obtain ⟨t, ht⟩ := exists_seqLKTree_cutFree_of_isTautology htaut
    obtain ⟨_, hπ⟩ := isPropProofVerifier_containsLK32_iff.mp containsLK32_lk32CutVerify
    obtain ⟨π, _, hp⟩ := hπ ∅ t φ (fun _ ↦ []) (ht.isCut32DerivFrom ∅) fun _ h ↦ False.elim h
    exact ⟨π, (proves_iff lk32CutVerify φ π).mp hp⟩

/-- Concrete non-vacuity witness for `lk32CutVerify`: proves `x₀ ∨ ¬x₀` while rejecting `x₀`. -/
theorem exists_lk32CutVerify_witness :
    ∃ (φ ψ : Formula ℕ) (π : List Bool),
      Proves lk32CutVerify φ π ∧ ¬ ∃ π', Proves lk32CutVerify ψ π' := by
  let φ : Formula ℕ := (Formula.var 0).sup (Formula.var 0).compl
  obtain ⟨π, hπ⟩ := instIsPropProofVerifierLk32CutVerify.exists_proof (φ := φ) fun v ↦ by
    simp [φ]
  refine ⟨φ, Formula.var 0, π, hπ, ?_⟩
  rintro ⟨π', hπ'⟩
  exact Bool.false_ne_true (instIsPropProofVerifierLk32CutVerify.sound hπ' fun _ ↦ false)

end ProofComplexity
