module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Temporal.LinearNormalForms
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Tightened `mi`-Clauses and Relational Generating Set for `pp`-Preserved Temporal Relations

This module establishes:

1. **Tightened `MiClause` CNF (`exists_tightened_miClauses`)**: every temporal relation of positive
   arity preserved by `opMi` admits a conjunctive normal form of `MiClause`s in which every literal
   is irredundant and no $\ge$ literal can be tightened to $>$.
2. **Relational generating set for `opPp` ([Bod21], Theorem 12.7.4)**: a temporal relation of
   positive arity is preserved by `opPp` if and only if it is primitively positively definable in
   $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$.

## Main definitions

* `PaperLib.Temporal.PpGenRel`, `PaperLib.Temporal.PpGenLang`, `PaperLib.Temporal.ppGenStructure`:
  the three-relation generating template $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$.

## Main results

* `PaperLib.Temporal.exists_tightened_miClauses`: tightened CNF characterization for `opMi`.
* `PaperLib.Temporal.isPolymorphism_opPp_iff_isPPDefinable_ppGen`: a temporal relation is preserved
  by `opPp` iff it is primitively positively definable in
  $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2009.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Theorem 12.7.4.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra

section TightenedMi

private theorem exists_of_not_forall_list {α : Type*} {l : List α} {P : α → Prop}
    (h : ¬∀ x ∈ l, P x) : ∃ x ∈ l, ¬P x := by
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hxl, hnp⟩ := Classical.not_imp.mp hx
  exact ⟨x, hxl, hnp⟩

private theorem sum_map_set_lt {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (x : α),
      f x < f l[i] → ((l.set i x).map f).sum < (l.map f).sum
  | [], _, hi, _, _ => nomatch hi
  | a :: as, 0, _, x, hlt => by
      have hlt' : f x < f a := hlt
      change f x + (as.map f).sum < f a + (as.map f).sum
      omega
  | a :: as, i + 1, hi, x, hlt => by
      have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
      have hlt' : f x < f as[i] := hlt
      change f a + ((as.set i x).map f).sum < f a + (as.map f).sum
      have := sum_map_set_lt f as i hi' x hlt'
      omega

private theorem le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | _, _, .head _ => Nat.le_add_right _ _
  | _, _, .tail _ h => (le_sum_of_mem h).trans (Nat.le_add_left _ _)

/-- **Tightened `MiClause` CNF.** Every temporal relation `R : Set (Fin n → ℚ)` ($n \ge 1$)
preserved by `opMi` can be defined by a list `cs : List (MiClause n)` in which every `neVars` and
`gtVars` list is duplicate-free and for every `c ∈ cs`:
1. Every `y ∈ c.geVar` has a witness `t ∈ R` with `t c.head = t y`,
   `∀ z ∈ c.neVars, t c.head = t z`, and `∀ w ∈ c.gtVars, t c.head ≤ t w`.
2. Every `z ∈ c.neVars` has a witness `t ∈ R` with `t c.head ≠ t z`,
   `∀ y ∈ c.geVar, t c.head < t y`, `∀ z' ∈ c.neVars, z' ≠ z → t c.head = t z'`, and
   `∀ w ∈ c.gtVars, t c.head ≤ t w`.
3. Every `w ∈ c.gtVars` has a witness `t ∈ R` with `t w < t c.head`,
   `∀ y ∈ c.geVar, t c.head < t y`, `∀ z ∈ c.neVars, t c.head = t z`, and
   `∀ w' ∈ c.gtVars, w' ≠ w → t c.head ≤ t w'`. -/
theorem exists_tightened_miClauses {n : ℕ} [NeZero n] {R : Set (Fin n → ℚ)}
    (hR_temp : IsTemporalRelation R) (hR_mi : IsPolymorphism opMi R) :
    ∃ cs : List (MiClause n),
      R = {a | ∀ c ∈ cs, c.Eval a} ∧
      ∀ c ∈ cs, c.neVars.Nodup ∧ c.gtVars.Nodup ∧
        (∀ y ∈ c.geVar, ∃ t ∈ R, t c.head = t y ∧
          (∀ z ∈ c.neVars, t c.head = t z) ∧ (∀ w ∈ c.gtVars, t c.head ≤ t w)) ∧
        (∀ z ∈ c.neVars, ∃ t ∈ R, t c.head ≠ t z ∧
          (∀ y ∈ c.geVar, t c.head < t y) ∧
          (∀ z' ∈ c.neVars, z' ≠ z → t c.head = t z') ∧
          (∀ w ∈ c.gtVars, t c.head ≤ t w)) ∧
        (∀ w ∈ c.gtVars, ∃ t ∈ R, t w < t c.head ∧
          (∀ y ∈ c.geVar, t c.head < t y) ∧
          (∀ z ∈ c.neVars, t c.head = t z) ∧
          (∀ w' ∈ c.gtVars, w' ≠ w → t c.head ≤ t w')) := by
  classical
  obtain ⟨cs₀, hcs₀⟩ := (isPolymorphism_opMi_iff_miClauses R).mp ⟨hR_temp, hR_mi⟩
  let dedupClause (c : MiClause n) : MiClause n :=
    ⟨c.head, c.geVar, c.neVars.dedup, c.gtVars.dedup⟩
  have hdedup_eval : ∀ (c : MiClause n) (a : Fin n → ℚ),
      (dedupClause c).Eval a ↔ c.Eval a := fun c a => by simp [dedupClause, MiClause.eval_iff]
  let cs₁ : List (MiClause n) := cs₀.map dedupClause
  have hcs₁ : R = {a | ∀ c ∈ cs₁, c.Eval a} := by rw [hcs₀]; ext a; simp [cs₁, hdedup_eval]
  have hnodup₁ : ∀ c ∈ cs₁, c.neVars.Nodup ∧ c.gtVars.Nodup := by
    intro d hd
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
    exact ⟨List.nodup_dedup _, List.nodup_dedup _⟩
  let wClause (c : MiClause n) : ℕ :=
    2 * c.geVar.toList.length + c.neVars.length + c.gtVars.length
  let weight (cs : List (MiClause n)) : ℕ := (cs.map wClause).sum
  let IsTight (c : MiClause n) : Prop :=
    (∀ y ∈ c.geVar, ∃ t ∈ R, t c.head = t y ∧
      (∀ z ∈ c.neVars, t c.head = t z) ∧ (∀ w ∈ c.gtVars, t c.head ≤ t w)) ∧
    (∀ z ∈ c.neVars, ∃ t ∈ R, t c.head ≠ t z ∧
      (∀ y ∈ c.geVar, t c.head < t y) ∧
      (∀ z' ∈ c.neVars, z' ≠ z → t c.head = t z') ∧
      (∀ w ∈ c.gtVars, t c.head ≤ t w)) ∧
    (∀ w ∈ c.gtVars, ∃ t ∈ R, t w < t c.head ∧
      (∀ y ∈ c.geVar, t c.head < t y) ∧
      (∀ z ∈ c.neVars, t c.head = t z) ∧
      (∀ w' ∈ c.gtVars, w' ≠ w → t c.head ≤ t w'))
  suffices hrec : ∀ (W : ℕ) (cs : List (MiClause n)),
      weight cs ≤ W → R = {a | ∀ c ∈ cs, c.Eval a} →
      (∀ c ∈ cs, c.neVars.Nodup ∧ c.gtVars.Nodup) →
      ∃ cs' : List (MiClause n),
        R = {a | ∀ c ∈ cs', c.Eval a} ∧
        ∀ c ∈ cs', c.neVars.Nodup ∧ c.gtVars.Nodup ∧ IsTight c from
    hrec (weight cs₁) cs₁ le_rfl hcs₁ hnodup₁
  intro W
  induction W with
  | zero =>
    intro cs hW hR hnd
    refine ⟨cs, hR, fun c hc => ⟨(hnd c hc).1, (hnd c hc).2, ?_, ?_, ?_⟩⟩
    · intro y hy
      have hlen : wClause c ≤ weight cs := le_sum_of_mem (List.mem_map_of_mem hc)
      cases hg : c.geVar with
      | none => rw [hg] at hy; exact nomatch hy
      | some _ => dsimp [wClause] at hlen; rw [hg] at hlen; simp at hlen; omega
    · intro z hz
      have hlen : wClause c ≤ weight cs := le_sum_of_mem (List.mem_map_of_mem hc)
      have := List.length_pos_of_mem hz; dsimp [wClause] at hlen; omega
    · intro w hw
      have hlen : wClause c ≤ weight cs := le_sum_of_mem (List.mem_map_of_mem hc)
      have := List.length_pos_of_mem hw; dsimp [wClause] at hlen; omega
  | succ W ih =>
    intro cs hW hR hnd
    by_cases hgood : ∀ idx : Fin cs.length, IsTight (cs.get idx)
    · refine ⟨cs, hR, fun c hc => ?_⟩
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hc
      exact ⟨(hnd _ hc).1, (hnd _ hc).2, hgood idx⟩
    · obtain ⟨idx, hbad⟩ := not_forall.mp hgood
      let c := cs.get idx
      have hc_mem : c ∈ cs := List.get_mem cs idx
      have hc_nd := hnd c hc_mem
      have hreplace : ∀ (c' : MiClause n),
          c'.neVars.Nodup ∧ c'.gtVars.Nodup → wClause c' < wClause c →
          (∀ a, c'.Eval a → c.Eval a) → (∀ t ∈ R, c'.Eval t) →
          ∃ cs' : List (MiClause n),
            R = {a | ∀ d ∈ cs', d.Eval a} ∧
            ∀ d ∈ cs', d.neVars.Nodup ∧ d.gtVars.Nodup ∧ IsTight d := by
        intro c' hnd_c' hlt_c hc'_imp hc'_R
        let cs' := cs.set idx c'
        have hR' : R = {a | ∀ d ∈ cs', d.Eval a} := by
          apply Set.Subset.antisymm
          · intro t ht d hd
            rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
            · rw [hR] at ht; exact ht d hd_old
            · exact hc'_R t ht
          · intro a ha
            rw [hR]
            intro d hd
            obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
            by_cases hj : j = idx
            · rw [hj]
              have hget : cs'[idx.1]'(by simp [cs']) = c' := List.getElem_set_self ..
              exact hc'_imp a (ha c' (hget ▸ List.getElem_mem _))
            · have hne : idx.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
              have hget : cs'[j.1]'(by simp [cs']) = cs.get j := List.getElem_set_ne (h := hne) ..
              exact ha _ (hget ▸ List.getElem_mem _)
        have hnd' : ∀ d ∈ cs', d.neVars.Nodup ∧ d.gtVars.Nodup := by
          intro d hd
          rcases List.mem_or_eq_of_mem_set hd with hd_old | rfl
          · exact hnd d hd_old
          · exact hnd_c'
        have hW' : weight cs' ≤ W := by
          have hsum := sum_map_set_lt wClause cs idx.1 idx.2 c' hlt_c
          dsimp [weight, cs'] at hW ⊢
          omega
        exact ih cs' hW' hR' hnd'
      by_cases hb1 : ∀ y ∈ c.geVar, ∃ t ∈ R, t c.head = t y ∧
          (∀ z ∈ c.neVars, t c.head = t z) ∧ (∀ w ∈ c.gtVars, t c.head ≤ t w)
      · by_cases hb2 : ∀ z ∈ c.neVars, ∃ t ∈ R, t c.head ≠ t z ∧
            (∀ y ∈ c.geVar, t c.head < t y) ∧
            (∀ z' ∈ c.neVars, z' ≠ z → t c.head = t z') ∧
            (∀ w ∈ c.gtVars, t c.head ≤ t w)
        · have hb3 : ¬∀ w ∈ c.gtVars, ∃ t ∈ R, t w < t c.head ∧
              (∀ y ∈ c.geVar, t c.head < t y) ∧
              (∀ z ∈ c.neVars, t c.head = t z) ∧
              (∀ w' ∈ c.gtVars, w' ≠ w → t c.head ≤ t w') := fun h3 => hbad ⟨hb1, hb2, h3⟩
          obtain ⟨w, hw, hnowit⟩ := exists_of_not_forall_list hb3
          let c' : MiClause n := ⟨c.head, c.geVar, c.neVars, c.gtVars.erase w⟩
          refine hreplace c' ⟨hc_nd.1, hc_nd.2.erase w⟩ ?_ ?_ ?_
          · have her := List.length_erase_of_mem hw
            have hpos := List.length_pos_of_mem hw
            dsimp [wClause, c']; omega
          · rintro a (h1 | h2 | ⟨w', hw', hlt⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨w', List.mem_of_mem_erase hw', hlt⟩)
          · intro t ht
            by_contra hnot_c'
            have htc : c.Eval t := by rw [hR] at ht; exact ht c hc_mem
            have hy_all : ∀ y ∈ c.geVar, t c.head < t y := fun y hy =>
              lt_of_not_ge fun hle => hnot_c' (Or.inl ⟨y, hy, hle⟩)
            have hz_all : ∀ z ∈ c.neVars, t c.head = t z := fun z hz =>
              not_ne_iff.mp fun hne => hnot_c' (Or.inr (Or.inl ⟨z, hz, hne⟩))
            have hw_oth : ∀ w' ∈ c.gtVars, w' ≠ w → t c.head ≤ t w' := fun w' hw' hne =>
              le_of_not_gt fun hlt => hnot_c' (Or.inr (Or.inr ⟨w',
                (hc_nd.2.mem_erase_iff).mpr ⟨hne, hw'⟩, hlt⟩))
            have htw : t w < t c.head := by
              rcases htc with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨w', hw', hlt⟩
              · linarith [hy_all y hy]
              · exact False.elim (hne (hz_all z hz))
              · by_cases hww' : w' = w
                · exact hww' ▸ hlt
                · linarith [hw_oth w' hw' hww']
            exact hnowit ⟨t, ht, htw, hy_all, hz_all, hw_oth⟩
        · obtain ⟨z, hz, hnowit⟩ := exists_of_not_forall_list hb2
          let c' : MiClause n := ⟨c.head, c.geVar, c.neVars.erase z, c.gtVars⟩
          refine hreplace c' ⟨hc_nd.1.erase z, hc_nd.2⟩ ?_ ?_ ?_
          · have her := List.length_erase_of_mem hz
            have hpos := List.length_pos_of_mem hz
            dsimp [wClause, c']; omega
          · rintro a (h1 | ⟨z', hz', hne⟩ | h3)
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨z', List.mem_of_mem_erase hz', hne⟩)
            · exact Or.inr (Or.inr h3)
          · intro t ht
            by_contra hnot_c'
            have htc : c.Eval t := by rw [hR] at ht; exact ht c hc_mem
            have hy_all : ∀ y ∈ c.geVar, t c.head < t y := fun y hy =>
              lt_of_not_ge fun hle => hnot_c' (Or.inl ⟨y, hy, hle⟩)
            have hz_oth : ∀ z' ∈ c.neVars, z' ≠ z → t c.head = t z' := fun z' hz' hne =>
              not_ne_iff.mp fun hnez => hnot_c' (Or.inr (Or.inl ⟨z',
                (hc_nd.1.mem_erase_iff).mpr ⟨hne, hz'⟩, hnez⟩))
            have hw_all : ∀ w ∈ c.gtVars, t c.head ≤ t w := fun w hw =>
              le_of_not_gt fun hlt => hnot_c' (Or.inr (Or.inr ⟨w, hw, hlt⟩))
            have htz : t c.head ≠ t z := by
              rcases htc with ⟨y, hy, hle⟩ | ⟨z', hz', hne⟩ | ⟨w, hw, hlt⟩
              · linarith [hy_all y hy]
              · by_cases hzz' : z' = z
                · exact hzz' ▸ hne
                · exact False.elim (hne (hz_oth z' hz' hzz'))
              · linarith [hw_all w hw]
            exact hnowit ⟨t, ht, htz, hy_all, hz_oth, hw_all⟩
      · obtain ⟨y, hy_neg⟩ := not_forall.mp hb1
        obtain ⟨hy, hnowit⟩ := Classical.not_imp.mp hy_neg
        have hge_eq : c.geVar = some y := Option.mem_def.mp hy
        let c' : MiClause n :=
          ⟨c.head, none, c.neVars, if y ∈ c.gtVars then c.gtVars else y :: c.gtVars⟩
        refine hreplace c' ⟨hc_nd.1, by dsimp [c']; split_ifs with h <;>
          [exact hc_nd.2; exact List.nodup_cons.mpr ⟨h, hc_nd.2⟩]⟩ ?_ ?_ ?_
        · have hgt_le : c'.gtVars.length ≤ c.gtVars.length + 1 := by
            dsimp [c']; split_ifs <;> simp
          dsimp [wClause, c'] at hgt_le ⊢
          rw [hge_eq]
          simp only [Option.toList_some, List.length_singleton]
          omega
        · rintro a (⟨_, hnone, _⟩ | h2 | ⟨w', hw', hlt⟩)
          · exact nomatch hnone
          · exact Or.inr (Or.inl h2)
          · dsimp [c'] at hw'
            split_ifs at hw' with hygt
            · exact Or.inr (Or.inr ⟨w', hw', hlt⟩)
            · rcases List.mem_cons.mp hw' with rfl | hw''
              · exact Or.inl ⟨w', hy, hlt.le⟩
              · exact Or.inr (Or.inr ⟨w', hw'', hlt⟩)
        · intro t ht
          by_contra hnot_c'
          have htc : c.Eval t := by rw [hR] at ht; exact ht c hc_mem
          have hz_all : ∀ z ∈ c.neVars, t c.head = t z := fun z hz =>
            not_ne_iff.mp fun hne => hnot_c' (Or.inr (Or.inl ⟨z, hz, hne⟩))
          have hw_all : ∀ w ∈ c.gtVars, t c.head ≤ t w := by
            intro w hw
            refine le_of_not_gt fun hlt => hnot_c' (Or.inr (Or.inr ⟨w, ?_, hlt⟩))
            dsimp [c']
            split_ifs with hygt
            · exact hw
            · exact List.mem_cons_of_mem y hw
          have hty_ge : t c.head ≤ t y := by
            refine le_of_not_gt fun hlt => hnot_c' (Or.inr (Or.inr ⟨y, ?_, hlt⟩))
            dsimp [c']
            split_ifs with hygt
            · exact hygt
            · exact List.mem_cons_self
          have hty_le : t y ≤ t c.head := by
            rcases htc with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
            · rw [hge_eq] at hy'
              have hy_eq : y' = y := (Option.some.inj (Option.mem_def.mp hy')).symm
              exact hy_eq ▸ hle
            · exact False.elim (hne (hz_all z hz))
            · linarith [hw_all w hw]
          exact hnowit ⟨t, ht, le_antisymm hty_ge hty_le, hz_all, hw_all⟩

end TightenedMi

section PpGeneratingSet

/-- Relation symbols of the three-relation `pp`-generating signature
$(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$. -/
inductive PpGenRel : ℕ → Type
  /-- Binary disequality `≠`. -/
  | ne : PpGenRel 2
  /-- Ternary relation $R^{\min}_{\le}(x, y, z) \iff x \ge y \vee x \ge z$. -/
  | rMinLe : PpGenRel 3
  /-- Ternary relation $S^{\mathrm{mi}}(x, y, z) \iff x \neq y \vee x \ge z$. -/
  | sMi : PpGenRel 3
  deriving DecidableEq

/-- First-order relational language of $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$. -/
@[expose] def PpGenLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := PpGenRel

instance : PpGenLang.IsRelational := fun _ => Empty.instIsEmpty

/-- Canonical interpretation of `PpGenLang` on `ℚ` as
$(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$. -/
@[expose, instance_reducible] def ppGenStructure : PpGenLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .ne, x => x ∈ relNe
    | .rMinLe, x => x ∈ relRMinLe
    | .sMi, x => x ∈ relSMi

/-- Local structure instance for $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$. -/
local instance instPpGenStructure : PpGenLang.Structure ℚ := ppGenStructure

private theorem ppGen_relMap_ne (x : Fin 2 → ℚ) :
    Structure.RelMap (L := PpGenLang) PpGenRel.ne x ↔ x 0 ≠ x 1 := Iff.rfl

private theorem ppGen_relMap_rMinLe (x : Fin 3 → ℚ) :
    Structure.RelMap (L := PpGenLang) PpGenRel.rMinLe x ↔ x 1 ≤ x 0 ∨ x 2 ≤ x 0 := Iff.rfl

private theorem ppGen_relMap_sMi (x : Fin 3 → ℚ) :
    Structure.RelMap (L := PpGenLang) PpGenRel.sMi x ↔ x 0 ≠ x 1 ∨ x 2 ≤ x 0 := Iff.rfl

theorem isTemporalStructure_ppGen :
    @IsTemporalStructure PpGenLang _ ppGenStructure := by
  refine @IsTemporalStructure.mk PpGenLang _ ppGenStructure fun {k} r => ?_
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  cases r with
  | ne => exact isTemporalRelation_relNe
  | rMinLe =>
    exact (isTemporalRelation_varLe (V := Fin 3) 1 0).union (isTemporalRelation_varLe 2 0)
  | sMi =>
    exact (isTemporalRelation_varEq (V := Fin 3) 0 1).compl.union (isTemporalRelation_varLe 2 0)

theorem isStructurePolymorphism_opPp_ppGen :
    @IsStructurePolymorphism PpGenLang ℚ ppGenStructure 2 opPp := by
  let _ : PpGenLang.Structure ℚ := ppGenStructure
  rw [isStructurePolymorphism_iff_forall_rel]
  intro k r
  cases r with
  | ne =>
    change IsPolymorphism opPp relNe
    have heq : relNe = {a : Fin 2 → ℚ | (PpClause.mk 0 [] [1]).Eval a} := by
      ext a; simp [mem_relNe_iff, PpClause.eval_iff]
    rw [heq]; exact (PpClause.mk 0 [] [1]).isPolymorphism_opPp
  | rMinLe =>
    change IsPolymorphism opPp relRMinLe
    have heq : relRMinLe = {a : Fin 3 → ℚ | (PpClause.mk 0 [1, 2] []).Eval a} := by
      ext a; simp [mem_relRMinLe_iff, PpClause.eval_iff]
    rw [heq]; exact (PpClause.mk 0 [1, 2] []).isPolymorphism_opPp
  | sMi =>
    change IsPolymorphism opPp relSMi
    have heq : relSMi = {a : Fin 3 → ℚ | (PpClause.mk 0 [2] [1]).Eval a} := by
      ext a; simp [mem_relSMi_iff, PpClause.eval_iff, or_comm]
    rw [heq]; exact (PpClause.mk 0 [2] [1]).isPolymorphism_opPp

/-- **Relational Generating Set for `opPp` ([Bod21], Theorem 12.7.4).** A relation
`R : Set (Fin n → ℚ)` of positive arity is a temporal relation preserved by `opPp` if and only if
`R` is primitively positively definable in $(\mathbb{Q}; \neq, R^{\min}_{\le}, S^{\mathrm{mi}})$. -/
theorem isPolymorphism_opPp_iff_isPPDefinable_ppGen {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opPp R) ↔
      @IsPPDefinable PpGenLang ℚ ppGenStructure (Fin n) R := by
  classical
  constructor
  · intro h
    obtain ⟨cs, rfl⟩ := (isPolymorphism_opPp_iff_ppClauses R).mp h
    have hclause : ∀ c : PpClause n, IsPPDefinable PpGenLang ℚ {a : Fin n → ℚ | c.Eval a} := by
      intro c
      by_cases hhead_ge : c.head ∈ c.geVars
      · have heq : {a : Fin n → ℚ | c.Eval a} = Set.univ := by
          ext a; exact iff_of_true (Or.inl ⟨c.head, hhead_ge, le_rfl⟩) trivial
        rw [heq]; exact IsPPDefinable.univ
      · let neClean := c.neVars.filter (· ≠ c.head)
        have hclean_eq : {a : Fin n → ℚ | c.Eval a} =
            {a : Fin n → ℚ | (PpClause.mk c.head c.geVars neClean).Eval a} := by
          ext a
          simp only [Set.mem_ofPred_eq, PpClause.eval_iff, neClean, List.mem_filter, ne_eq,
            decide_eq_true_eq]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨z, hz, hne⟩; exact ⟨z, ⟨hz, fun heq => hne (heq ▸ rfl)⟩, hne⟩
          · rintro ⟨z, ⟨hz, _⟩, hne⟩; exact ⟨z, hz, hne⟩
        rw [hclean_eq]
        suffices hpure : ∀ (m : ℕ) (x : Fin n) (Y Z : List (Fin n)),
            Y.length + Z.length ≤ m → x ∉ Y → x ∉ Z →
            IsPPDefinable PpGenLang ℚ {a : Fin n → ℚ | (PpClause.mk x Y Z).Eval a} by
          exact hpure (c.geVars.length + neClean.length) c.head c.geVars neClean
            le_rfl hhead_ge (by simp [neClean])
        intro m
        induction m with
        | zero =>
          intro x Y Z hm _ _
          have hY : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hZ : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hY; subst hZ
          have heq : {a : Fin n → ℚ | (PpClause.mk x [] []).Eval a} =
              {a : Fin n → ℚ | Structure.RelMap (L := PpGenLang) PpGenRel.ne (a ∘ ![x, x])} := by
            ext a; simp [PpClause.eval_iff, ppGen_relMap_ne]
          rw [heq]; exact IsPPDefinable.rel (L := PpGenLang) PpGenRel.ne ![x, x]
        | succ m ih =>
          intro x Y Z hm hxY hxZ
          rcases Y with _ | ⟨y, Y'⟩
          · rcases Z with _ | ⟨z, Z'⟩
            · have heq : {a : Fin n → ℚ | (PpClause.mk x [] []).Eval a} =
                  {a : Fin n → ℚ |
                    Structure.RelMap (L := PpGenLang) PpGenRel.ne (a ∘ ![x, x])} := by
                ext a; simp [PpClause.eval_iff, ppGen_relMap_ne]
              rw [heq]; exact IsPPDefinable.rel (L := PpGenLang) PpGenRel.ne ![x, x]
            · rcases Z' with _ | ⟨z₂, Z''⟩
              · have heq : {a : Fin n → ℚ | (PpClause.mk x [] [z]).Eval a} =
                    {a : Fin n → ℚ |
                      Structure.RelMap (L := PpGenLang) PpGenRel.ne (a ∘ ![x, z])} := by
                  ext a; simp [PpClause.eval_iff, ppGen_relMap_ne]
                rw [heq]; exact IsPPDefinable.rel (L := PpGenLang) PpGenRel.ne ![x, z]
              · have hxZ' : x ∉ z₂ :: Z'' := fun h => hxZ (List.mem_cons_of_mem z h)
                have hψ := ih x [] (z₂ :: Z'') (by simp at hm ⊢; omega) hxY hxZ'
                let subVar : Fin n → Fin n ⊕ Fin 1 := fun i =>
                  if i = x then Sum.inr 0 else Sum.inl i
                have h1 : IsPPDefinable PpGenLang ℚ
                    {w : (Fin n ⊕ Fin 1) → ℚ |
                      Structure.RelMap (L := PpGenLang) PpGenRel.rMinLe
                        (w ∘ ![Sum.inr (0 : Fin 1), Sum.inl x, Sum.inl x])} :=
                  IsPPDefinable.rel (L := PpGenLang) PpGenRel.rMinLe
                    ![Sum.inr (0 : Fin 1), Sum.inl x, Sum.inl x]
                have h2 : IsPPDefinable PpGenLang ℚ
                    {w : (Fin n ⊕ Fin 1) → ℚ |
                      Structure.RelMap (L := PpGenLang) PpGenRel.sMi
                        (w ∘ ![Sum.inl x, Sum.inl z, Sum.inr (0 : Fin 1)])} :=
                  IsPPDefinable.rel (L := PpGenLang) PpGenRel.sMi
                    ![Sum.inl x, Sum.inl z, Sum.inr (0 : Fin 1)]
                have h3 : IsPPDefinable PpGenLang ℚ
                    {w : (Fin n ⊕ Fin 1) → ℚ |
                      w ∘ subVar ∈ {a : Fin n → ℚ | (PpClause.mk x [] (z₂ :: Z'')).Eval a}} :=
                  hψ.preimage_comp subVar
                have hcomb := (h1.inter (h2.inter h3)).exists_fin
                convert hcomb using 1
                ext a
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ppGen_relMap_rMinLe,
                  ppGen_relMap_sMi, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inr,
                  Sum.elim_inl, or_self]
                have hfun : ∀ u : ℚ, (Sum.elim a ![u] ∘ subVar) = Function.update a x u := by
                  intro u; ext i; by_cases hi : i = x <;> simp [subVar, Function.update, hi]
                constructor
                · intro hc
                  rcases hc with ⟨_, hy, _⟩ | ⟨w, hw, hne⟩
                  · exact nomatch hy
                  · rcases List.mem_cons.mp hw with rfl | hw'
                    · let topU : ℚ := Finset.univ.sup' Finset.univ_nonempty a + 1
                      refine ⟨![topU], ?_, Or.inl hne, ?_⟩
                      · dsimp [topU]; linarith [Finset.le_sup' a (Finset.mem_univ x)]
                      · rw [hfun topU]
                        refine Or.inr ⟨z₂, List.mem_cons_self, ?_⟩
                        have hne_xz₂ : z₂ ≠ x := fun h => hxZ' (h ▸ List.mem_cons_self)
                        simp only [Function.update_self, Function.update_of_ne hne_xz₂]
                        dsimp [topU]; linarith [Finset.le_sup' a (Finset.mem_univ z₂)]
                    · refine ⟨![a x], le_rfl, Or.inr le_rfl, ?_⟩
                      rw [hfun (a x), Function.update_eq_self]
                      exact Or.inr ⟨w, hw', hne⟩
                · rintro ⟨us, hax_le_u, hxz | hu_le_ax, hψu⟩
                  · exact Or.inr ⟨z, List.mem_cons_self, hxz⟩
                  · have hu_eq : us 0 = a x := le_antisymm hu_le_ax hax_le_u
                    have hvec : us = ![a x] := by ext j; rw [Fin.eq_zero j]; exact hu_eq
                    subst hvec
                    rw [hfun (a x), Function.update_eq_self] at hψu
                    rcases hψu with ⟨_, hy, _⟩ | ⟨w, hw, hne⟩
                    · exact nomatch hy
                    · exact Or.inr ⟨w, List.mem_cons_of_mem z hw, hne⟩
          · by_cases hrem_empty : Y' = [] ∧ Z = []
            · rcases hrem_empty with ⟨rfl, rfl⟩
              have heq : {a : Fin n → ℚ | (PpClause.mk x [y] []).Eval a} =
                  {a : Fin n → ℚ |
                    Structure.RelMap (L := PpGenLang) PpGenRel.rMinLe (a ∘ ![x, y, y])} := by
                ext a; simp [PpClause.eval_iff, ppGen_relMap_rMinLe]
              rw [heq]; exact IsPPDefinable.rel (L := PpGenLang) PpGenRel.rMinLe ![x, y, y]
            · have hxY' : x ∉ Y' := fun h => hxY (List.mem_cons_of_mem y h)
              have hψ := ih x Y' Z (by simp at hm ⊢; omega) hxY' hxZ
              let subVar : Fin n → Fin n ⊕ Fin 1 := fun i =>
                if i = x then Sum.inr 0 else Sum.inl i
              have h1 : IsPPDefinable PpGenLang ℚ
                  {w : (Fin n ⊕ Fin 1) → ℚ |
                    Structure.RelMap (L := PpGenLang) PpGenRel.rMinLe
                      (w ∘ ![Sum.inr (0 : Fin 1), Sum.inl x, Sum.inl x])} :=
                IsPPDefinable.rel (L := PpGenLang) PpGenRel.rMinLe
                  ![Sum.inr (0 : Fin 1), Sum.inl x, Sum.inl x]
              have h2 : IsPPDefinable PpGenLang ℚ
                  {w : (Fin n ⊕ Fin 1) → ℚ |
                    Structure.RelMap (L := PpGenLang) PpGenRel.rMinLe
                      (w ∘ ![Sum.inl x, Sum.inl y, Sum.inr (0 : Fin 1)])} :=
                IsPPDefinable.rel (L := PpGenLang) PpGenRel.rMinLe
                  ![Sum.inl x, Sum.inl y, Sum.inr (0 : Fin 1)]
              have h3 : IsPPDefinable PpGenLang ℚ
                  {w : (Fin n ⊕ Fin 1) → ℚ |
                    w ∘ subVar ∈ {a : Fin n → ℚ | (PpClause.mk x Y' Z).Eval a}} :=
                hψ.preimage_comp subVar
              have hcomb := (h1.inter (h2.inter h3)).exists_fin
              convert hcomb using 1
              ext a
              simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ppGen_relMap_rMinLe,
                Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inr,
                Sum.elim_inl, or_self]
              have hfun : ∀ u : ℚ, (Sum.elim a ![u] ∘ subVar) = Function.update a x u := by
                intro u; ext i; by_cases hi : i = x <;> simp [subVar, Function.update, hi]
              constructor
              · intro hc
                have hex_sat : ∀ topU : ℚ, (∀ i : Fin n, a i < topU) →
                    (PpClause.mk x Y' Z).Eval (Function.update a x topU) := by
                  intro topU htop
                  rcases Y' with _ | ⟨y₂, Y''⟩
                  · rcases Z with _ | ⟨z, Z'⟩
                    · exact absurd ⟨rfl, rfl⟩ hrem_empty
                    · refine Or.inr ⟨z, List.mem_cons_self, ?_⟩
                      have hnez : z ≠ x := fun h => hxZ (h ▸ List.mem_cons_self)
                      simp only [Function.update_self, Function.update_of_ne hnez]
                      exact (htop z).ne'
                  · refine Or.inl ⟨y₂, List.mem_cons_self, ?_⟩
                    have hney : y₂ ≠ x := fun h => hxY' (h ▸ List.mem_cons_self)
                    simp only [Function.update_self, Function.update_of_ne hney]
                    exact (htop y₂).le
                rcases hc with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩
                · rcases List.mem_cons.mp hy' with rfl | hy''
                  · let topU : ℚ := Finset.univ.sup' Finset.univ_nonempty a + 1
                    have htop : ∀ i : Fin n, a i < topU := fun i => by
                      dsimp [topU]; linarith [Finset.le_sup' a (Finset.mem_univ i)]
                    refine ⟨![topU], (htop x).le, Or.inl hle, ?_⟩
                    rw [hfun topU]; exact hex_sat topU htop
                  · refine ⟨![a x], le_rfl, Or.inr le_rfl, ?_⟩
                    rw [hfun (a x), Function.update_eq_self]
                    exact Or.inl ⟨y', hy'', hle⟩
                · refine ⟨![a x], le_rfl, Or.inr le_rfl, ?_⟩
                  rw [hfun (a x), Function.update_eq_self]
                  exact Or.inr ⟨z, hz, hne⟩
              · rintro ⟨us, hax_le_u, hay | hu_le_ax, hψu⟩
                · exact Or.inl ⟨y, List.mem_cons_self, hay⟩
                · have hu_eq : us 0 = a x := le_antisymm hu_le_ax hax_le_u
                  have hvec : us = ![a x] := by ext j; rw [Fin.eq_zero j]; exact hu_eq
                  subst hvec
                  rw [hfun (a x), Function.update_eq_self] at hψu
                  rcases hψu with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩
                  · exact Or.inl ⟨y', List.mem_cons_of_mem y hy', hle⟩
                  · exact Or.inr ⟨z, hz, hne⟩
    have hlist : ∀ l : List (PpClause n),
        IsPPDefinable PpGenLang ℚ {a : Fin n → ℚ | ∀ c ∈ l, c.Eval a} := by
      intro l
      induction l with
      | nil =>
        have heq : {a : Fin n → ℚ | ∀ c ∈ ([] : List (PpClause n)), c.Eval a} = Set.univ := by
          ext a; simp
        rw [heq]; exact IsPPDefinable.univ
      | cons c ls ih =>
        have heq : {a : Fin n → ℚ | ∀ d ∈ c :: ls, d.Eval a} =
            {a : Fin n → ℚ | c.Eval a} ∩ {a : Fin n → ℚ | ∀ d ∈ ls, d.Eval a} := by
          ext a; simp
        rw [heq]; exact (hclause c).inter ih
    exact hlist cs
  · intro hdef
    refine ⟨?_, hdef.isPolymorphism (by decide : 1 ≤ 2) isStructurePolymorphism_opPp_ppGen⟩
    rw [isTemporalRelation_iff_orderInvariant]
    intro a b hprof ha
    obtain ⟨α, rfl⟩ := (sameOrderProfile_iff_exists_orderIso a b).mp hprof
    have hα_pol : IsStructurePolymorphism PpGenLang (fun x : Fin 1 → ℚ => α (x 0)) := by
      rw [isStructurePolymorphism_iff_forall_rel]
      intro k r ts hts
      exact (isTemporalStructure_ppGen.definable_rel r).map_orderIso α (hts 0)
    exact hdef.isPolymorphism le_rfl hα_pol (fun _ => a) (fun _ => ha)

example : @IsPPDefinable PpGenLang ℚ ppGenStructure (Fin 3) relJ :=
  (isPolymorphism_opPp_iff_isPPDefinable_ppGen relJ).mp
    ⟨isTemporalRelation_relJ, isPolymorphism_opPp_relJ⟩

end PpGeneratingSet

end PaperLib.Temporal
