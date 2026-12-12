/-
Copyright (c) 2026 Carlos Ortiz Marrero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlos Ortiz Marrero
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Sinan G. Aksoy, Cliff Joslyn, Carlos Ortiz Marrero, Brenda Praggastis, and
   Emilie Purvine, "Hypernetwork science via high-order hypergraph walks", EPJ Data Science 9,
   Article 16 (2020), DOI: https://doi.org/10.1140/epjds/s13688-020-00231-0 (preprint
   arXiv:1906.11295v2). Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, theorems, edge-case refinements, and proofs translated and formalized in Lean 4;
   contributed by co-author Carlos Ortiz Marrero under Apache-2.0. See README.md.
-/
public import Papers.epjds_s13688_020_00231_0.Defs
import Papers.epjds_s13688_020_00231_0.Foundations
import Mathlib.Tactic.NormNum

/-!
# Section 4.4 (Part 2): Unordered `s`-Clustering Bounds and Estrada Hypertriangles

Formalizes `[0, 1]` bounds for `s`-LCC, mean `s`-LCC, and `s`-GCC under unordered motif counting,
non-determinability of `s`-clustering from all `k`-line graphs and the full Gram matrix `SᵀS`, and
the strict one-way implication from `s`-triangles to Estrada bipartite 6-cycles.
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.epjds_s13688_020_00231_0

/-! #### Private helpers for `thm_sclustering_bounds` -/

private lemma tri_wedge_of_perm
    {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ) {a b c : I}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : s ≤ (H.edges a ∩ H.edges b).card)
    (h2 : s ≤ (H.edges b ∩ H.edges c).card)
    (h3 : s ≤ (H.edges c ∩ H.edges a).card)
    (h12 : ¬ (H.edges a ∩ H.edges b ⊆ H.edges b ∩ H.edges c))
    (h21 : ¬ (H.edges b ∩ H.edges c ⊆ H.edges a ∩ H.edges b))
    (h23 : ¬ (H.edges b ∩ H.edges c ⊆ H.edges c ∩ H.edges a))
    (h32 : ¬ (H.edges c ∩ H.edges a ⊆ H.edges b ∩ H.edges c))
    (h31 : ¬ (H.edges c ∩ H.edges a ⊆ H.edges a ∩ H.edges b))
    (h13 : ¬ (H.edges a ∩ H.edges b ⊆ H.edges c ∩ H.edges a)) :
    H.IsSWedgeAt s a s(b, c) ∧ H.IsSWedgeAt s b s(a, c) ∧ H.IsSWedgeAt s c s(a, b) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Unfold `IsSWedgeAt` on `s(b, c)` centered at `a`.
    change b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      s ≤ (H.edges b ∩ H.edges a).card ∧ s ≤ (H.edges a ∩ H.edges c).card ∧
      ¬ (H.edges b ∩ H.edges a ⊆ H.edges a ∩ H.edges c) ∧
      ¬ (H.edges a ∩ H.edges c ⊆ H.edges b ∩ H.edges a)
    refine ⟨hab.symm, hac.symm, hbc, ?_, ?_, ?_, ?_⟩
    · simpa [Finset.inter_comm] using h1
    · simpa [Finset.inter_comm] using h3
    · simpa [Finset.inter_comm] using h13
    · simpa [Finset.inter_comm] using h31
  · -- Unfold `IsSWedgeAt` on `s(a, c)` centered at `b`.
    change a ≠ b ∧ c ≠ b ∧ a ≠ c ∧
      s ≤ (H.edges a ∩ H.edges b).card ∧ s ≤ (H.edges b ∩ H.edges c).card ∧
      ¬ (H.edges a ∩ H.edges b ⊆ H.edges b ∩ H.edges c) ∧
      ¬ (H.edges b ∩ H.edges c ⊆ H.edges a ∩ H.edges b)
    exact ⟨hab, hbc.symm, hac, h1, h2, h12, h21⟩
  · -- Unfold `IsSWedgeAt` on `s(a, b)` centered at `c`.
    change a ≠ c ∧ b ≠ c ∧ a ≠ b ∧
      s ≤ (H.edges a ∩ H.edges c).card ∧ s ≤ (H.edges c ∩ H.edges b).card ∧
      ¬ (H.edges a ∩ H.edges c ⊆ H.edges c ∩ H.edges b) ∧
      ¬ (H.edges c ∩ H.edges b ⊆ H.edges a ∩ H.edges c)
    refine ⟨hac, hbc, hab, ?_, ?_, ?_, ?_⟩
    · simpa [Finset.inter_comm] using h3
    · simpa [Finset.inter_comm] using h2
    · simpa [Finset.inter_comm] using h32
    · simpa [Finset.inter_comm] using h23

private lemma striangle_card_eq_three
    {V I : Type*} [DecidableEq V] [DecidableEq I] (H : Hypergraph V I) (s : ℕ)
    (T : Finset I) (htri : H.IsSTriangleSet s T) : T.card = 3 := by
  rcases htri with ⟨a, b, c, rfl, hab, hbc, hac, _⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma sTriangleCountAt_le_sWedgeCountAt
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) :
    H.sTriangleCountAt s f ≤ H.sWedgeCountAt s f := by
  classical
  unfold Hypergraph.sTriangleCountAt Hypergraph.sWedgeCountAt
  let toWedge : Finset I → Sym2 I := fun T =>
    if h : (T.erase f).card = 2 then
      let hp := Finset.card_eq_two.mp h
      s(hp.choose, hp.choose_spec.choose)
    else s(f, f)
  have htoWedge_spec : ∀ T : Finset I, f ∈ T → H.IsSTriangleSet s T →
      (toWedge T).toFinset = T.erase f ∧ H.IsSWedgeAt s f (toWedge T) := by
    intro T hfT htri
    have hc2 : (T.erase f).card = 2 := by
      rw [Finset.card_erase_of_mem hfT, striangle_card_eq_three H s T htri]
    simp only [toWedge, hc2, ↓reduceDIte]
    let hp := Finset.card_eq_two.mp hc2
    set x := hp.choose
    set y := hp.choose_spec.choose
    have hxy : x ≠ y ∧ T.erase f = {x, y} := hp.choose_spec.choose_spec
    have hsym_finset : s(x, y).toFinset = T.erase f := by
      rw [Sym2.toFinset_mk_eq, hxy.right]
    refine ⟨hsym_finset, ?_⟩
    rcases htri with ⟨a, b, c, rfl, hab, hbc, hac, h1, h2, h3, h12, h21, h23, h32, h31, h13⟩
    obtain ⟨hwa, hwb, hwc⟩ :=
      tri_wedge_of_perm H s hab hbc hac h1 h2 h3 h12 h21 h23 h32 h31 h13
    have hpair_eq : ∀ u v : I, ({x, y} : Finset I) = {u, v} → s(x, y) = s(u, v) := by
      intro u v heq
      have hx : x ∈ ({u, v} : Finset I) := by rw [← heq]; simp
      have hy : y ∈ ({u, v} : Finset I) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy.left
      · rw [hx, hy]
      · rw [hx, hy]; exact Sym2.eq_swap
      · exact absurd (hx.trans hy.symm) hxy.left
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfT
    rcases hfT with rfl | rfl | rfl
    · have her : ({f, b, c} : Finset I).erase f = {b, c} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzf, rfl | rfl | rfl⟩
          · exact absurd rfl hzf
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
      rw [hpair_eq b c (hxy.right.symm.trans her)]
      exact hwa
    · have her : ({a, f, c} : Finset I).erase f = {a, c} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzf, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl hzf
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hab, Or.inl rfl⟩
          · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
      rw [hpair_eq a c (hxy.right.symm.trans her)]
      exact hwb
    · have her : ({a, b, f} : Finset I).erase f = {a, b} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzf, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hzf
        · rintro (rfl | rfl)
          · exact ⟨hac, Or.inl rfl⟩
          · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      rw [hpair_eq a b (hxy.right.symm.trans her)]
      exact hwc
  refine Finset.card_le_card_of_injOn toWedge ?_ ?_
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact (htoWedge_spec T hT.left hT.right).right
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have her : T₁.erase f = T₂.erase f := by
      rw [← (htoWedge_spec T₁ hT₁.left hT₁.right).left,
        ← (htoWedge_spec T₂ hT₂.left hT₂.right).left, heq]
    rw [← Finset.insert_erase hT₁.left, ← Finset.insert_erase hT₂.left, her]

/-- **Section 4.4 (Definition 11 repaired per Erratum E9 & Claim C4.4.7)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
Under unordered motif counting (repairing Erratum E9), for any finite hypergraph `H` and any
`s : ℕ` (in particular `s ≥ 1`):
1. Every `s`-triangle containing `f` yields a distinct `s`-wedge centered at `f`:
   `sTriangleCountAt s f ≤ sWedgeCountAt s f`.
2. Globally, `3 * sTriangleCount s ≤ sWedgeCount s`.
3. `s-LCC(f) ∈ [0, 1]` for every `f`, mean `s-LCC ∈ [0, 1]`, and `s-GCC(H) ∈ [0, 1]`. -/
theorem thm_sclustering_bounds
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) :
    (∀ f : I, H.sTriangleCountAt s f ≤ H.sWedgeCountAt s f) ∧
    3 * H.sTriangleCount s ≤ H.sWedgeCount s ∧
    (∀ f : I, 0 ≤ H.sLCC s f ∧ H.sLCC s f ≤ 1) ∧
    (0 ≤ H.meanSLCC s ∧ H.meanSLCC s ≤ 1) ∧
    (0 ≤ H.sGCC s ∧ H.sGCC s ≤ 1) := by
  classical
  have h_le_at : ∀ f : I, H.sTriangleCountAt s f ≤ H.sWedgeCountAt s f :=
    sTriangleCountAt_le_sWedgeCountAt H s
  have h_double : 3 * H.sTriangleCount s = ∑ f : I, H.sTriangleCountAt s f := by
    let tris := Finset.univ.filter fun T : Finset I => H.IsSTriangleSet s T
    have h_lhs : ∑ f : I, H.sTriangleCountAt s f =
        ∑ f : I, ∑ T ∈ tris, if f ∈ T then 1 else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold Hypergraph.sTriangleCountAt
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext T
      simp [tris, and_comm]
    rw [h_lhs, Finset.sum_comm]
    have h_inner : ∀ T ∈ tris, (∑ f : I, if f ∈ T then 1 else 0) = 3 := by
      intro T hT
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact striangle_card_eq_three H s T (Finset.mem_filter.mp hT).right
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have h_global : 3 * H.sTriangleCount s ≤ H.sWedgeCount s := by
    rw [h_double]
    exact Finset.sum_le_sum fun f _ => h_le_at f
  have h_lcc : ∀ f : I, 0 ≤ H.sLCC s f ∧ H.sLCC s f ≤ 1 := by
    intro f
    unfold Hypergraph.sLCC
    split_ifs with h0
    · norm_num
    · have hpos : (0 : ℝ) < (H.sWedgeCountAt s f : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), ?_⟩
      rw [div_le_one hpos]
      exact_mod_cast h_le_at f
  have h_mlcc : 0 ≤ H.meanSLCC s ∧ H.meanSLCC s ≤ 1 := by
    unfold Hypergraph.meanSLCC
    dsimp only
    split_ifs with h0
    · norm_num
    · have hpos : (0 : ℝ) < (Fintype.card (H.EsType s) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      constructor
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos))
          (Finset.sum_nonneg fun f _ => (h_lcc f.val).left)
      · have hsum_le : (∑ f : H.EsType s, H.sLCC s f.val) ≤ (Fintype.card (H.EsType s) : ℝ) := by
          calc (∑ f : H.EsType s, H.sLCC s f.val)
              ≤ ∑ _f : H.EsType s, (1 : ℝ) := Finset.sum_le_sum fun f _ => (h_lcc f.val).right
            _ = (Fintype.card (H.EsType s) : ℝ) := by simp
        calc (Fintype.card (H.EsType s) : ℝ)⁻¹ * ∑ f : H.EsType s, H.sLCC s f.val
            ≤ (Fintype.card (H.EsType s) : ℝ)⁻¹ * (Fintype.card (H.EsType s) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hpos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  have h_gcc : 0 ≤ H.sGCC s ∧ H.sGCC s ≤ 1 := by
    unfold Hypergraph.sGCC
    split_ifs with h0
    · norm_num
    · have hpos : (0 : ℝ) < (H.sWedgeCount s : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      refine ⟨div_nonneg (by positivity) (le_of_lt hpos), ?_⟩
      rw [div_le_one hpos]
      exact_mod_cast h_global
  exact ⟨h_le_at, h_global, h_lcc, h_mlcc, h_gcc⟩

/-! #### Private helpers for `thm_clustering_not_determined_by_gram` -/

private def blockSet (s : ℕ) (B : Finset ℕ) : Finset (Fin (6 * s)) :=
  Finset.univ.filter fun v : Fin (6 * s) => v.val / s ∈ B

private lemma blockSet_card (s : ℕ) (hs : 1 ≤ s) (B : Finset ℕ) (hB : ∀ b ∈ B, b < 6) :
    (blockSet s B).card = B.card * s := by
  have hblk_card : ∀ b : ℕ, b < 6 → (blockSet s {b}).card = s := by
    intro b hb
    have hbij : (Finset.univ : Finset (Fin s)).card = (blockSet s {b}).card := by
      refine Finset.card_bij
        (fun (r : Fin s) _ => (⟨b * s + r.val, by nlinarith [r.isLt]⟩ : Fin (6 * s)))
        ?_ ?_ ?_
      · intro r _
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [mul_comm b s, Nat.mul_add_div (by omega : 0 < s), Nat.div_eq_of_lt r.isLt, add_zero]
      · intro r₁ _ r₂ _ h
        have hv : b * s + r₁.val = b * s + r₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro v hv
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hv
        refine ⟨⟨v.val % s, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩
        have hdiv := Nat.div_add_mod v.val s
        rw [hv, mul_comm] at hdiv
        exact hdiv
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hunion : blockSet s B = B.biUnion (fun b => blockSet s {b}) := by
    ext v
    simp [blockSet]
  rw [hunion, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun b hb => hblk_card b (hB b hb)), Finset.sum_const, smul_eq_mul]
  · intro b₁ _ b₂ _ hne
    -- Unfold `PairwiseDisjoint` predicate to `Disjoint` on block sets.
    change Disjoint (blockSet s {b₁}) (blockSet s {b₂})
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

private lemma blockSet_inter (s : ℕ) (B₁ B₂ : Finset ℕ) :
    blockSet s B₁ ∩ blockSet s B₂ = blockSet s (B₁ ∩ B₂) := by
  ext v
  simp [blockSet]

private lemma blockSet_subset_iff (s : ℕ) (hs : 1 ≤ s) (B₁ B₂ : Finset ℕ)
    (hB₁ : ∀ b ∈ B₁, b < 6) : blockSet s B₁ ⊆ blockSet s B₂ ↔ B₁ ⊆ B₂ := by
  constructor
  · intro hsub b hb
    let v : Fin (6 * s) := ⟨b * s, by have := hB₁ b hb; nlinarith⟩
    have hv1 : v ∈ blockSet s B₁ := by
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, v]
      rw [Nat.mul_div_left b (by omega : 0 < s)]
      exact hb
    have hv2 := hsub hv1
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, v] at hv2
    rwa [Nat.mul_div_left b (by omega : 0 < s)] at hv2
  · intro hsub v hv
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hsub hv

private def gramBlocks1 : Fin 3 → Finset ℕ
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4}
  | 2 => {2, 3, 4}

private def gramBlocks2 : Fin 3 → Finset ℕ
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4}
  | 2 => {0, 2, 5}

private lemma gramBlocks1_lt (i : Fin 3) : ∀ b ∈ gramBlocks1 i, b < 6 := by
  fin_cases i <;> decide

private lemma gramBlocks2_lt (i : Fin 3) : ∀ b ∈ gramBlocks2 i, b < 6 := by
  fin_cases i <;> decide

private lemma fin3_exhaustive {f a b : Fin 3} (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b)
    (x : Fin 3) : x = f ∨ x = a ∨ x = b := by
  have hcard3 : ({f, a, b} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hfa, hfb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  have hequniv : ({f, a, b} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard3]; decide)
  have hm : x ∈ ({f, a, b} : Finset (Fin 3)) := by rw [hequniv]; exact Finset.mem_univ x
  simpa using hm

private lemma gram_counterexample_H1_counts (s : ℕ) (hs : 1 ≤ s) :
    let H₁ : Hypergraph (Fin (6 * s)) (Fin 3) := ⟨fun i => blockSet s (gramBlocks1 i)⟩
    H₁.sWedgeCount s = 3 ∧ H₁.sWedgeCountAt s 0 = 1 ∧
      H₁.sTriangleCount s = 1 ∧ H₁.sTriangleCountAt s 0 = 1 := by
  classical
  intro H₁
  have hH1_inter_ge : ∀ i j : Fin 3, s ≤ (H₁.edges i ∩ H₁.edges j).card := by
    intro i j
    simp only [H₁, blockSet_inter]
    rw [blockSet_card s hs (gramBlocks1 i ∩ gramBlocks1 j)
      (fun b hb => gramBlocks1_lt i b (Finset.mem_inter.mp hb).left)]
    have hc : 1 ≤ (gramBlocks1 i ∩ gramBlocks1 j).card := by fin_cases i <;> fin_cases j <;> decide
    nlinarith
  have hH1_nsub : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ¬ (H₁.edges i ∩ H₁.edges j ⊆ H₁.edges j ∩ H₁.edges k) := by
    intro i j k hij hjk hik
    simp only [H₁, blockSet_inter]
    rw [blockSet_subset_iff s hs _ _ (fun b hb => gramBlocks1_lt i b (Finset.mem_inter.mp hb).left)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | (exfalso; exact hij rfl) | (exfalso; exact hjk rfl)
            | (exfalso; exact hik rfl) | decide
  have hH1_w_at : ∀ f a b : Fin 3, f ≠ a → f ≠ b → a ≠ b →
      H₁.sWedgeCountAt s f = 1 ∧ H₁.sTriangleCountAt s f = 1 := by
    intro f a b hfa hfb hab
    have h_all : ∀ x : Fin 3, x = f ∨ x = a ∨ x = b := fin3_exhaustive hfa hfb hab
    have hw_ab : H₁.IsSWedgeAt s f s(a, b) := by
      -- Unfold `IsSWedgeAt` on `s(a, b)` centered at `f`.
      change a ≠ f ∧ b ≠ f ∧ a ≠ b ∧
        s ≤ (H₁.edges a ∩ H₁.edges f).card ∧ s ≤ (H₁.edges f ∩ H₁.edges b).card ∧
        ¬ (H₁.edges a ∩ H₁.edges f ⊆ H₁.edges f ∩ H₁.edges b) ∧
        ¬ (H₁.edges f ∩ H₁.edges b ⊆ H₁.edges a ∩ H₁.edges f)
      refine ⟨hfa.symm, hfb.symm, hab, hH1_inter_ge a f, hH1_inter_ge f b,
        hH1_nsub a f b hfa.symm hfb hab, ?_⟩
      simpa [Finset.inter_comm] using hH1_nsub b f a hfb.symm hfa hab.symm
    have ht_set : H₁.IsSTriangleSet s {f, a, b} := by
      refine ⟨f, a, b, rfl, hfa, hab, hfb,
        hH1_inter_ge f a, hH1_inter_ge a b, hH1_inter_ge b f,
        hH1_nsub f a b hfa hab hfb, ?_,
        hH1_nsub a b f hab hfb.symm hfa.symm, ?_,
        hH1_nsub b f a hfb.symm hfa hab.symm, ?_⟩
      · simpa [Finset.inter_comm] using hH1_nsub b a f hab.symm hfa.symm hfb.symm
      · simpa [Finset.inter_comm] using hH1_nsub f b a hfb hab.symm hfa
      · simpa [Finset.inter_comm] using hH1_nsub a f b hfa.symm hfb hab
    constructor
    · unfold Hypergraph.sWedgeCountAt
      have heq : (Finset.univ.filter fun p : Sym2 (Fin 3) => H₁.IsSWedgeAt s f p) = {s(a, b)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hp
          refine Sym2.inductionOn p (fun x y hp => ?_) hp
          rcases hp with ⟨hxf, hyf, hxy, _⟩
          rcases h_all x with rfl | rfl | rfl
          · exact absurd rfl hxf
          · rcases h_all y with rfl | rfl | rfl
            · exact absurd rfl hyf
            · exact absurd rfl hxy
            · rfl
          · rcases h_all y with rfl | rfl | rfl
            · exact absurd rfl hyf
            · exact Sym2.eq_swap
            · exact absurd rfl hxy
        · rintro rfl; exact hw_ab
      simpa using congrArg Finset.card heq
    · unfold Hypergraph.sTriangleCountAt
      have heq : (Finset.univ.filter fun T : Finset (Fin 3) =>
          f ∈ T ∧ H₁.IsSTriangleSet s T) = {{f, a, b}} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, x, y, z, rfl, hxy, hyz, hxz, _⟩
          have hsub : ({x, y, z} : Finset (Fin 3)) ⊆ {f, a, b} := by
            intro u _; rcases h_all u with rfl | rfl | rfl <;> simp
          have hc1 : ({x, y, z} : Finset (Fin 3)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
          have hc2 : ({f, a, b} : Finset (Fin 3)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hfa, hfb]),
              Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
        · rintro rfl; exact ⟨by simp, ht_set⟩
      simpa using congrArg Finset.card heq
  have hH1_w0 := hH1_w_at 0 1 2 (by decide) (by decide) (by decide)
  have hH1_w1 := hH1_w_at 1 0 2 (by decide) (by decide) (by decide)
  have hH1_w2 := hH1_w_at 2 0 1 (by decide) (by decide) (by decide)
  have hH1_wtot : H₁.sWedgeCount s = 3 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [Hypergraph.sWedgeCount, hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hH1_w0.left, hH1_w1.left, hH1_w2.left]
    norm_num
  have hH1_tri : H₁.sTriangleCount s = 1 := by
    unfold Hypergraph.sTriangleCount
    have heq : (Finset.univ.filter fun T : Finset (Fin 3) => H₁.IsSTriangleSet s T) =
        {Finset.univ} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, y, z, rfl, hxy, hyz, hxz, _⟩
        have hc : ({x, y, z} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
        exact Finset.eq_univ_of_card _ (by simpa using hc)
      · rintro rfl
        have h012 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [h012]
        refine ⟨0, 1, 2, rfl, by decide, by decide, by decide,
          hH1_inter_ge 0 1, hH1_inter_ge 1 2, hH1_inter_ge 2 0,
          hH1_nsub 0 1 2 (by decide) (by decide) (by decide), ?_,
          hH1_nsub 1 2 0 (by decide) (by decide) (by decide), ?_,
          hH1_nsub 2 0 1 (by decide) (by decide) (by decide), ?_⟩
        · simpa [Finset.inter_comm] using hH1_nsub 2 1 0 (by decide) (by decide) (by decide)
        · simpa [Finset.inter_comm] using hH1_nsub 0 2 1 (by decide) (by decide) (by decide)
        · simpa [Finset.inter_comm] using hH1_nsub 1 0 2 (by decide) (by decide) (by decide)
    simpa using congrArg Finset.card heq
  exact ⟨hH1_wtot, hH1_w0.left, hH1_tri, hH1_w0.right⟩

private lemma gram_counterexample_H2_counts (s : ℕ) (hs : 1 ≤ s) :
    let H₂ : Hypergraph (Fin (6 * s)) (Fin 3) := ⟨fun i => blockSet s (gramBlocks2 i)⟩
    H₂.sWedgeCount s = 1 ∧ H₂.sWedgeCountAt s 0 = 1 ∧
      H₂.sTriangleCount s = 0 ∧ H₂.sTriangleCountAt s 0 = 0 := by
  classical
  intro H₂
  have hH2_inter_ge : ∀ i j : Fin 3, s ≤ (H₂.edges i ∩ H₂.edges j).card := by
    intro i j
    simp only [H₂, blockSet_inter]
    rw [blockSet_card s hs (gramBlocks2 i ∩ gramBlocks2 j)
      (fun b hb => gramBlocks2_lt i b (Finset.mem_inter.mp hb).left)]
    have hc : 1 ≤ (gramBlocks2 i ∩ gramBlocks2 j).card := by fin_cases i <;> fin_cases j <;> decide
    nlinarith
  have hH2_sub_12_01 : H₂.edges 1 ∩ H₂.edges 2 ⊆ H₂.edges 0 ∩ H₂.edges 1 := by
    simp only [H₂, blockSet_inter]
    rw [blockSet_subset_iff s hs _ _ (fun b hb => gramBlocks2_lt 1 b (Finset.mem_inter.mp hb).left)]
    decide
  have hH2_sub_12_02 : H₂.edges 1 ∩ H₂.edges 2 ⊆ H₂.edges 0 ∩ H₂.edges 2 := by
    simp only [H₂, blockSet_inter]
    rw [blockSet_subset_iff s hs _ _ (fun b hb => gramBlocks2_lt 1 b (Finset.mem_inter.mp hb).left)]
    decide
  have hH2_w0 : H₂.sWedgeCountAt s 0 = 1 := by
    have hw0 : H₂.IsSWedgeAt s 0 s(1, 2) := by
      -- Unfold `IsSWedgeAt` on `s(1, 2)` centered at `0`.
      change (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧
        s ≤ (H₂.edges 1 ∩ H₂.edges 0).card ∧ s ≤ (H₂.edges 0 ∩ H₂.edges 2).card ∧
        ¬ (H₂.edges 1 ∩ H₂.edges 0 ⊆ H₂.edges 0 ∩ H₂.edges 2) ∧
        ¬ (H₂.edges 0 ∩ H₂.edges 2 ⊆ H₂.edges 1 ∩ H₂.edges 0)
      refine ⟨by decide, by decide, by decide, hH2_inter_ge 1 0, hH2_inter_ge 0 2, ?_, ?_⟩
      · simp only [H₂, blockSet_inter]
        rw [blockSet_subset_iff s hs _ _
          (fun b hb => gramBlocks2_lt 1 b (Finset.mem_inter.mp hb).left)]
        decide
      · simp only [H₂, blockSet_inter]
        rw [blockSet_subset_iff s hs _ _
          (fun b hb => gramBlocks2_lt 0 b (Finset.mem_inter.mp hb).left)]
        decide
    unfold Hypergraph.sWedgeCountAt
    have heq : (Finset.univ.filter fun p : Sym2 (Fin 3) => H₂.IsSWedgeAt s 0 p) = {s(1, 2)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        refine Sym2.inductionOn p (fun x y hp => ?_) hp
        rcases hp with ⟨hx0, hy0, hxy, _⟩
        fin_cases x <;> fin_cases y
        · exact absurd rfl hx0
        · exact absurd rfl hx0
        · exact absurd rfl hx0
        · exact absurd rfl hy0
        · exact absurd rfl hxy
        · rfl
        · exact absurd rfl hy0
        · exact Sym2.eq_swap
        · exact absurd rfl hxy
      · rintro rfl; exact hw0
    simpa using congrArg Finset.card heq
  have hH2_w1 : H₂.sWedgeCountAt s 1 = 0 := by
    unfold Hypergraph.sWedgeCountAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    refine Sym2.inductionOn p (fun x y hp => ?_) hp
    rcases hp with ⟨hx1, hy1, hxy, _, _, hns1, hns2⟩
    fin_cases x <;> fin_cases y
    · exact hxy rfl
    · exact hy1 rfl
    · exact hns2 hH2_sub_12_01
    · exact hx1 rfl
    · exact hx1 rfl
    · exact hx1 rfl
    · exact hns1 (by simpa [Finset.inter_comm] using hH2_sub_12_01)
    · exact hy1 rfl
    · exact hxy rfl
  have hH2_w2 : H₂.sWedgeCountAt s 2 = 0 := by
    unfold Hypergraph.sWedgeCountAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    refine Sym2.inductionOn p (fun x y hp => ?_) hp
    rcases hp with ⟨hx2, hy2, hxy, _, _, hns1, hns2⟩
    fin_cases x <;> fin_cases y
    · exact hxy rfl
    · exact hns2 (by simpa [Finset.inter_comm] using hH2_sub_12_02)
    · exact hy2 rfl
    · exact hns1 (by simpa [Finset.inter_comm] using hH2_sub_12_02)
    · exact hxy rfl
    · exact hy2 rfl
    · exact hx2 rfl
    · exact hx2 rfl
    · exact hx2 rfl
  have hH2_wtot : H₂.sWedgeCount s = 1 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [Hypergraph.sWedgeCount, hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hH2_w0, hH2_w1, hH2_w2]
    rfl
  have hH2_no_tri : ∀ T : Finset (Fin 3), ¬ H₂.IsSTriangleSet s T := by
    rintro T ⟨a, b, c, _, hab, hbc, hac, _, _, _, h1, h2, h3, h4, h5, h6⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exact hab rfl) | (exact hbc rfl) | (exact hac rfl)
            | (exact h2 (by simpa [Finset.inter_comm] using hH2_sub_12_01))
            | (exact h1 (by simpa [Finset.inter_comm] using hH2_sub_12_01))
            | (exact h4 (by simpa [Finset.inter_comm] using hH2_sub_12_02))
  have hH2_tri : H₂.sTriangleCount s = 0 := by
    unfold Hypergraph.sTriangleCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _; exact hH2_no_tri T
  have hH2_tri0 : H₂.sTriangleCountAt s 0 = 0 := by
    unfold Hypergraph.sTriangleCountAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ h; exact hH2_no_tri T h.right
  exact ⟨hH2_wtot, hH2_w0, hH2_tri, hH2_tri0⟩

/-- **Section 4.4 (Graph case & equivalence, Claim C4.4.4)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
For EVERY `s ≥ 1`, hypergraph `s`-clustering coefficients cannot be determined from the `s`-line
graphs `L_k(H)` (or even from the full edge-intersection Gram matrix `Sᵀ * S`): there exist finite
hypergraphs `H₁, H₂` with identical `Sᵀ * S` and isomorphic `k`-line graphs `L_k` for all `k : ℕ`,
both having strictly positive `s`-wedge denominators (so neither touches any `0 / 0` fallback),
yet `H₁.sGCC s = 1`, `H₂.sGCC s = 0`, `H₁.sLCC s 0 = 1`, and `H₂.sLCC s 0 = 0`. -/
theorem thm_clustering_not_determined_by_gram (s : ℕ) (hs : 1 ≤ s) :
    ∃ H₁ H₂ : Hypergraph (Fin (6 * s)) (Fin 3),
      H₁.incidenceMatrixᵀ * H₁.incidenceMatrix = H₂.incidenceMatrixᵀ * H₂.incidenceMatrix ∧
      (∀ k : ℕ, Nonempty (H₁.sLineGraph k ≃g H₂.sLineGraph k)) ∧
      0 < H₁.sWedgeCount s ∧ 0 < H₁.sWedgeCountAt s 0 ∧
      0 < H₂.sWedgeCount s ∧ 0 < H₂.sWedgeCountAt s 0 ∧
      H₁.sGCC s = 1 ∧ H₂.sGCC s = 0 ∧
      H₁.sLCC s 0 = 1 ∧ H₂.sLCC s 0 = 0 := by
  let H₁ : Hypergraph (Fin (6 * s)) (Fin 3) := ⟨fun i => blockSet s (gramBlocks1 i)⟩
  let H₂ : Hypergraph (Fin (6 * s)) (Fin 3) := ⟨fun i => blockSet s (gramBlocks2 i)⟩
  have h_inter_card_eq : ∀ i j : Fin 3, (H₁.edges i ∩ H₁.edges j).card =
      (H₂.edges i ∩ H₂.edges j).card := by
    intro i j
    simp only [H₁, H₂, blockSet_inter]
    rw [blockSet_card s hs (gramBlocks1 i ∩ gramBlocks1 j)
          (fun b hb => gramBlocks1_lt i b (Finset.mem_inter.mp hb).left),
        blockSet_card s hs (gramBlocks2 i ∩ gramBlocks2 j)
          (fun b hb => gramBlocks2_lt i b (Finset.mem_inter.mp hb).left)]
    congr 1
    fin_cases i <;> fin_cases j <;> decide
  have h_edge_card_eq : ∀ i : Fin 3, (H₁.edges i).card = (H₂.edges i).card := fun i => by
    simpa using h_inter_card_eq i i
  have h_gram : H₁.incidenceMatrixᵀ * H₁.incidenceMatrix =
      H₂.incidenceMatrixᵀ * H₂.incidenceMatrix := by
    ext i j
    rw [(thm_weighted_line_graph_gram H₁).left i j, (thm_weighted_line_graph_gram H₂).left i j]
    exact h_inter_card_eq i j
  have h_line_iso : ∀ k : ℕ, Nonempty (H₁.sLineGraph k ≃g H₂.sLineGraph k) := fun k =>
    ⟨{ toEquiv := Equiv.subtypeEquivRight fun i => by rw [h_edge_card_eq i]
       map_rel_iff' := by
         intro a b
         simp only [Hypergraph.sLineGraph, Equiv.subtypeEquivRight_apply_coe, h_inter_card_eq] }⟩
  obtain ⟨hH1_wtot, hH1_w0, hH1_tri, hH1_tri0⟩ :
      H₁.sWedgeCount s = 3 ∧ H₁.sWedgeCountAt s 0 = 1 ∧
      H₁.sTriangleCount s = 1 ∧ H₁.sTriangleCountAt s 0 = 1 :=
    gram_counterexample_H1_counts s hs
  obtain ⟨hH2_wtot, hH2_w0, hH2_tri, hH2_tri0⟩ :
      H₂.sWedgeCount s = 1 ∧ H₂.sWedgeCountAt s 0 = 1 ∧
      H₂.sTriangleCount s = 0 ∧ H₂.sTriangleCountAt s 0 = 0 :=
    gram_counterexample_H2_counts s hs
  refine ⟨H₁, H₂, h_gram, h_line_iso, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp [Hypergraph.sGCC, hH1_wtot, hH1_tri]
  · simp [Hypergraph.sGCC, hH2_wtot, hH2_tri]
  · simp [Hypergraph.sLCC, hH1_w0, hH1_tri0]
  · simp [Hypergraph.sLCC, hH2_w0, hH2_tri0]

/-- **Section 4.4 (Estrada comparison, Claim C4.4.9 forward direction)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
Every `s`-triangle in `H` (for any `s : ℕ`, in particular `s ≥ 1`) implies the existence of an
Estrada hypertriangle (an alternating 6-cycle in `B(H)` of 3 distinct vertices and 3 distinct
hyperedges). -/
theorem thm_striangle_implies_estrada
    {V I : Type*} [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (T : Finset I)
    (htri : H.IsSTriangleSet s T) :
    H.HasEstradaHypertriangle := by
  rcases htri with ⟨a, b, c, _, hab, hbc, hac, _, _, _, h1, _, h2, _, h3, _⟩
  obtain ⟨u₁, hu₁_in, hu₁_not⟩ := Finset.not_subset.mp h1
  obtain ⟨u₂, hu₂_in, hu₂_not⟩ := Finset.not_subset.mp h2
  obtain ⟨u₃, hu₃_in, hu₃_not⟩ := Finset.not_subset.mp h3
  have hu12 : u₁ ≠ u₂ := fun h => hu₁_not (h ▸ hu₂_in)
  have hu23 : u₂ ≠ u₃ := fun h => hu₂_not (h ▸ hu₃_in)
  have hu13 : u₁ ≠ u₃ := fun h => hu₃_not (h ▸ hu₁_in)
  rw [Finset.mem_inter] at hu₁_in hu₂_in hu₃_in
  exact ⟨u₁, u₂, u₃, a, b, c, hu12, hu23, hu13, hab, hbc, hac,
    hu₁_in.left, hu₁_in.right, hu₂_in.left, hu₂_in.right, hu₃_in.left, hu₃_in.right⟩

/-- **Section 4.4 (Estrada comparison, Claim C4.4.9 converse falsity)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
The converse of `thm_striangle_implies_estrada` fails even for simple (duplicate-free, twin-free)
hypergraphs: there exists a finite hypergraph `H` with injective `H.edges` and `H.dual.edges`
containing an Estrada hypertriangle such that neither `H` nor its dual `H*` contains an `s`-triangle
for any `s : ℕ`. -/
theorem thm_estrada_not_implies_striangle :
    ∃ H : Hypergraph (Fin 3) (Fin 3),
      Function.Injective H.edges ∧
      Function.Injective H.dual.edges ∧
      H.HasEstradaHypertriangle ∧
      (∀ (s : ℕ) (T : Finset (Fin 3)), ¬ H.IsSTriangleSet s T ∧ ¬ H.dual.IsSTriangleSet s T) := by
  let H : Hypergraph (Fin 3) (Fin 3) := ⟨fun i =>
    match i with
    | 0 => {0, 1, 2}
    | 1 => {0, 1}
    | 2 => {1, 2}⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | rfl | (exfalso; revert huv; dsimp only [H, Hypergraph.dual]; decide)
  · exact ⟨0, 1, 2, 0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro s T
    constructor
    · rintro ⟨a, b, c, _, hab, hbc, hac, _, _, _, h1, h2, _, h4, _, _⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; exact hab rfl)
        | (exfalso; exact hbc rfl)
        | (exfalso; exact hac rfl)
        | (exact h1 (by decide))
        | (exact h2 (by decide))
        | (exact h4 (by decide))
    · rintro ⟨a, b, c, _, hab, hbc, hac, _, _, _, h1, h2, _, h4, _, _⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; exact hab rfl)
        | (exfalso; exact hbc rfl)
        | (exfalso; exact hac rfl)
        | (exact h1 (by dsimp only [H, Hypergraph.dual]; decide))
        | (exact h2 (by dsimp only [H, Hypergraph.dual]; decide))
        | (exact h4 (by dsimp only [H, Hypergraph.dual]; decide))

end Papers.epjds_s13688_020_00231_0
end
end
