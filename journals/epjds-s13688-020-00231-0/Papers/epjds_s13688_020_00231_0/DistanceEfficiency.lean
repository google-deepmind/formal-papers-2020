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
import Papers.epjds_s13688_020_00231_0.SWalks
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum

/-!
# Section 4.3: Extended `s`-Distance, Efficiency, Harmonic Closeness, and Non-Monotonicity

Formalizes Proposition 1 (`s`-distance as an extended metric equal to `(L_s(H)).edist`),
disconnected-hypergraph collapse of Definition 8 measures, `[0, 1]` bounds and mean identity for
average `s`-efficiency and harmonic `s`-closeness, and non-monotonicity of diameter and efficiency
as `s` increases.
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Section 4.3: Extended `s`-Distance, Efficiency, Closeness, and Non-Monotonicity -/

/-- **Section 4.3 (Proposition 1 repaired per Erratum E5 & Claim C4.3.2)**
(EPJ Data Science 9, Art. 16, Sec. 4.3).
For any hypergraph `H` and any `s : ℕ` (in particular `s ≥ 1`):
1. `H.sDist s` on `E_s` coincides with extended graph distance `(H.sLineGraph s).edist` on `L_s(H)`.
2. `(E_s, d_s)` satisfies the extended metric space (`ℕ∞`) axioms: definiteness
   (`d_s(a, b) = 0 ↔ a = b`), symmetry (`d_s(a, b) = d_s(b, a)`), and the triangle inequality
   (`d_s(a, c) ≤ d_s(a, b) + d_s(b, c)`).
3. `d_s(a, b)` is finite (`≠ ⊤`) iff `a` and `b` are `s`-reachable (hence `d_s` is finite everywhere
   iff `H` is `s`-connected).
4. `s`-distance is monotone in `s`: for `s' ≤ s` and `a, b ∈ E_s`, `d_{s'}(a, b) ≤ d_s(a, b)`. -/
theorem thm_sdist_emetric_and_linegraph_eq
    {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ) :
    (∀ a b : H.EsType s, H.sDist s a b = (H.sLineGraph s).edist a b) ∧
    (∀ a b : H.EsType s, H.sDist s a b = 0 ↔ a = b) ∧
    (∀ a b : H.EsType s, H.sDist s a b = H.sDist s b a) ∧
    (∀ a b c : H.EsType s, H.sDist s a c ≤ H.sDist s a b + H.sDist s b c) ∧
    (∀ a b : H.EsType s, H.sDist s a b ≠ ⊤ ↔ H.SReachable s a.val b.val) ∧
    (∀ (s' : ℕ) (hss : s' ≤ s) (a b : H.EsType s),
      H.sDist s' ⟨a.val, le_trans hss a.property⟩ ⟨b.val, le_trans hss b.property⟩ ≤
        H.sDist s a b) := by
  have heq_edist : ∀ a b : H.EsType s, H.sDist s a b = (H.sLineGraph s).edist a b := by
    intro a b
    rw [Hypergraph.sDist, SimpleGraph.edist_eq_sInf]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨sWalkEquivLineWalk H s a b w, by rw [sWalkEquivLineWalk_length]⟩
    · rintro ⟨p, rfl⟩
      refine ⟨(sWalkEquivLineWalk H s a b).symm p, ?_⟩
      have hlen := sWalkEquivLineWalk_length H s a b ((sWalkEquivLineWalk H s a b).symm p)
      rw [Equiv.apply_symm_apply] at hlen
      rw [hlen]
  refine ⟨heq_edist, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [heq_edist a b, SimpleGraph.edist_eq_zero_iff]
  · intro a b
    rw [heq_edist a b, heq_edist b a, SimpleGraph.edist_comm]
  · intro a b c
    rw [heq_edist a c, heq_edist a b, heq_edist b c]
    exact SimpleGraph.edist_triangle
  · intro a b
    obtain ⟨_, _, hreach, _, _, _⟩ := thm_swalk_equiv_slinegraph H s
    rw [heq_edist a b, hreach a b]
    exact ⟨SimpleGraph.reachable_of_edist_ne_top,
      fun hr htop => by
        obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
        rw [htop] at hp
        exact ENat.natCast_ne_top _ hp⟩
  · intro s' hss a b
    rw [Hypergraph.sDist, Hypergraph.sDist]
    refine sInf_le_sInf ?_
    rintro d ⟨w, rfl⟩
    let w' : H.SWalk s' a.val b.val :=
      { nodes := w.nodes
        head_eq := w.head_eq
        last_eq := w.last_eq
        start_large := le_trans hss w.start_large
        step_adj := w.step_adj.imp fun {_ _} h => ⟨h.left, le_trans hss h.right⟩ }
    exact ⟨w', rfl⟩

/-- **Section 4.3 (Definition 8 & Claim C4.3.4)**
(EPJ Data Science 9, Art. 16, Sec. 4.3).
If `H` is not `s`-connected (i.e., `E_s` splits into at least two `s`-components), then in
Definition 8 every hyperedge in `E_s` has infinite `s`-eccentricity, `s`-diameter = `s`-radius =
average `s`-distance = `∞`, and every hyperedge in `E_s` has `s`-closeness centrality `0`. -/
theorem thm_disconnected_def8_collapse
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (hdisc : ¬ H.IsSConnected s) :
    (∀ f : H.EsType s, H.sEccentricity s f = ⊤) ∧
    H.sDiameter s = ⊤ ∧
    H.sRadius s = ⊤ ∧
    H.sAvgDist s = ⊤ ∧
    (∀ f : H.EsType s, H.sCloseness s f = 0) := by
  obtain ⟨_, hequiv, _, _, _, _⟩ := thm_swalk_equiv_slinegraph H s
  obtain ⟨_, _, _, _, hfin, _⟩ := thm_sdist_emetric_and_linegraph_eq H s
  have hex : ∃ a b : H.EsType s, ¬ H.SReachable s a.val b.val := by
    by_contra h
    push Not at h
    apply hdisc
    exact ⟨Set.Subset.refl _, fun f hf g hg => h ⟨f, hf⟩ ⟨g, hg⟩⟩
  obtain ⟨a, b, hab_nr⟩ := hex
  have hab_ne : a ≠ b := fun h => hab_nr (h ▸ hequiv.refl a)
  have hcard_ge2 : 2 ≤ Fintype.card (H.EsType s) := by
    have hsub : ({a, b} : Finset (H.EsType s)).card ≤ Fintype.card (H.EsType s) :=
      Finset.card_le_univ _
    rw [Finset.card_pair hab_ne] at hsub
    exact hsub
  have hecc : ∀ f : H.EsType s, H.sEccentricity s f = ⊤ := by
    intro f
    have hfg : ∃ g : H.EsType s, ¬ H.SReachable s f.val g.val := by
      by_cases hfa : H.SReachable s f.val a.val
      · refine ⟨b, fun hfb => hab_nr (hequiv.trans (hequiv.symm hfa) hfb)⟩
      · exact ⟨a, hfa⟩
    obtain ⟨g, hfg_nr⟩ := hfg
    have htop : H.sDist s f g = ⊤ := by
      by_contra hne
      exact hfg_nr ((hfin f g).mp hne)
    apply eq_top_iff.mpr
    rw [← htop]
    exact Finset.le_sup (f := fun g : H.EsType s => H.sDist s f g) (Finset.mem_univ g)
  have hdiam : H.sDiameter s = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hecc a]
    exact Finset.le_sup (f := fun f : H.EsType s => H.sEccentricity s f) (Finset.mem_univ a)
  have hrad : H.sRadius s = ⊤ := by
    unfold Hypergraph.sRadius
    rw [Finset.inf_eq_top_iff]
    intro f _
    exact hecc f
  have havg : H.sAvgDist s = ⊤ := by
    unfold Hypergraph.sAvgDist
    dsimp only
    simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte]
    have hdist_ab : H.sDist s a b = ⊤ := by
      by_contra hne
      exact hab_nr ((hfin a b).mp hne)
    have hsum_top : (∑ x : H.EsType s, ∑ y : H.EsType s,
        if x ≠ y then Hypergraph.enatToENNReal (H.sDist s x y) else 0) = ⊤ := by
      apply eq_top_iff.mpr
      have hle1 : (if a ≠ b then Hypergraph.enatToENNReal (H.sDist s a b) else 0) ≤
          ∑ y : H.EsType s, if a ≠ y then Hypergraph.enatToENNReal (H.sDist s a y) else 0 :=
        Finset.single_le_sum
          (f := fun y : H.EsType s =>
            if a ≠ y then Hypergraph.enatToENNReal (H.sDist s a y) else 0)
          (fun _ _ => bot_le) (Finset.mem_univ b)
      have hle2 : (∑ y : H.EsType s,
            if a ≠ y then Hypergraph.enatToENNReal (H.sDist s a y) else 0) ≤
          ∑ x : H.EsType s, ∑ y : H.EsType s,
            if x ≠ y then Hypergraph.enatToENNReal (H.sDist s x y) else 0 :=
        Finset.single_le_sum
          (f := fun x : H.EsType s => ∑ y : H.EsType s,
            if x ≠ y then Hypergraph.enatToENNReal (H.sDist s x y) else 0)
          (fun _ _ => bot_le) (Finset.mem_univ a)
      have hterm : (if a ≠ b then Hypergraph.enatToENNReal (H.sDist s a b) else 0) = ⊤ := by
        simp only [hab_ne, ne_eq, not_false_eq_true, ↓reduceIte, hdist_ab]
        rfl
      exact hterm ▸ le_trans hle1 hle2
    rw [hsum_top]
    have hinv_ne : ((2 * Nat.choose (Fintype.card (H.EsType s)) 2 : ℕ) : ENNReal)⁻¹ ≠ 0 := by
      rw [ENNReal.inv_ne_zero]
      exact ENNReal.natCast_ne_top _
    exact ENNReal.mul_top hinv_ne
  have hclose : ∀ f : H.EsType s, H.sCloseness s f = 0 := by
    intro f
    unfold Hypergraph.sCloseness
    dsimp only
    simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte]
    have hfg : ∃ g : H.EsType s, H.sDist s f g = ⊤ := by
      by_cases hfa : H.SReachable s f.val a.val
      · refine ⟨b, ?_⟩
        by_contra hne
        exact hab_nr (hequiv.trans (hequiv.symm hfa) ((hfin f b).mp hne))
      · refine ⟨a, ?_⟩
        by_contra hne
        exact hfa ((hfin f a).mp hne)
    obtain ⟨g, hg⟩ := hfg
    have hsum : (∑ x : H.EsType s, H.sDist s f x) = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hg]
      exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ g)
    rw [hsum]
    -- Unfold `invENatDist ⊤` to `0`.
    change ((Fintype.card (H.EsType s) - 1 : ℕ) : ℝ) * 0 = 0
    ring
  exact ⟨hecc, hdiam, hrad, havg, hclose⟩

/-! #### Private helpers for Section 4.3 Def. 9 bounds -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma invENatDist_nonneg (d : ℕ∞) : 0 ≤ Hypergraph.invENatDist d := by
  cases d with
  | top => rw [invENatDist_top]
  | coe n =>
    simp only [Hypergraph.invENatDist]
    exact inv_nonneg.mpr (Nat.cast_nonneg n)

private lemma invENatDist_le_one_of_ne_zero {d : ℕ∞} (hd : d ≠ 0) :
    Hypergraph.invENatDist d ≤ 1 := by
  cases d with
  | top =>
    rw [invENatDist_top]; norm_num
  | coe n =>
    simp only [Hypergraph.invENatDist]
    have hn : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0
      exact hd rfl
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact inv_le_one_of_one_le₀ h1

private lemma invENatDist_eq_one_iff {d : ℕ∞} :
    Hypergraph.invENatDist d = 1 ↔ d = 1 := by
  cases d with
  | top =>
    rw [invENatDist_top]
    simp
  | coe n =>
    simp only [Hypergraph.invENatDist]
    constructor
    · intro h
      have hn : (n : ℝ) = 1 := inv_eq_one.mp h
      have hnat : n = 1 := by exact_mod_cast hn
      rw [hnat]
      rfl
    · intro h
      have hnat : n = 1 := Nat.cast_injective (by simpa using h : (n : ℕ∞) = ((1 : ℕ) : ℕ∞))
      rw [hnat]
      norm_num

private lemma sDist_eq_one_iff_sadj {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ)
    (a b : H.EsType s) (hab : a ≠ b) : H.sDist s a b = 1 ↔ H.SAdj s a.val b.val := by
  obtain ⟨heq_edist, _, _, _, _, _⟩ := thm_sdist_emetric_and_linegraph_eq H s
  rw [heq_edist a b]
  constructor
  · intro h1
    have hne_top : (H.sLineGraph s).edist a b ≠ ⊤ := by rw [h1]; simp
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    rw [h1] at hp
    have hlen : p.length = 1 := by simpa using hp
    cases p with
    | nil => simp at hlen
    | cons hadj q =>
      cases q with
      | nil => exact hadj
      | cons _ _ => simp at hlen
  · intro hadj
    have hadj' : (H.sLineGraph s).Adj a b := hadj
    apply le_antisymm
    · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj' .nil)
    · exact Order.succ_le_of_lt (SimpleGraph.edist_pos_of_ne hab)

private lemma sEfficiency_eq_one_iff_all_sadj
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (hcard : 2 ≤ Fintype.card (H.EsType s))
    (hmean : H.sEfficiency s =
      ((Fintype.card (H.EsType s) : ℕ) : ℝ)⁻¹ * ∑ f : H.EsType s, H.sHarmonicCloseness s f)
    (hhc_bounds : ∀ f : H.EsType s,
      0 ≤ H.sHarmonicCloseness s f ∧ H.sHarmonicCloseness s f ≤ 1)
    (hterm_bounds : ∀ a b : H.EsType s, a ≠ b →
      0 ≤ Hypergraph.invENatDist (H.sDist s a b) ∧
      Hypergraph.invENatDist (H.sDist s a b) ≤ 1) :
    H.sEfficiency s = 1 ↔ ∀ a b : H.EsType s, a ≠ b → H.SAdj s a.val b.val := by
  let n : ℕ := Fintype.card (H.EsType s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  constructor
  · intro heff1 a b hab
    have hhc_all1 : ∀ f : H.EsType s, H.sHarmonicCloseness s f = 1 := by
      have hsum_eq : (∑ f : H.EsType s, H.sHarmonicCloseness s f) = (n : ℝ) := by
        rw [hmean] at heff1
        have := congrArg (fun x => (n : ℝ) * x) heff1
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn_pos), one_mul, mul_one] at this
      have hsum_eq' : ∑ f : H.EsType s, (1 - H.sHarmonicCloseness s f) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          hsum_eq, sub_self]
      intro f
      have h0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hhc_bounds x).right)).mp
          hsum_eq' f (Finset.mem_univ f)
      linarith
    have hha := hhc_all1 a
    unfold Hypergraph.sHarmonicCloseness at hha
    dsimp only at hha
    simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte] at hha
    have hsum_a : (∑ g : H.EsType s,
        if g ≠ a then Hypergraph.invENatDist (H.sDist s a g) else 0) = ((n - 1 : ℕ) : ℝ) := by
      have := congrArg (fun x => ((n - 1 : ℕ) : ℝ) * x) hha
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn1_pos), one_mul, mul_one] at this
    have hdiff0 : ∑ g ∈ Finset.univ.erase a,
        (1 - Hypergraph.invENatDist (H.sDist s a g)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul, mul_one]
      have hfilt : ∑ g ∈ Finset.univ.erase a, Hypergraph.invENatDist (H.sDist s a g) =
          ∑ g : H.EsType s, if g ≠ a then Hypergraph.invENatDist (H.sDist s a g) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext g
        simp [Finset.mem_erase]
      rw [hfilt, hsum_a, sub_self]
    have hterm1 : 1 - Hypergraph.invENatDist (H.sDist s a b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g hg =>
        sub_nonneg.mpr (hterm_bounds a g (Finset.mem_erase.mp hg).left.symm).right).mp
        hdiff0 b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    have hinv1 : Hypergraph.invENatDist (H.sDist s a b) = 1 := by linarith
    exact (sDist_eq_one_iff_sadj H s a b hab).mp (invENatDist_eq_one_iff.mp hinv1)
  · intro hall
    rw [hmean]
    have hhc1 : ∀ f : H.EsType s, H.sHarmonicCloseness s f = 1 := by
      intro f
      unfold Hypergraph.sHarmonicCloseness
      dsimp only
      simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte]
      have hsum : (∑ g : H.EsType s,
          if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0) = ((n - 1 : ℕ) : ℝ) := by
        have hcongr : (∑ g : H.EsType s,
            if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0) =
            ∑ g : H.EsType s, if g ≠ f then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs with hgf
          · exact invENatDist_eq_one_iff.mpr
              ((sDist_eq_one_iff_sadj H s f g hgf.symm).mpr (hall f g hgf.symm))
          · rfl
        rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : (Finset.univ.filter fun g : H.EsType s => g ≠ f) = Finset.univ.erase f := by
          ext g; simp [Finset.mem_erase]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ]
      rw [hsum, inv_mul_cancel₀ (ne_of_gt hn1_pos)]
    simp only [hhc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hn_pos)

/-- **Section 4.3 (Definition 9 repaired per Errata E6–E7 & Claim C4.3.5)**
(EPJ Data Science 9, Art. 16, Sec. 4.3).
For any finite hypergraph `H` with `2 ≤ |E_s|` (the well-defined regime per Erratum E7), under
the repaired unordered-pair normalization of Definition 9(ii) (per Erratum E6):
1. Average `s`-efficiency lies in `[0, 1]`.
2. Harmonic `s`-closeness centrality of every `f ∈ E_s` lies in `[0, 1]`.
3. Average `s`-efficiency equals the arithmetic mean of harmonic `s`-closeness over `E_s`.
4. Average `s`-efficiency equals `1` iff every pair of distinct edges in `E_s` is `s`-adjacent.
5. Per-component `s`-eccentricity (Definition 9(i)) is finite for every `f ∈ E_s`. -/
theorem thm_efficiency_and_harmonic_closeness_bounds
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ)
    (hcard : 2 ≤ Fintype.card (H.EsType s)) :
    (0 ≤ H.sEfficiency s ∧ H.sEfficiency s ≤ 1) ∧
    (∀ f : H.EsType s, 0 ≤ H.sHarmonicCloseness s f ∧ H.sHarmonicCloseness s f ≤ 1) ∧
    (H.sEfficiency s =
      ((Fintype.card (H.EsType s) : ℕ) : ℝ)⁻¹ *
        ∑ f : H.EsType s, H.sHarmonicCloseness s f) ∧
    (H.sEfficiency s = 1 ↔ ∀ a b : H.EsType s, a ≠ b → H.SAdj s a.val b.val) ∧
    (∀ f : H.EsType s, H.sCompEccentricity s f ≠ ⊤) := by
  let n : ℕ := Fintype.card (H.EsType s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  obtain ⟨_, hdef_eq, _, _, hfin, _⟩ := thm_sdist_emetric_and_linegraph_eq H s
  have hterm_bounds : ∀ a b : H.EsType s, a ≠ b →
      0 ≤ Hypergraph.invENatDist (H.sDist s a b) ∧
      Hypergraph.invENatDist (H.sDist s a b) ≤ 1 := by
    intro a b hab
    refine ⟨invENatDist_nonneg _, invENatDist_le_one_of_ne_zero ?_⟩
    intro h0
    exact hab ((hdef_eq a b).mp h0)
  have hmean : H.sEfficiency s =
      ((Fintype.card (H.EsType s) : ℕ) : ℝ)⁻¹ * ∑ f : H.EsType s, H.sHarmonicCloseness s f := by
    unfold Hypergraph.sEfficiency Hypergraph.sHarmonicCloseness
    dsimp only
    simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte]
    have hsum_eq : (∑ f : H.EsType s,
          ((Fintype.card (H.EsType s) - 1 : ℕ) : ℝ)⁻¹ * ∑ g : H.EsType s,
            if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0) =
        ((Fintype.card (H.EsType s) - 1 : ℕ) : ℝ)⁻¹ * ∑ f : H.EsType s, ∑ g : H.EsType s,
          if f ≠ g then Hypergraph.invENatDist (H.sDist s f g) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hfg : f = g
      · simp [hfg]
      · simp [hfg, Ne.symm hfg]
    rw [hsum_eq, ← mul_assoc, ← mul_inv, ← Nat.cast_mul, ← two_mul_choose_two]
  have hhc_bounds : ∀ f : H.EsType s,
      0 ≤ H.sHarmonicCloseness s f ∧ H.sHarmonicCloseness s f ≤ 1 := by
    intro f
    unfold Hypergraph.sHarmonicCloseness
    dsimp only
    simp only [show ¬ Fintype.card (H.EsType s) < 2 by omega, ↓reduceIte]
    constructor
    · refine mul_nonneg (inv_nonneg.mpr (le_of_lt hn1_pos)) ?_
      refine Finset.sum_nonneg fun g _ => ?_
      split_ifs with hgf
      · exact (hterm_bounds f g hgf.symm).left
      · exact le_rfl
    · have hsum_le : (∑ g : H.EsType s,
          if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0) ≤ ((n - 1 : ℕ) : ℝ) := by
        calc (∑ g : H.EsType s, if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0)
            ≤ ∑ g : H.EsType s, if g ≠ f then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun g _ => ?_
              split_ifs with hgf
              · exact (hterm_bounds f g hgf.symm).right
              · exact le_rfl
          _ = (((Finset.univ.erase f).card : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2
              ext g
              simp [Finset.mem_erase]
          _ = ((n - 1 : ℕ) : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ]
      calc ((n - 1 : ℕ) : ℝ)⁻¹ *
            (∑ g : H.EsType s, if g ≠ f then Hypergraph.invENatDist (H.sDist s f g) else 0)
          ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hn1_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hn1_pos)
  have heff_bounds : 0 ≤ H.sEfficiency s ∧ H.sEfficiency s ≤ 1 := by
    rw [hmean]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hn_pos))
        (Finset.sum_nonneg fun f _ => (hhc_bounds f).left)
    · have hsum_le : (∑ f : H.EsType s, H.sHarmonicCloseness s f) ≤ (n : ℝ) := by
        calc (∑ f : H.EsType s, H.sHarmonicCloseness s f)
            ≤ ∑ _f : H.EsType s, (1 : ℝ) := Finset.sum_le_sum fun f _ => (hhc_bounds f).right
          _ = (n : ℝ) := by simp [n]
      calc (n : ℝ)⁻¹ * ∑ f : H.EsType s, H.sHarmonicCloseness s f
          ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hn_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hn_pos)
  have heff_eq_one :=
    sEfficiency_eq_one_iff_all_sadj H s hcard hmean hhc_bounds hterm_bounds
  have hcomp_fin : ∀ f : H.EsType s, H.sCompEccentricity s f ≠ ⊤ := by
    intro f
    classical
    unfold Hypergraph.sCompEccentricity
    rw [← lt_top_iff_ne_top, Finset.sup_lt_iff (by simp : (⊥ : ℕ∞) < ⊤)]
    intro g hg
    rw [Finset.mem_filter] at hg
    exact lt_top_iff_ne_top.mpr ((hfin f g).mpr hg.right)
  exact ⟨heff_bounds, hhc_bounds, hmean, heff_eq_one, hcomp_fin⟩

/-! #### Private witness helpers for `thm_nonmonotonicity_in_s` -/

private lemma sDist_eq_two_of_sadj {V I : Type} [DecidableEq V] (H : Hypergraph V I) (s : ℕ)
    (a m b : H.EsType s) (hab : a ≠ b) (hnadj : ¬ H.SAdj s a.val b.val)
    (h1 : H.SAdj s a.val m.val) (h2 : H.SAdj s m.val b.val) : H.sDist s a b = 2 := by
  obtain ⟨heq_edist, _, _, _, _, _⟩ := thm_sdist_emetric_and_linegraph_eq H s
  rw [heq_edist a b]
  have h1' : (H.sLineGraph s).Adj a m := h1
  have h2' : (H.sLineGraph s).Adj m b := h2
  apply le_antisymm
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' .nil))
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_csInf ⟨2, SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' .nil), rfl⟩ ?_
    rintro d ⟨p, rfl⟩
    cases p with
    | nil => exact absurd rfl hab
    | cons ha q =>
      cases q with
      | nil => exact absurd ha hnadj
      | cons _ r =>
        simp only [SimpleGraph.Walk.length_cons]
        exact_mod_cast (by omega : 2 ≤ r.length + 1 + 1)

private lemma nonmonotonicity_inc_witness :
    ∃ H : Hypergraph (Fin 5) (Fin 3),
      H.sCompDiameter 1 < H.sCompDiameter 2 ∧ H.sEfficiency 2 < H.sEfficiency 1 := by
  let H₁ : Hypergraph (Fin 5) (Fin 3) := ⟨fun i =>
    match i with
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3}
    | 2 => {2, 3, 4}⟩
  refine ⟨H₁, ?_, ?_⟩
  · have h_all1 : ∀ a b : H₁.EsType 1, a ≠ b → H₁.SAdj 1 a.val b.val := by
      rintro ⟨a, _⟩ ⟨b, _⟩ hab
      have hne : a ≠ b := fun h => hab (Subtype.ext h)
      -- Unfold `SAdj 1` on concrete indices `a, b : Fin 3`.
      change a ≠ b ∧ 1 ≤ (H₁.edges a ∩ H₁.edges b).card
      fin_cases a <;> fin_cases b <;> first | (exfalso; exact hne rfl) | exact ⟨hne, by decide⟩
    have hdiam1_le : H₁.sCompDiameter 1 ≤ 1 := by
      unfold Hypergraph.sCompDiameter
      refine Finset.sup_le fun f _ => ?_
      unfold Hypergraph.sCompEccentricity
      refine Finset.sup_le fun g _ => ?_
      by_cases hfg : f = g
      · subst hfg
        obtain ⟨_, hdef, _, _, _, _⟩ := thm_sdist_emetric_and_linegraph_eq H₁ 1
        rw [(hdef f f).mpr rfl]
        exact bot_le
      · rw [(sDist_eq_one_iff_sadj H₁ 1 f g hfg).mpr (h_all1 f g hfg)]
    let a0 : H₁.EsType 2 := ⟨0, by decide⟩
    let a1 : H₁.EsType 2 := ⟨1, by decide⟩
    let a2 : H₁.EsType 2 := ⟨2, by decide⟩
    have h01 : H₁.SAdj 2 a0.val a1.val := by
      -- Unfold `SAdj 2` on `a0 = 0`, `a1 = 1`.
      change (0 : Fin 3) ≠ 1 ∧ 2 ≤ (H₁.edges 0 ∩ H₁.edges 1).card; decide
    have h12 : H₁.SAdj 2 a1.val a2.val := by
      -- Unfold `SAdj 2` on `a1 = 1`, `a2 = 2`.
      change (1 : Fin 3) ≠ 2 ∧ 2 ≤ (H₁.edges 1 ∩ H₁.edges 2).card; decide
    have hn02 : ¬ H₁.SAdj 2 a0.val a2.val := by
      -- Unfold `SAdj 2` on `a0 = 0`, `a2 = 2`.
      change ¬ ((0 : Fin 3) ≠ 2 ∧ 2 ≤ (H₁.edges 0 ∩ H₁.edges 2).card); decide
    have hd02 : H₁.sDist 2 a0 a2 = 2 :=
      sDist_eq_two_of_sadj H₁ 2 a0 a1 a2 (by intro h; simp [a0, a2] at h) hn02 h01 h12
    obtain ⟨_, _, _, _, hfin2, _⟩ := thm_sdist_emetric_and_linegraph_eq H₁ 2
    have hr02 : H₁.SReachable 2 a0.val a2.val := (hfin2 a0 a2).mp (by rw [hd02]; simp)
    have hdiam2_ge : (2 : ℕ∞) ≤ H₁.sCompDiameter 2 := by
      rw [← hd02]
      refine le_trans ?_ (Finset.le_sup (f := fun f : H₁.EsType 2 => H₁.sCompEccentricity 2 f)
        (Finset.mem_univ a0))
      classical
      unfold Hypergraph.sCompEccentricity
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ a2, hr02⟩)
    exact lt_of_le_of_lt hdiam1_le (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiam2_ge)
  · have hcard1 : 2 ≤ Fintype.card (H₁.EsType 1) := by decide
    have hcard2 : 2 ≤ Fintype.card (H₁.EsType 2) := by decide
    obtain ⟨_, _, _, heff1_iff, _⟩ := thm_efficiency_and_harmonic_closeness_bounds H₁ 1 hcard1
    obtain ⟨heff2_bnds, _, _, heff2_iff, _⟩ :=
      thm_efficiency_and_harmonic_closeness_bounds H₁ 2 hcard2
    have heff1 : H₁.sEfficiency 1 = 1 := by
      rw [heff1_iff]
      rintro ⟨a, _⟩ ⟨b, _⟩ hab
      have hne : a ≠ b := fun h => hab (Subtype.ext h)
      -- Unfold `SAdj 1` on concrete indices `a, b : Fin 3`.
      change a ≠ b ∧ 1 ≤ (H₁.edges a ∩ H₁.edges b).card
      fin_cases a <;> fin_cases b <;> first | (exfalso; exact hne rfl) | exact ⟨hne, by decide⟩
    have heff2_lt : H₁.sEfficiency 2 < 1 := by
      apply lt_of_le_of_ne heff2_bnds.right
      intro heq1
      have h02 := heff2_iff.mp heq1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by intro h; simp at h)
      exact absurd h02.right (by decide)
    linarith

private lemma nonmonotonicity_dec_witness :
    ∃ H : Hypergraph (Fin 3) (Fin 3),
      H.sCompDiameter 2 < H.sCompDiameter 1 ∧ H.sEfficiency 1 < H.sEfficiency 2 := by
  let H₂ : Hypergraph (Fin 3) (Fin 3) := ⟨fun i =>
    match i with
    | 0 => {0, 1}
    | 1 => {0, 1, 2}
    | 2 => {2}⟩
  refine ⟨H₂, ?_, ?_⟩
  · have h_all2 : ∀ a b : H₂.EsType 2, a ≠ b → H₂.SAdj 2 a.val b.val := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hne : a ≠ b := fun h => hab (Subtype.ext h)
      -- Unfold `SAdj 2` on concrete indices `a, b : Fin 3`.
      change a ≠ b ∧ 2 ≤ (H₂.edges a ∩ H₂.edges b).card
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; exact hne rfl) | (exfalso; exact absurd ha (by decide))
              | (exfalso; exact absurd hb (by decide)) | exact ⟨hne, by decide⟩
    have hdiam2_le : H₂.sCompDiameter 2 ≤ 1 := by
      unfold Hypergraph.sCompDiameter
      refine Finset.sup_le fun f _ => ?_
      unfold Hypergraph.sCompEccentricity
      refine Finset.sup_le fun g _ => ?_
      by_cases hfg : f = g
      · subst hfg
        obtain ⟨_, hdef, _, _, _, _⟩ := thm_sdist_emetric_and_linegraph_eq H₂ 2
        rw [(hdef f f).mpr rfl]
        exact bot_le
      · rw [(sDist_eq_one_iff_sadj H₂ 2 f g hfg).mpr (h_all2 f g hfg)]
    let a0 : H₂.EsType 1 := ⟨0, by decide⟩
    let a1 : H₂.EsType 1 := ⟨1, by decide⟩
    let a2 : H₂.EsType 1 := ⟨2, by decide⟩
    have h01 : H₂.SAdj 1 a0.val a1.val := by
      -- Unfold `SAdj 1` on `a0 = 0`, `a1 = 1`.
      change (0 : Fin 3) ≠ 1 ∧ 1 ≤ (H₂.edges 0 ∩ H₂.edges 1).card; decide
    have h12 : H₂.SAdj 1 a1.val a2.val := by
      -- Unfold `SAdj 1` on `a1 = 1`, `a2 = 2`.
      change (1 : Fin 3) ≠ 2 ∧ 1 ≤ (H₂.edges 1 ∩ H₂.edges 2).card; decide
    have hn02 : ¬ H₂.SAdj 1 a0.val a2.val := by
      -- Unfold `SAdj 1` on `a0 = 0`, `a2 = 2`.
      change ¬ ((0 : Fin 3) ≠ 2 ∧ 1 ≤ (H₂.edges 0 ∩ H₂.edges 2).card); decide
    have hd02 : H₂.sDist 1 a0 a2 = 2 :=
      sDist_eq_two_of_sadj H₂ 1 a0 a1 a2 (by intro h; simp [a0, a2] at h) hn02 h01 h12
    obtain ⟨_, _, _, _, hfin1, _⟩ := thm_sdist_emetric_and_linegraph_eq H₂ 1
    have hr02 : H₂.SReachable 1 a0.val a2.val := (hfin1 a0 a2).mp (by rw [hd02]; simp)
    have hdiam1_ge : (2 : ℕ∞) ≤ H₂.sCompDiameter 1 := by
      rw [← hd02]
      refine le_trans ?_ (Finset.le_sup (f := fun f : H₂.EsType 1 => H₂.sCompEccentricity 1 f)
        (Finset.mem_univ a0))
      classical
      unfold Hypergraph.sCompEccentricity
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ a2, hr02⟩)
    exact lt_of_le_of_lt hdiam2_le (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiam1_ge)
  · have hcard1 : 2 ≤ Fintype.card (H₂.EsType 1) := by decide
    have hcard2 : 2 ≤ Fintype.card (H₂.EsType 2) := by decide
    obtain ⟨heff1_bnds, _, _, heff1_iff, _⟩ :=
      thm_efficiency_and_harmonic_closeness_bounds H₂ 1 hcard1
    obtain ⟨_, _, _, heff2_iff, _⟩ := thm_efficiency_and_harmonic_closeness_bounds H₂ 2 hcard2
    have heff2 : H₂.sEfficiency 2 = 1 := by
      rw [heff2_iff]
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hne : a ≠ b := fun h => hab (Subtype.ext h)
      -- Unfold `SAdj 2` on concrete indices `a, b : Fin 3`.
      change a ≠ b ∧ 2 ≤ (H₂.edges a ∩ H₂.edges b).card
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; exact hne rfl) | (exfalso; exact absurd ha (by decide))
              | (exfalso; exact absurd hb (by decide)) | exact ⟨hne, by decide⟩
    have heff1_lt : H₂.sEfficiency 1 < 1 := by
      apply lt_of_le_of_ne heff1_bnds.right
      intro heq1
      have h02 := heff1_iff.mp heq1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by intro h; simp at h)
      exact absurd h02.right (by decide)
    linarith

/-- **Section 4.3 (Application to data, Claim C4.3.6)**
(EPJ Data Science 9, Art. 16, Sec. 4.3).
Both Definition 9 per-component `s`-diameter and average `s`-efficiency are non-monotonic in `s`:
there exist finite hypergraphs where `sCompDiameter` strictly increases (and `sEfficiency` strictly
decreases) from `s = 1` to `s = 2`, and finite hypergraphs where `sCompDiameter` strictly decreases
(and `sEfficiency` strictly increases) from `s = 1` to `s = 2`. -/
theorem thm_nonmonotonicity_in_s :
    (∃ H : Hypergraph (Fin 5) (Fin 3),
      H.sCompDiameter 1 < H.sCompDiameter 2 ∧ H.sEfficiency 2 < H.sEfficiency 1) ∧
    (∃ H : Hypergraph (Fin 3) (Fin 3),
      H.sCompDiameter 2 < H.sCompDiameter 1 ∧ H.sEfficiency 1 < H.sEfficiency 2) :=
  ⟨nonmonotonicity_inc_witness, nonmonotonicity_dec_witness⟩

end Papers.epjds_s13688_020_00231_0
end
end
