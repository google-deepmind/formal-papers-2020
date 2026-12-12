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
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Papers.epjds_s13688_020_00231_0.SWalks
import Mathlib.Tactic.NormNum

/-!
# Section 4.4 (Part 1): `s`-Walk Hierarchy, Geodesics, and Graph Path Reduction

Formalizes `s`-walk shortening to `s`-paths, the geodesic property (every shortest `s`-walk is an
`s`-path), strictness of `s-path ⊂ s-meander ⊂ s-trace ⊂ s-walk` for all `s ≥ 1` (plus `L_s(H)`
path non-equivalence), and the graph-case equivalence of open `1`-traces and `1`-paths on `G*`.
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Section 4.4: `s`-Traces, `s`-Meanders, `s`-Paths, and Graph Path Reduction -/

/-! #### Private helpers for Section 4.4: shortening any non-`s`-path -/

private lemma list_isChain_take {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) (k : ℕ) : (L.take k).IsChain R := by
  induction L generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases tl with
      | nil => simp
      | cons b tl2 =>
        cases k' with
        | zero => simp
        | succ k'' =>
          rw [List.isChain_cons_cons] at h
          simp only [List.take_succ_cons, List.isChain_cons_cons]
          exact ⟨h.left, ih h.right (k'' + 1)⟩

private lemma list_isChain_drop {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) (k : ℕ) : (L.drop k).IsChain R := by
  induction L generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero => exact h
    | succ k' =>
      cases tl with
      | nil => simp
      | cons b tl2 =>
        rw [List.isChain_cons_cons] at h
        exact ih h.right k'

private lemma list_isChain_append_of_adj {α : Type*} {R : α → α → Prop} {A B : List α}
    (hA : A.IsChain R) (hB : B.IsChain R)
    (hbridge : ∀ x y, A.getLast? = some x → B.head? = some y → R x y) :
    (A ++ B).IsChain R := by
  induction A with
  | nil => simpa using hB
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases B with
      | nil => simp
      | cons b bt =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hbridge a b rfl rfl, hB⟩
    | cons a2 tl2 =>
      rw [List.isChain_cons_cons] at hA
      simp only [List.cons_append, List.isChain_cons_cons]
      refine ⟨hA.left, ih hA.right ?_⟩
      intro x y hx hy
      apply hbridge x y _ hy
      simpa [List.getLast?_cons_cons] using hx

private lemma list_isChain_rel_getElem {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) (k : ℕ) (hk : k + 1 < L.length) :
    R L[k] L[k + 1] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases tl with
    | nil => simp at hk
    | cons b tl2 =>
      rw [List.isChain_cons_cons] at h
      cases k with
      | zero => exact h.left
      | succ k' => exact ih h.right k' (by simpa using hk)

private lemma swalk_intersections_length {V I : Type*} [DecidableEq V] {H : Hypergraph V I}
    {s : ℕ} {f g : I} (w : H.SWalk s f g) :
    w.intersections.length = w.nodes.length - 1 := by
  simp [Hypergraph.SWalk.intersections]

private lemma swalk_intersections_getElem {V I : Type*} [DecidableEq V] {H : Hypergraph V I}
    {s : ℕ} {f g : I} (w : H.SWalk s f g) (k : ℕ) (hk : k < w.intersections.length) :
    w.intersections[k] =
      H.edges (w.nodes[k]'(by rw [swalk_intersections_length] at hk; omega)) ∩
        H.edges (w.nodes[k + 1]'(by rw [swalk_intersections_length] at hk; omega)) := by
  have hk' : k + 1 < w.nodes.length := by rw [swalk_intersections_length] at hk; omega
  simp only [Hypergraph.SWalk.intersections, List.getElem_map, List.getElem_zip,
    List.getElem_tail]

private lemma shorten_not_spath_nodup {V I : Type*} [DecidableEq V] {H : Hypergraph V I}
    {s : ℕ} {f g : I} (w : H.SWalk s f g) (hnot : ¬ w.IsSPath) (hnodup : w.nodes.Nodup)
    (hlen_pos : 1 ≤ w.nodes.length) (hhead_elem : w.nodes[0] = f)
    (hlast_elem : w.nodes[w.nodes.length - 1] = g) :
    ∃ w' : H.SWalk s f g, w'.length < w.length := by
  have hnotpair : ¬ w.intersections.Pairwise (fun A B => ¬ A ⊆ B ∧ ¬ B ⊆ A) := by
    intro hpair
    apply hnot
    refine ⟨⟨hnodup, ?_⟩, hpair⟩
    exact hpair.imp fun {A B} h => fun (hEq : A = B) => h.left (hEq ▸ Finset.Subset.refl A)
  rw [List.pairwise_iff_getElem] at hnotpair
  push Not at hnotpair
  obtain ⟨x, y, hx, hy, hxy, hcomp⟩ := hnotpair
  have hy1 : y + 1 < w.nodes.length := by rw [swalk_intersections_length] at hy; omega
  have hx1 : x + 1 < w.nodes.length := by omega
  have hIx : w.intersections[x] = H.edges (w.nodes[x]'(by omega)) ∩ H.edges (w.nodes[x + 1]) :=
    swalk_intersections_getElem w x hx
  have hIy : w.intersections[y] = H.edges (w.nodes[y]'(by omega)) ∩ H.edges (w.nodes[y + 1]) :=
    swalk_intersections_getElem w y hy
  have hstep_x : H.SAdj s (w.nodes[x]'(by omega)) (w.nodes[x + 1]) :=
    list_isChain_rel_getElem w.step_adj x hx1
  have hstep_y : H.SAdj s (w.nodes[y]'(by omega)) (w.nodes[y + 1]) :=
    list_isChain_rel_getElem w.step_adj y hy1
  have hbridge_adj : H.SAdj s (w.nodes[x]'(by omega)) (w.nodes[y + 1]) := by
    refine ⟨?_, ?_⟩
    · intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨x, by omega⟩ : Fin w.nodes.length) = ⟨y + 1, hy1⟩ := hinj heq
      have := congrArg Fin.val hfin
      dsimp at this
      omega
    · by_cases hsub : w.intersections[x] ⊆ w.intersections[y]
      · rw [hIx, hIy] at hsub
        have hsub' : H.edges (w.nodes[x]'(by omega)) ∩ H.edges (w.nodes[x + 1]) ⊆
            H.edges (w.nodes[x]'(by omega)) ∩ H.edges (w.nodes[y + 1]) :=
          Finset.subset_inter Finset.inter_subset_left (hsub.trans Finset.inter_subset_right)
        exact le_trans hstep_x.right (Finset.card_le_card hsub')
      · have hsub2 : w.intersections[y] ⊆ w.intersections[x] := hcomp hsub
        rw [hIx, hIy] at hsub2
        have hsub' : H.edges (w.nodes[y]'(by omega)) ∩ H.edges (w.nodes[y + 1]) ⊆
            H.edges (w.nodes[x]'(by omega)) ∩ H.edges (w.nodes[y + 1]) :=
          Finset.subset_inter (hsub2.trans Finset.inter_subset_left) Finset.inter_subset_right
        exact le_trans hstep_y.right (Finset.card_le_card hsub')
  let A := w.nodes.take (x + 1)
  let B := w.nodes.drop (y + 1)
  have hA_len : A.length = x + 1 := by simp only [A, List.length_take]; omega
  have hB_len : B.length = w.nodes.length - (y + 1) := by simp [B]
  have hA_ne : A ≠ [] := by intro h; rw [h] at hA_len; simp at hA_len
  have hB_ne : B ≠ [] := by intro h; rw [h] at hB_len; simp only [List.length_nil] at hB_len; omega
  refine ⟨{
    nodes := A ++ B
    head_eq := by
      rw [List.head?_append_of_ne_nil _ hA_ne]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hA_len]; omega)]
      simp [A, hhead_elem]
    last_eq := by
      rw [List.getLast?_append_of_ne_nil _ hB_ne]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hB_len]; omega)]
      simp only [B, List.getElem_drop, List.length_drop, Option.some.injEq]
      convert hlast_elem using 2
      omega
    start_large := w.start_large
    step_adj := by
      refine list_isChain_append_of_adj (list_isChain_take w.step_adj _)
        (list_isChain_drop w.step_adj _) ?_
      intro u v hu hv
      have hu' : u = w.nodes[x]'(by omega) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hA_len]; omega)] at hu
        have := Option.some.inj hu
        simpa [A, hA_len] using this.symm
      have hv' : v = w.nodes[y + 1] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hB_len]; omega)] at hv
        have := Option.some.inj hv
        simpa [B] using this.symm
      rw [hu', hv']
      exact hbridge_adj
  }, ?_⟩
  simp only [Hypergraph.SWalk.length, List.length_append, hA_len, hB_len]
  omega

private lemma shorten_not_spath_dup {V I : Type*} [DecidableEq V] {H : Hypergraph V I}
    {s : ℕ} {f g : I} (w : H.SWalk s f g) (hnodup : ¬ w.nodes.Nodup)
    (hlen_pos : 1 ≤ w.nodes.length) (hhead_elem : w.nodes[0] = f)
    (hlast_elem : w.nodes[w.nodes.length - 1] = g) :
    ∃ w' : H.SWalk s f g, w'.length < w.length := by
  have hex : ∃ i j : ℕ, ∃ (hi : i < w.nodes.length) (hj : j < w.nodes.length),
      i < j ∧ w.nodes[i] = w.nodes[j] := by
    have hni := List.nodup_iff_injective_getElem.not.mp hnodup
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hni
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i, j, hi, hj, hlt, heq⟩
    · exact ⟨j, i, hj, hi, hgt, heq.symm⟩
  obtain ⟨i, j, hi, hj, hij, heq⟩ := hex
  let A := w.nodes.take i
  let B := w.nodes.drop j
  have hA_len : A.length = i := by simp only [A, List.length_take]; omega
  have hB_len : B.length = w.nodes.length - j := by simp [B]
  have hB_ne : B ≠ [] := by intro h; rw [h] at hB_len; simp only [List.length_nil] at hB_len; omega
  refine ⟨{
    nodes := A ++ B
    head_eq := by
      by_cases hi0 : i = 0
      · subst hi0
        simp only [A, List.take_zero, List.nil_append]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hB_len]; omega)]
        simp only [B, List.getElem_drop, add_zero, Option.some.injEq]
        rw [← heq, hhead_elem]
      · have hA_ne : A ≠ [] := by
          intro h; rw [h] at hA_len; simp only [List.length_nil] at hA_len; omega
        rw [List.head?_append_of_ne_nil _ hA_ne]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hA_len]; omega)]
        simp [A, hhead_elem]
    last_eq := by
      rw [List.getLast?_append_of_ne_nil _ hB_ne]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hB_len]; omega)]
      simp only [B, List.getElem_drop, List.length_drop, Option.some.injEq]
      convert hlast_elem using 2
      omega
    start_large := w.start_large
    step_adj := by
      refine list_isChain_append_of_adj (list_isChain_take w.step_adj _)
        (list_isChain_drop w.step_adj _) ?_
      intro u v hu hv
      have hi_pos : 0 < i := by
        by_contra h0
        have : i = 0 := by omega
        simp [A, this] at hu
      have hu' : u = w.nodes[i - 1]'(by omega) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hA_len]; omega)] at hu
        have := Option.some.inj hu
        simpa [A, hA_len] using this.symm
      have hv' : v = w.nodes[j] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hB_len]; omega)] at hv
        have := Option.some.inj hv
        simpa [B] using this.symm
      rw [hu', hv', ← heq]
      have hstep := list_isChain_rel_getElem w.step_adj (i - 1) (by omega)
      convert hstep using 2
      omega
  }, ?_⟩
  simp only [Hypergraph.SWalk.length, List.length_append, hA_len, hB_len]
  omega

private lemma shorten_not_spath {V I : Type*} [DecidableEq V] {H : Hypergraph V I}
    {s : ℕ} {f g : I} (w : H.SWalk s f g) (hnot : ¬ w.IsSPath) :
    ∃ w' : H.SWalk s f g, w'.length < w.length := by
  have hlen_pos : 1 ≤ w.nodes.length := by
    cases h : w.nodes with
    | nil => have := w.head_eq; simp [h] at this
    | cons _ _ => simp
  have hhead_elem : w.nodes[0] = f := by
    have := w.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hlast_elem : w.nodes[w.nodes.length - 1] = g := by
    have := w.last_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  by_cases hnodup : w.nodes.Nodup
  · exact shorten_not_spath_nodup w hnot hnodup hlen_pos hhead_elem hlast_elem
  · exact shorten_not_spath_dup w hnodup hlen_pos hhead_elem hlast_elem

/-- **Section 4.4 (Definition 10 & Claims C4.4.5 inclusions, C4.4.6 shortening)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
For any hypergraph `H` and any `s : ℕ` (in particular `s ≥ 1`):
1. Open and closed walk hierarchies hold unconditionally:
   `IsSPath → IsSMeander → IsSTrace` and `IsSCycle → IsClosedSMeander → IsClosedSTrace`.
2. Constructive shortening: every `s`-walk `w` from `f` to `g` can be shortened to an `s`-path `p`
   from `f` to `g` with `p.length ≤ w.length`.
3. Every shortest `s`-walk between `a, b ∈ E_s` is already an `s`-path.
4. `s`-distance equals the infimum of lengths of `s`-paths between `a` and `b`. -/
theorem thm_shortest_swalk_eq_spath
    {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ) :
    (∀ {f g : I} (w : H.SWalk s f g),
      (w.IsSPath → w.IsSMeander) ∧ (w.IsSMeander → w.IsSTrace) ∧
      (w.IsSCycle → w.IsClosedSMeander) ∧ (w.IsClosedSMeander → w.IsClosedSTrace)) ∧
    (∀ {f g : I} (w : H.SWalk s f g), ∃ p : H.SWalk s f g, p.IsSPath ∧ p.length ≤ w.length) ∧
    (∀ (a b : H.EsType s) (w : H.SWalk s a.val b.val),
      (w.length : ℕ∞) = H.sDist s a b → w.IsSPath) ∧
    (∀ a b : H.EsType s,
      H.sDist s a b = sInf {d : ℕ∞ | ∃ p : H.SWalk s a.val b.val, p.IsSPath ∧
        d = (p.length : ℕ∞)}) := by
  have hshort : ∀ {f g : I} (w : H.SWalk s f g), ∃ p : H.SWalk s f g, p.IsSPath ∧
    p.length ≤ w.length := by
    intro f g w
    have hind : ∀ n : ℕ, ∀ w : H.SWalk s f g, w.length ≤ n →
        ∃ p : H.SWalk s f g, p.IsSPath ∧ p.length ≤ w.length := by
      intro n
      induction n with
      | zero =>
        intro w hw
        by_cases hp : w.IsSPath
        · exact ⟨w, hp, le_rfl⟩
        · obtain ⟨w', hw'⟩ := shorten_not_spath w hp
          omega
      | succ n ih =>
        intro w hw
        by_cases hp : w.IsSPath
        · exact ⟨w, hp, le_rfl⟩
        · obtain ⟨w', hw'⟩ := shorten_not_spath w hp
          obtain ⟨p, hpp, hplen⟩ := ih w' (by omega)
          exact ⟨p, hpp, le_trans hplen (le_of_lt hw')⟩
    exact hind w.length w le_rfl
  refine ⟨fun _ => ⟨fun h => h.left, fun h => h.left, fun h => h.left, fun h => h.left⟩,
    hshort, ?_, ?_⟩
  · intro a b w hlen
    by_contra hnot
    obtain ⟨w', hw'⟩ := shorten_not_spath w hnot
    have hle : H.sDist s a b ≤ (w'.length : ℕ∞) :=
      csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨w', rfl⟩
    rw [← hlen] at hle
    have : w.length ≤ w'.length := by exact_mod_cast hle
    omega
  · intro a b
    apply le_antisymm
    · rw [Hypergraph.sDist]
      refine sInf_le_sInf ?_
      rintro d ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
    · rw [Hypergraph.sDist]
      refine le_sInf ?_
      rintro d ⟨w, rfl⟩
      obtain ⟨p, hp, hplen⟩ := hshort w
      have hle : sInf {d : ℕ∞ | ∃ p : H.SWalk s a.val b.val, p.IsSPath ∧ d = (p.length : ℕ∞)} ≤
          (p.length : ℕ∞) :=
        csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨p, hp, rfl⟩
      exact le_trans hle (by exact_mod_cast hplen)

/-! #### Private witness helpers for `thm_walk_hierarchy_strict` -/

private lemma fin_core_card (s k : ℕ) :
    (Finset.univ.filter fun x : Fin (s + k) => x.val < s).card = s := by
  have hbij : (Finset.univ : Finset (Fin s)).card =
      (Finset.univ.filter fun x : Fin (s + k) => x.val < s).card := by
    refine Finset.card_bij (fun (r : Fin s) _ => (⟨r.val, by omega⟩ : Fin (s + k))) ?_ ?_ ?_
    · intro r _; simp [r.isLt]
    · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma hierarchy_walk_not_trace (s : ℕ) :
    ∃ (H : Hypergraph (Fin (s + 2)) (Fin 2)) (f g : Fin 2) (w : H.SWalk s f g),
      Function.Injective H.edges ∧ f ≠ g ∧ ¬ w.IsSTrace ∧ ¬ w.IsClosedSTrace := by
  let core : Finset (Fin (s + 2)) := Finset.univ.filter fun x => x.val < s
  let v0 : Fin (s + 2) := ⟨s, by omega⟩
  let v1 : Fin (s + 2) := ⟨s + 1, by omega⟩
  let H : Hypergraph (Fin (s + 2)) (Fin 2) := ⟨fun i =>
    match i with
    | 0 => insert v0 core
    | 1 => insert v1 core⟩
  have hv0_not : v0 ∉ core := by simp [core, v0]
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hinter : H.edges 0 ∩ H.edges 1 = core := by
    ext x
    simp only [H, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | hx, h2 | hx'⟩
      · exact absurd (h1.symm.trans h2) hv01
      · exact hx'
      · exact hx
      · exact hx
    · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
  have hsadj01 : H.SAdj s 0 1 := ⟨by decide, by rw [hinter]; exact (fin_core_card s 2).ge⟩
  have hsadj10 : H.SAdj s 1 0 :=
    ⟨by decide, by rw [Finset.inter_comm, hinter]; exact (fin_core_card s 2).ge⟩
  let w : H.SWalk s 0 1 :=
    { nodes := [0, 1, 0, 1]
      head_eq := rfl
      last_eq := rfl
      start_large :=
        le_trans (fin_core_card s 2).ge (Finset.card_le_card (Finset.subset_insert _ _))
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨hsadj01, hsadj10, hsadj01, List.isChain_singleton _⟩ }
  refine ⟨H, 0, 1, w, ?_, by decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have : v0 ∈ H.edges 1 := by rw [← hij]; simp [H]
      simp [H, hv01, hv0_not] at this
    · exfalso
      have : v0 ∈ H.edges 1 := by rw [hij]; simp [H]
      simp [H, hv01, hv0_not] at this
    · rfl
  · simp [Hypergraph.SWalk.IsSTrace, w]
  · intro hcl
    exact (by decide : (0 : Fin 2) ≠ 1) hcl.left

private lemma hierarchy_trace_not_meander (s : ℕ) :
    ∃ (H : Hypergraph (Fin (s + 3)) (Fin 3)) (a b : H.EsType s) (w : H.SWalk s a.val b.val)
      (p : (H.sLineGraph s).Walk a b),
      Function.Injective H.edges ∧ p.IsPath ∧ p.support.map Subtype.val = w.nodes ∧
      w.IsSTrace ∧ ¬ w.IsSMeander := by
  let core : Finset (Fin (s + 3)) := Finset.univ.filter fun x => x.val < s
  let v0 : Fin (s + 3) := ⟨s, by omega⟩
  let v1 : Fin (s + 3) := ⟨s + 1, by omega⟩
  let v2 : Fin (s + 3) := ⟨s + 2, by omega⟩
  let H : Hypergraph (Fin (s + 3)) (Fin 3) := ⟨fun i =>
    match i with
    | 0 => insert v0 core
    | 1 => insert v1 core
    | 2 => insert v2 core⟩
  have hv0_not : v0 ∉ core := by simp [core, v0]
  have hv1_not : v1 ∉ core := by simp [core, v1]
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hv12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
  have hv02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
  have hinter01 : H.edges 0 ∩ H.edges 1 = core := by
    ext x; simp only [H, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | hx, h2 | hx'⟩
      · exact absurd (h1.symm.trans h2) hv01
      · exact hx'
      · exact hx
      · exact hx
    · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
  have hinter12 : H.edges 1 ∩ H.edges 2 = core := by
    ext x; simp only [H, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | hx, h2 | hx'⟩
      · exact absurd (h1.symm.trans h2) hv12
      · exact hx'
      · exact hx
      · exact hx
    · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
  have ha0 : s ≤ (H.edges 0).card :=
    le_trans (fin_core_card s 3).ge (Finset.card_le_card (Finset.subset_insert _ _))
  have ha2 : s ≤ (H.edges 2).card :=
    le_trans (fin_core_card s 3).ge (Finset.card_le_card (Finset.subset_insert _ _))
  let a : H.EsType s := ⟨0, ha0⟩
  let b : H.EsType s := ⟨2, ha2⟩
  let w : H.SWalk s a.val b.val :=
    { nodes := [0, 1, 2]
      head_eq := rfl
      last_eq := rfl
      start_large := ha0
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨⟨by decide, by rw [hinter01]; exact (fin_core_card s 3).ge⟩,
          ⟨by decide, by rw [hinter12]; exact (fin_core_card s 3).ge⟩,
          List.isChain_singleton _⟩ }
  let p : (H.sLineGraph s).Walk a b := sWalkEquivLineWalk H s a b w
  have hp_supp : p.support.map Subtype.val = w.nodes :=
    sWalkEquivLineWalk_support_map H s a b w
  have hp_path : p.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    have hnodup_map : (p.support.map Subtype.val).Nodup := by
      rw [hp_supp]
      dsimp only [w]
      decide
    exact List.Nodup.of_map Subtype.val hnodup_map
  refine ⟨H, a, b, w, p, ?_, hp_path, hp_supp, by simp [Hypergraph.SWalk.IsSTrace, w], ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have : v0 ∈ H.edges 1 := by rw [← hij]; simp [H]
      simp [H, hv01, hv0_not] at this
    · exfalso; have : v0 ∈ H.edges 2 := by rw [← hij]; simp [H]
      simp [H, hv02, hv0_not] at this
    · exfalso; have : v0 ∈ H.edges 1 := by rw [hij]; simp [H]
      simp [H, hv01, hv0_not] at this
    · rfl
    · exfalso; have : v1 ∈ H.edges 2 := by rw [← hij]; simp [H]
      simp [H, hv12, hv1_not] at this
    · exfalso; have : v0 ∈ H.edges 2 := by rw [hij]; simp [H]
      simp [H, hv02, hv0_not] at this
    · exfalso; have : v1 ∈ H.edges 2 := by rw [hij]; simp [H]
      simp [H, hv12, hv1_not] at this
    · rfl
  · intro hmeander
    have hnd := hmeander.right
    simp only [Hypergraph.SWalk.intersections, w, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.map_cons, List.map_nil, hinter01, hinter12, List.nodup_cons,
      List.mem_singleton] at hnd
    exact hnd.left trivial

private lemma hierarchy_meander_not_path (s : ℕ) :
    ∃ (H : Hypergraph (Fin (s + 3)) (Fin 3)) (f g : Fin 3) (w : H.SWalk s f g),
      Function.Injective H.edges ∧ w.IsSMeander ∧ ¬ w.IsSPath := by
  let core : Finset (Fin (s + 3)) := Finset.univ.filter fun x => x.val < s
  let v0 : Fin (s + 3) := ⟨s, by omega⟩
  let v1 : Fin (s + 3) := ⟨s + 1, by omega⟩
  let v2 : Fin (s + 3) := ⟨s + 2, by omega⟩
  let H : Hypergraph (Fin (s + 3)) (Fin 3) := ⟨fun i =>
    match i with
    | 0 => insert v1 core
    | 1 => insert v0 core
    | 2 => insert v2 (insert v0 core)⟩
  have hv0_not : v0 ∉ core := by simp [core, v0]
  have hv1_not : v1 ∉ core := by simp [core, v1]
  have hv2_not : v2 ∉ core := by simp [core, v2]
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hv12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v1, v2] at this
  have hv02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
  have hinter01 : H.edges 0 ∩ H.edges 1 = core := by
    ext x; simp only [H, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | hx, h2 | hx'⟩
      · exact absurd (h1.symm.trans h2) hv01.symm
      · exact hx'
      · exact hx
      · exact hx
    · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
  have hinter12 : H.edges 1 ∩ H.edges 2 = insert v0 core := by
    ext x; simp only [H, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h1; exact ⟨h1, Or.inr h1⟩
  let w : H.SWalk s 0 2 :=
    { nodes := [0, 1, 2]
      head_eq := rfl
      last_eq := rfl
      start_large :=
        le_trans (fin_core_card s 3).ge (Finset.card_le_card (Finset.subset_insert _ _))
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        have h12_card : s ≤ (H.edges 1 ∩ H.edges 2).card := by
          rw [hinter12]
          exact le_trans (fin_core_card s 3).ge (Finset.card_le_card (Finset.subset_insert _ _))
        exact ⟨⟨by decide, by rw [hinter01]; exact (fin_core_card s 3).ge⟩,
          ⟨by decide, h12_card⟩,
          List.isChain_singleton _⟩ }
  refine ⟨H, 0, 2, w, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have : v1 ∈ H.edges 1 := by rw [← hij]; simp [H]
      simp [H, hv01.symm, hv1_not] at this
    · exfalso; have : v1 ∈ H.edges 2 := by rw [← hij]; simp [H]
      simp [H, hv01.symm, hv12, hv1_not] at this
    · exfalso; have : v1 ∈ H.edges 1 := by rw [hij]; simp [H]
      simp [H, hv01.symm, hv1_not] at this
    · rfl
    · exfalso; have : v2 ∈ H.edges 1 := by rw [hij]; simp [H]
      simp [H, hv02.symm, hv2_not] at this
    · exfalso; have : v1 ∈ H.edges 2 := by rw [hij]; simp [H]
      simp [H, hv01.symm, hv12, hv1_not] at this
    · exfalso; have : v2 ∈ H.edges 1 := by rw [← hij]; simp [H]
      simp [H, hv02.symm, hv2_not] at this
    · rfl
  · refine ⟨by simp [Hypergraph.SWalk.IsSTrace, w], ?_⟩
    simp only [Hypergraph.SWalk.intersections, w, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.map_cons, List.map_nil, hinter01, hinter12, List.nodup_cons,
      List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro heq
    have : v0 ∈ core := by rw [heq]; simp
    exact hv0_not this
  · intro hpath
    have hpair := hpath.right
    simp only [Hypergraph.SWalk.intersections, w, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.map_cons, List.map_nil, hinter01, hinter12, List.pairwise_cons,
      List.mem_singleton, forall_eq] at hpair
    exact hpair.left.left (Finset.subset_insert _ _)

/-- **Section 4.4 (Definition 10 & Claims C4.4.3, C4.4.5 strictness)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
For every `s : ℕ` (in particular `s ≥ 1`), every inclusion in the hierarchy
`s-path ⊂ s-meander ⊂ s-trace ⊂ s-walk` is strict, even on finite hypergraphs with pairwise
distinct hyperedges:
1. There is an open `s`-walk (`f ≠ g`) that is neither an open `s`-trace nor a closed `s`-trace.
2. There is an `s`-trace `w` whose vertex sequence is a genuine simple path `p` in `L_s(H)`
   (directly certifying Claim C4.4.3) that is not an `s`-meander (and hence not an `s`-path).
3. There is an `s`-meander that is not an `s`-path. -/
theorem thm_walk_hierarchy_strict (s : ℕ) :
    (∃ (H : Hypergraph (Fin (s + 2)) (Fin 2)) (f g : Fin 2) (w : H.SWalk s f g),
      Function.Injective H.edges ∧ f ≠ g ∧ ¬ w.IsSTrace ∧ ¬ w.IsClosedSTrace) ∧
    (∃ (H : Hypergraph (Fin (s + 3)) (Fin 3)) (a b : H.EsType s) (w : H.SWalk s a.val b.val)
      (p : (H.sLineGraph s).Walk a b),
      Function.Injective H.edges ∧ p.IsPath ∧ p.support.map Subtype.val = w.nodes ∧
      w.IsSTrace ∧ ¬ w.IsSMeander) ∧
    (∃ (H : Hypergraph (Fin (s + 3)) (Fin 3)) (f g : Fin 3) (w : H.SWalk s f g),
      Function.Injective H.edges ∧ w.IsSMeander ∧ ¬ w.IsSPath) :=
  ⟨hierarchy_walk_not_trace s, hierarchy_trace_not_meander s, hierarchy_meander_not_path s⟩

/-! #### Private helpers for `thm_graph_open_one_trace_is_path` -/

private lemma dual_sadj_one_iff_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (Hypergraph.ofSimpleGraph G).dual.SAdj 1 a b ↔ G.Adj a b := by
  simp only [Hypergraph.SAdj, Finset.one_le_card, Finset.Nonempty, Finset.mem_inter,
    Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ, true_and,
    Sym2.mem_toFinset]
  constructor
  · rintro ⟨hne, ⟨⟨e, he⟩, ha, hb⟩⟩
    rcases e with ⟨x, y⟩
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]; exact he
    · rw [ha, hb]; exact he.symm
    · exact absurd (ha.trans hb.symm) hne
  · intro hab
    exact ⟨hab.ne, ⟨⟨s(a, b), hab⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩

private def gWalkToDualSWalk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hx : 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges x).card) :
    G.Walk x y → (Hypergraph.ofSimpleGraph G).dual.SWalk 1 x y
  | .nil => Hypergraph.SWalk.nil _ 1 x hx
  | @SimpleGraph.Walk.cons _ _ a c b hadj q =>
    have hs : (Hypergraph.ofSimpleGraph G).dual.SAdj 1 a c :=
      (dual_sadj_one_iff_adj G a c).mpr hadj
    have hc : 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges c).card :=
      le_trans hs.right (Finset.card_le_card Finset.inter_subset_right)
    let wq := gWalkToDualSWalk G hc q
    { nodes := a :: wq.nodes
      head_eq := rfl
      last_eq := by
        cases h : wq.nodes with
        | nil => have := wq.head_eq; simp [h] at this
        | cons z tz =>
          have hl := wq.last_eq; rw [h] at hl
          simpa [List.getLast?_cons_cons] using hl
      start_large := hx
      step_adj := by
        cases h : wq.nodes with
        | nil => have := wq.head_eq; simp [h] at this
        | cons z tz =>
          have hzc : z = c := by have := wq.head_eq; rw [h] at this; simpa using this
          rw [List.isChain_cons_cons]
          refine ⟨hzc ▸ hs, ?_⟩
          have := wq.step_adj; rwa [h] at this }

private lemma gWalkToDualSWalk_nodes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hx : 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges x).card) (p : G.Walk x y) :
    (gWalkToDualSWalk G hx p).nodes = p.support := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [gWalkToDualSWalk, SimpleGraph.Walk.support_cons, ih]

private def dualListToGWalk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (L : List V) → ∀ {x y : V},
      L.head? = some x → L.getLast? = some y →
      L.IsChain ((Hypergraph.ofSimpleGraph G).dual.SAdj 1) → G.Walk x y
  | [], _, _, hh, _, _ => by simp at hh
  | [a], x, y, hh, hl, _ => by
    have hax : a = x := by simpa using hh
    have hay : a = y := by simpa using hl
    exact SimpleGraph.Walk.nil.copy hax hay
  | a :: b :: tl, x, y, hh, hl, hch => by
    have hax : a = x := by simpa using hh
    rw [List.isChain_cons_cons] at hch
    have hl' : (b :: tl).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
    have hab : G.Adj x b := hax ▸ (dual_sadj_one_iff_adj G a b).mp hch.left
    exact SimpleGraph.Walk.cons hab (dualListToGWalk G (b :: tl) rfl hl' hch.right)

private lemma dualListToGWalk_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (L : List V) {x y : V}
      (hh : L.head? = some x) (hl : L.getLast? = some y)
      (hch : L.IsChain ((Hypergraph.ofSimpleGraph G).dual.SAdj 1)),
      (dualListToGWalk G L hh hl hch).support = L
  | [], _, _, hh, _, _ => by simp at hh
  | [a], x, y, hh, hl, _ => by
    have hax : a = x := by simpa using hh
    simp [dualListToGWalk, hax]
  | a :: b :: tl, x, y, hh, hl, hch => by
    have hax : a = x := by simpa using hh
    simp only [dualListToGWalk, SimpleGraph.Walk.support_cons, hax]
    congr 1
    exact dualListToGWalk_support G (b :: tl) rfl _ _

/-- **Section 4.4 (Graph case & equivalence, Claims C4.4.1 & C4.4.2 repaired per Errata E8a–E8b)**
(EPJ Data Science 9, Art. 16, Sec. 4.4).
For any finite simple graph `G`:
1. Every open `1`-trace on `G*` is automatically a `1`-meander and a `1`-path (no edge can repeat
   in a vertex-simple open walk, repairing Erratum E8a).
2. For all non-isolated vertices `u, v ∈ (E(G*))_1`, open `1`-paths (equivalently `1`-meanders and
   `1`-traces) on `G*` are in canonical vertex-sequence-preserving bijection with graph paths
   `G.Path u v` on `G` (repairing Erratum E8b to `s = 1` and non-isolated endpoints). -/
theorem thm_graph_open_one_trace_is_path
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ (u v : V) (w : (Hypergraph.ofSimpleGraph G).dual.SWalk 1 u v),
      w.IsSTrace → w.IsSPath) ∧
    (∀ u v : (Hypergraph.ofSimpleGraph G).dual.EsType 1,
      ∃ e : {w : (Hypergraph.ofSimpleGraph G).dual.SWalk 1 u.val v.val // w.IsSPath} ≃
          G.Path u.val v.val,
        ∀ w, (e w).val.support = w.val.nodes) := by
  let H := (Hypergraph.ofSimpleGraph G).dual
  have h_sadj_iff := dual_sadj_one_iff_adj G
  have h_inter_eq : ∀ a b : V, H.SAdj 1 a b →
      ∃ hab : G.Adj a b, H.edges a ∩ H.edges b = {⟨s(a, b), hab⟩} := by
    intro a b hsadj
    have hab : G.Adj a b := (h_sadj_iff a b).mp hsadj
    refine ⟨hab, ?_⟩
    ext ⟨e, he⟩
    simp only [H, Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Sym2.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro hm
      apply Subtype.ext
      rcases e with ⟨x, y⟩
      simp only [Sym2.mem_iff] at hm
      rcases hm with ⟨ha | ha, hb | hb⟩
      · exact absurd (ha.trans hb.symm) hab.ne
      · dsimp; rw [ha, hb]
      · dsimp; rw [ha, hb]; exact Sym2.eq_swap
      · exact absurd (ha.trans hb.symm) hab.ne
    · intro h
      have heq : e = s(a, b) := congrArg Subtype.val h
      subst heq
      exact ⟨Sym2.mem_mk_left a b, Sym2.mem_mk_right a b⟩
  have htrace_to_path : ∀ (u v : V) (w : H.SWalk 1 u v), w.IsSTrace → w.IsSPath := by
    intro u v w htrace
    have hpair : ∀ (L : List V), L.Nodup → L.IsChain (H.SAdj 1) →
        ((L.zip L.tail).map fun p => H.edges p.fst ∩ H.edges p.snd).Pairwise
          (fun A B => ¬ A ⊆ B ∧ ¬ B ⊆ A) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro hnd hch
        cases tl with
        | nil => simp
        | cons b tl2 =>
          simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.pairwise_cons]
          rw [List.nodup_cons] at hnd
          rw [List.isChain_cons_cons] at hch
          refine ⟨?_, ih hnd.right hch.right⟩
          intro B hB
          rw [List.mem_map] at hB
          rcases hB with ⟨⟨x, y⟩, hxy_mem, rfl⟩
          have hchain_zip : ∀ (M : List V) (q : V × V),
              M.IsChain (H.SAdj 1) → q ∈ M.zip M.tail → H.SAdj 1 q.fst q.snd := by
            intro M
            induction M with
            | nil => intro _ _ hq; simp at hq
            | cons m mt im =>
              intro q hm hq
              cases mt with
              | nil => simp at hq
              | cons m2 mt2 =>
                simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq
                rw [List.isChain_cons_cons] at hm
                rcases hq with rfl | hq'
                · exact hm.left
                · exact im q hm.right hq'
          obtain ⟨hab, hI_ab⟩ := h_inter_eq a b hch.left
          obtain ⟨hxy, hI_xy⟩ := h_inter_eq x y (hchain_zip (b :: tl2) (x, y) hch.right hxy_mem)
          rw [hI_ab, hI_xy]
          have hne_edge : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(x, y), hxy⟩ := by
            intro heq
            have hsym : s(a, b) = s(x, y) := congrArg Subtype.val heq
            have hx_in : x ∈ b :: tl2 := (List.of_mem_zip hxy_mem).left
            have hy_in : y ∈ b :: tl2 := List.mem_cons_of_mem b (List.of_mem_zip hxy_mem).right
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnd.left hx_in
            · exact hnd.left hy_in
          exact ⟨by simp [hne_edge], by simp [hne_edge.symm]⟩
    have hp := hpair w.nodes htrace w.step_adj
    exact ⟨⟨htrace, hp.imp fun {A B} h => fun (heq : A =
      B) => h.left (heq ▸ Finset.Subset.refl A)⟩, hp⟩
  refine ⟨htrace_to_path, ?_⟩
  intro u v
  have hgwalk_ext : ∀ {x y : V} {p q : G.Walk x y}, p.support = q.support → p = q := by
    intro x y p q hsupp
    induction p with
    | nil => cases q with | nil => rfl | cons _ _ => simp at hsupp
    | cons ha r₁ ih =>
      cases q with
      | nil => simp at hsupp
      | cons hb r₂ =>
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp
        have hhead : ∀ {a b} (r : G.Walk a b), r.support.head? = some a :=
          fun r => by cases r <;> rfl
        have hmid : some _ = some _ := (hhead r₁).symm.trans (by rw [hsupp.right, hhead r₂])
        simp only [Option.some.injEq] at hmid
        cases hmid
        congr 1
        exact ih hsupp.right
  let e : {w : H.SWalk 1 u.val v.val // w.IsSPath} ≃ G.Path u.val v.val :=
    { toFun := fun ⟨w, hw⟩ =>
        ⟨dualListToGWalk G w.nodes w.head_eq w.last_eq w.step_adj,
          SimpleGraph.Walk.IsPath.mk' (by rw [dualListToGWalk_support]; exact hw.left.left)⟩
      invFun := fun ⟨p, hp⟩ =>
        ⟨gWalkToDualSWalk G u.property p,
          htrace_to_path u.val v.val _
            (by rw [Hypergraph.SWalk.IsSTrace, gWalkToDualSWalk_nodes]; exact hp.support_nodup)⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (swalk_ext (by
        rw [gWalkToDualSWalk_nodes, dualListToGWalk_support]))
      right_inv := fun ⟨p, _⟩ => Subtype.ext (hgwalk_ext (by
        rw [dualListToGWalk_support, gWalkToDualSWalk_nodes])) }
  exact ⟨e, fun ⟨w, _⟩ => dualListToGWalk_support G w.nodes w.head_eq w.last_eq w.step_adj⟩

end Papers.epjds_s13688_020_00231_0
end
end
