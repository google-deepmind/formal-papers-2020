module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Combined Algebraic
   Properties in Gaussian and Quaternion Ring", arXiv:2010.10306,
   https://arxiv.org/abs/2010.10306v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2010_10306/README.md.
-/

public import Papers.arxiv_2010_10306.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Semigroup

/-!
# Stone--Čech Subsystem Theorems, Central Sets Theorem, and `J`/`C` Characterizations

This module formalizes the Stone--Čech and sum-subsystem theorems from Section 2 (prior to the
Gaussian-integer development) of Aninda Chakraborty, *Combined Algebraic Properties in Gaussian
and Quaternion Ring* (`arXiv:2010.10306`), stated on canonical `Mathlib` and `PaperLib`
carriers (`ℕ+`, `Ultrafilter`, `Set.IsAddCentralSet`, `Set.IsAddCentralStarSet`, `Set.IsAddJSet`,
`Set.IsAddCSet`, `Set.IsAddCStarSet`, `Set.IsIPStar`).

## Main declarations

- `ipStar_sum_subsystem_fs_fp`: every `IP*` set in `ℕ+` contains `FS(y) ∪ FP(y)` for a sum
  subsystem `y` of any sequence `x`.
- `centralStar_minimalSeq_sum_subsystem_fs_fp`: every `central*` set in `ℕ+` contains
  `FS(y) ∪ FP(y)` for a sum subsystem `y` of any minimal sequence `x`.
- `central_sets_theorem`: every additively central set in an `AddCommSemigroup` is an additive
  $C$-set.
- `jSet_iff_inter_addJUltrafilters_nonempty`, `cSet_iff_exists_idempotent_addJUltrafilters`,
  `ipStar_imp_cStar_and_centralStar`: ultrafilter characterizations of $J$-sets and $C$-sets and
  the `IP* → C* → central*` implication chain.
- `cStar_almostMinimalSeq_sum_subsystem_fs_fp`: every `C*` set in `ℕ+` contains `FS(y) ∪ FP(y)`
  for a sum subsystem `y` of any almost minimal sequence `x`.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`, Section 2):
  - Theorem 2.2 (`main.tex:150-155`): `ipStar_sum_subsystem_fs_fp`.
  - Theorem 2.4 (`main.tex:169-175`): `centralStar_minimalSeq_sum_subsystem_fs_fp`.
  - Theorem 2.5 (`main.tex:180-196`): `central_sets_theorem`.
  - Theorem 2.8 (`main.tex:233-241`) and display (`main.tex:253`):
    `jSet_iff_inter_addJUltrafilters_nonempty`, `cSet_iff_exists_idempotent_addJUltrafilters`,
    `ipStar_imp_cStar_and_centralStar`.
  - Theorem 2.11 (`main.tex:271-279`): `cStar_almostMinimalSeq_sum_subsystem_fs_fp`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306

open scoped PaperLib.UltrafilterSemigroup

private structure PartialSubsys (A : Set ℕ+) (p : Ultrafilter ℕ+) (x : ℕ+ → ℕ+) (n : ℕ) where
  y : Fin (n + 1) → ℕ+
  H : Fin (n + 1) → Finset ℕ+
  hH : ∀ i, (H i).Nonempty
  hlt : ∀ i : Fin n, (H i.castSucc).max' (hH _) < (H i.succ).min' (hH _)
  hy : ∀ i, y i = (H i).nonemptyAddSum (hH i) x
  hFS : ∀ K : Finset (Fin (n + 1)), (hK : K.Nonempty) →
    K.nonemptyAddSum hK y ∈ Ultrafilter.betaAddStar p A
  hFP : ∀ K : Finset (Fin (n + 1)), K.Nonempty → ∏ i ∈ K, y i ∈ A

private lemma fin_succ_finset_decomp {n : ℕ} (K : Finset (Fin (n + 2))) (hK : K.Nonempty) :
    K = {Fin.last (n + 1)} ∨
    (∃ K₀ : Finset (Fin (n + 1)), K₀.Nonempty ∧
      Fin.last (n + 1) ∉ K₀.map Fin.castSuccEmb ∧
      K = insert (Fin.last (n + 1)) (K₀.map Fin.castSuccEmb)) ∨
    (∃ K₀ : Finset (Fin (n + 1)), K₀.Nonempty ∧ K = K₀.map Fin.castSuccEmb) := by
  classical
  let K₀ : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.castSucc ∈ K
  by_cases hlast : Fin.last (n + 1) ∈ K
  · rcases K₀.eq_empty_or_nonempty with hK₀e | hK₀ne
    · refine Or.inl (Finset.ext fun i ↦ ?_)
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · refine ⟨fun hi ↦ ?_,
          fun hj ↦ absurd (Finset.mem_singleton.mp hj) (Fin.castSucc_ne_last j)⟩
        have hj : j ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩
        exact absurd (hK₀e ▸ hj) (Finset.notMem_empty j)
      · simp [hlast]
    · refine Or.inr (Or.inl ⟨K₀, hK₀ne, by simp [Fin.castSucc_ne_last], Finset.ext fun i ↦ ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, K₀,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp [Fin.castSucc_inj, Fin.castSucc_ne_last]
      · simp [hlast]
  · have hK₀ne : K₀.Nonempty := by
      obtain ⟨i, hi⟩ := hK
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      exacts [⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩, absurd hi hlast]
    refine Or.inr (Or.inr ⟨K₀, hK₀ne, Finset.ext fun i ↦ ?_⟩)
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, K₀, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [Fin.castSucc_inj]
    · exact ⟨fun h ↦ absurd h hlast, fun ⟨j, _, he⟩ ↦ absurd he (Fin.castSucc_ne_last j)⟩

private lemma partialSubsys_step {A : Set ℕ+} {p : Ultrafilter ℕ+} {x : ℕ+ → ℕ+}
    (hp_tail : p ∈ Ultrafilter.tailFinsetSumsClosure x) (hpp : p + p = p)
    (hA : A ∈ p) (hA_left : ∀ s ∈ A, Set.leftPreimageSet s A ∈ p)
    (n : ℕ) (d : PartialSubsys A p x n) :
    ∃ d' : PartialSubsys A p x (n + 1),
      ∀ i : Fin (n + 1), d'.y i.castSucc = d.y i ∧ d'.H i.castSucc = d.H i := by
  classical
  let B := Ultrafilter.betaAddStar p A
  let m : ℕ+ := (d.H (Fin.last n)).max' (d.hH _) + 1
  let P : Finset (Finset (Fin (n + 1))) := Finset.univ.filter Finset.Nonempty
  let E₁ : Set ℕ+ :=
    {s : ℕ+ | ∃ (K : Finset (Fin (n + 1))) (hK : K.Nonempty), K.nonemptyAddSum hK d.y = s}
  let E₂ : Set ℕ+ := {s : ℕ+ | ∃ K : Finset (Fin (n + 1)), K.Nonempty ∧ ∏ i ∈ K, d.y i = s}
  have hE₁_fin : E₁.Finite := ((P.attach.image fun K ↦
    K.1.nonemptyAddSum (Finset.mem_filter.mp K.2).2 d.y).finite_toSet).subset
    fun _ ⟨K, hK, hs⟩ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩⟩, Finset.mem_attach _ _, hs⟩)
  have hE₂_fin : E₂.Finite := ((P.image fun K ↦ ∏ i ∈ K, d.y i).finite_toSet).subset
    fun _ ⟨K, hK, hs⟩ ↦ Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩, hs⟩)
  have hT_mem : Set.tailFinsetSums x m ∩ B ∩ (⋂ s ∈ E₁, Set.leftAddPreimageSet s B) ∩
      (⋂ s ∈ E₂, Set.leftPreimageSet s A) ∈ p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail m)
      (Ultrafilter.betaAddStar_mem_of_add_self hpp hA))
      ((Filter.biInter_mem hE₁_fin).mpr fun _ ⟨K, hK, hs⟩ ↦
        hs ▸ Ultrafilter.leftAddPreimageSet_betaAddStar_mem hpp (d.hFS K hK)))
      ((Filter.biInter_mem hE₂_fin).mpr fun _ ⟨K, hK, hs⟩ ↦ hs ▸ hA_left _ (d.hFP K hK))
  obtain ⟨z, ⟨⟨⟨Hz_tail, hzB⟩, hzE₁⟩, hzE₂⟩⟩ := Ultrafilter.nonempty_of_mem hT_mem
  obtain ⟨Hₙ, hHₙ, hHₙ_ge, hz_eq⟩ := Set.mem_tailFinsetSums_iff.mp Hz_tail
  let y' : Fin (n + 2) → ℕ+ := Fin.snoc d.y z
  let H' : Fin (n + 2) → Finset ℕ+ := Fin.snoc d.H Hₙ
  have hycast : ∀ k : Fin (n + 1), y' k.castSucc = d.y k := fun k ↦ by simp [y']
  have hHcast : ∀ k : Fin (n + 1), H' k.castSucc = d.H k := fun k ↦ by simp [H']
  have hH' : ∀ i, (H' i).Nonempty := fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simpa [H'] using d.hH j
    · simpa [H'] using hHₙ
  have hy'_eq : ∀ i, y' i = (H' i).nonemptyAddSum (hH' i) x := fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [hycast, d.hy j]
      exact (Finset.nonemptyAddSum_congr (hHcast j) fun _ _ ↦ rfl).symm
    · rw [show y' (Fin.last (n + 1)) = z from Fin.snoc_last _ _, ← hz_eq]
      exact (Finset.nonemptyAddSum_congr (by simp [H']) fun _ _ ↦ rfl).symm
  have hlt' : ∀ i : Fin (n + 1), (H' i.castSucc).max' (hH' _) < (H' i.succ).min' (hH' _) := by
    intro i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hmax : (H' j.castSucc.castSucc).max' (hH' _) ∈ d.H j.castSucc :=
        (congrArg ((H' j.castSucc.castSucc).max' (hH' _) ∈ ·) (hHcast j.castSucc)).mp
          (Finset.max'_mem _ _)
      have heq : H' j.castSucc.succ = d.H j.succ := by rw [Fin.succ_castSucc, hHcast j.succ]
      have hmin : (H' j.castSucc.succ).min' (hH' _) ∈ d.H j.succ :=
        (congrArg ((H' j.castSucc.succ).min' (hH' _) ∈ ·) heq).mp (Finset.min'_mem _ _)
      exact lt_of_le_of_lt (Finset.le_max' _ _ hmax)
        (lt_of_lt_of_le (d.hlt j) (Finset.min'_le _ _ hmin))
    · have hmax : (H' (Fin.last n).castSucc).max' (hH' _) ∈ d.H (Fin.last n) :=
        (congrArg ((H' (Fin.last n).castSucc).max' (hH' _) ∈ ·) (hHcast (Fin.last n))).mp
          (Finset.max'_mem _ _)
      have hmin : (H' (Fin.last n).succ).min' (hH' _) ∈ Hₙ := by
        have hmem := Finset.min'_mem (H' (Fin.last n).succ) (hH' _)
        rw [Fin.succ_last] at hmem
        simpa [H'] using hmem
      have hle1 : ((H' (Fin.last n).castSucc).max' (hH' _) : ℕ) ≤
          ((d.H (Fin.last n)).max' (d.hH _) : ℕ) := Finset.le_max' _ _ hmax
      have hle2 : (m : ℕ) ≤ ((H' (Fin.last n).succ).min' (hH' _) : ℕ) := hHₙ_ge _ hmin
      have hm : (m : ℕ) = ((d.H (Fin.last n)).max' (d.hH _) : ℕ) + 1 := rfl
      change ((H' (Fin.last n).castSucc).max' (hH' _) : ℕ) <
        ((H' (Fin.last n).succ).min' (hH' _) : ℕ)
      omega
  have hFS' : ∀ K : Finset (Fin (n + 2)), (hK : K.Nonempty) → K.nonemptyAddSum hK y' ∈ B := by
    intro K hK
    rcases fin_succ_finset_decomp K hK with rfl | ⟨K₀, hK₀, hnot, rfl⟩ | ⟨K₀, hK₀, rfl⟩
    · rw [Finset.nonemptyAddSum_singleton]
      exact (show y' (Fin.last _) = z from Fin.snoc_last _ _) ▸ hzB
    · let K₁ := Finset.cons (Fin.last (n + 1)) (K₀.map Fin.castSuccEmb) hnot
      have hK₁ : K₁.Nonempty := Finset.Nonempty.mono (Finset.subset_cons _) hK₀.map
      have hcongr : (insert (Fin.last (n + 1)) (K₀.map Fin.castSuccEmb)).nonemptyAddSum hK y' =
          K₁.nonemptyAddSum hK₁ y' :=
        Finset.nonemptyAddSum_congr (Finset.cons_eq_insert _ _ _).symm fun _ _ ↦ rfl
      rw [hcongr, Finset.nonemptyAddSum_cons hnot hK₀.map hK₁ y',
        Finset.nonemptyAddSum_map K₀ hK₀ Fin.castSuccEmb hK₀.map y']
      simp only [y', Fin.coe_castSuccEmb, Fin.snoc_castSucc, Fin.snoc_last, add_comm z]
      exact Set.mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp hzE₁ _ ⟨K₀, hK₀, rfl⟩)
    · rw [Finset.nonemptyAddSum_map K₀ hK₀ Fin.castSuccEmb hK₀.map y']
      change K₀.nonemptyAddSum hK₀ (fun t ↦ y' t.castSucc) ∈ B
      rw [show (fun t ↦ y' t.castSucc) = d.y from funext hycast]; exact d.hFS K₀ hK₀
  have hFP' : ∀ K : Finset (Fin (n + 2)), K.Nonempty → ∏ i ∈ K, y' i ∈ A := by
    intro K hK
    rcases fin_succ_finset_decomp K hK with rfl | ⟨K₀, hK₀, hnot, rfl⟩ | ⟨K₀, hK₀, rfl⟩
    · rw [Finset.prod_singleton]
      exact Ultrafilter.betaAddStar_subset p A
        ((show y' (Fin.last _) = z from Fin.snoc_last _ _) ▸ hzB)
    · rw [Finset.prod_insert hnot, Finset.prod_map]
      simp only [y', Fin.coe_castSuccEmb, Fin.snoc_castSucc, Fin.snoc_last, mul_comm z]
      exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hzE₂ _ ⟨K₀, hK₀, rfl⟩)
    · rw [Finset.prod_map]; simp only [y', Fin.coe_castSuccEmb, Fin.snoc_castSucc]
      exact d.hFP K₀ hK₀
  exact ⟨⟨y', H', hH', hlt', hy'_eq, hFS', hFP'⟩, fun i ↦ ⟨hycast i, hHcast i⟩⟩

private lemma exists_sumSubsystem_fs_fp_of_idempotent {A : Set ℕ+} {p : Ultrafilter ℕ+}
    {x : ℕ+ → ℕ+} (hp_tail : p ∈ Ultrafilter.tailFinsetSumsClosure x) (hpp : p + p = p)
    (hA : A ∈ p) (hA_left : ∀ s ∈ A, Set.leftPreimageSet s A ∈ p) :
    ∃ y : ℕ+ → ℕ+, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  obtain ⟨y₀, hy₀_tail, hy₀B⟩ := Ultrafilter.nonempty_of_mem
    (Filter.inter_mem (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail 1)
      (Ultrafilter.betaAddStar_mem_of_add_self hpp hA))
  obtain ⟨H₀, hH₀, _, hy₀_eq⟩ := Set.mem_tailFinsetSums_iff.mp hy₀_tail
  have hK1 : ∀ K : Finset (Fin 1), K.Nonempty → K = {0} := fun K ⟨i, hi⟩ ↦ Finset.ext fun j ↦
    ⟨fun _ ↦ Finset.mem_singleton.mpr (Fin.eq_zero j),
     fun hj ↦ by rwa [Finset.mem_singleton.mp hj, ← Fin.eq_zero i]⟩
  let d₀ : PartialSubsys A p x 0 :=
    { y := fun _ ↦ y₀, H := fun _ ↦ H₀, hH := fun _ ↦ hH₀, hlt := fun i ↦ Fin.elim0 i,
      hy := fun _ ↦ hy₀_eq.symm,
      hFS := fun K hK ↦ by
        rw [Finset.nonemptyAddSum_congr (hH₁ := hK) (hH₂ := Finset.singleton_nonempty 0)
          (hK1 K hK) fun _ _ ↦ rfl, Finset.nonemptyAddSum_singleton]
        exact hy₀B,
      hFP := fun K hK ↦ by
        rw [hK1 K hK, Finset.prod_singleton]; exact Ultrafilter.betaAddStar_subset p A hy₀B }
  let tower : (n : ℕ) → PartialSubsys A p x n :=
    Nat.rec d₀ fun n dn ↦ (partialSubsys_step hp_tail hpp hA hA_left n dn).choose
  have hcoh : ∀ {n m : ℕ} (hnm : n ≤ m) (i : Fin (n + 1)),
      (tower m).y (i.castLE (Nat.succ_le_succ hnm)) = (tower n).y i ∧
      (tower m).H (i.castLE (Nat.succ_le_succ hnm)) = (tower n).H i := by
    intro n m hnm i; induction hnm with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hnk ih =>
      have hs := (partialSubsys_step hp_tail hpp hA hA_left k (tower k)).choose_spec
        (i.castLE (Nat.succ_le_succ hnk))
      exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩
  let y : ℕ+ → ℕ+ := fun k ↦ (tower ((k : ℕ) - 1)).y ⟨(k : ℕ) - 1, Nat.lt_succ_self _⟩
  let H : ℕ+ → Finset ℕ+ := fun k ↦ (tower ((k : ℕ) - 1)).H ⟨(k : ℕ) - 1, Nat.lt_succ_self _⟩
  have hH : ∀ k, (H k).Nonempty := fun k ↦ (tower ((k : ℕ) - 1)).hH _
  have hcoh_k : ∀ {m : ℕ} (k : ℕ+) (hk : (k : ℕ) - 1 ≤ m),
      (tower m).y ⟨(k : ℕ) - 1, Nat.lt_succ_of_le hk⟩ = y k ∧
      (tower m).H ⟨(k : ℕ) - 1, Nat.lt_succ_of_le hk⟩ = H k := fun k hk ↦
    hcoh hk ⟨_, Nat.lt_succ_self _⟩
  refine ⟨y, ?_, ?_⟩
  · rw [isSumSubsystem_def]
    refine ⟨H, hH, fun k ↦ ?_, fun k ↦ (tower ((k : ℕ) - 1)).hy _⟩
    let m : ℕ := (k : ℕ); let i₀ : Fin m := ⟨m - 1, by have := k.pos; omega⟩
    have hk_eq : ((k + 1 : ℕ+) : ℕ) - 1 = m := by rw [PNat.add_coe, PNat.one_coe]; omega
    have hL : (tower m).H i₀.castSucc = H k := (hcoh_k k (by omega)).2
    have hR : (tower m).H i₀.succ = H (k + 1) := by
      have hc := (hcoh_k (k + 1) (by rw [hk_eq])).2
      have hi₀_val : (i₀.succ : ℕ) = m := by
        change (m - 1) + 1 = m
        have := k.pos
        omega
      rwa [show (⟨((k + 1 : ℕ+) : ℕ) - 1, Nat.lt_succ_of_le (by rw [hk_eq])⟩ : Fin (m + 1)) =
        i₀.succ from Fin.ext (by
          change ((k + 1 : ℕ+) : ℕ) - 1 = (i₀.succ : ℕ)
          rw [hk_eq, hi₀_val])] at hc
    exact lt_of_le_of_lt (Finset.le_max' _ _ (hL.symm ▸ Finset.max'_mem _ (hH k)))
      (lt_of_lt_of_le ((tower m).hlt i₀) (Finset.min'_le _ _ (hR.symm ▸ Finset.min'_mem _ (hH _))))
  · have lift_finset : ∀ (K : Finset ℕ+) (hK : K.Nonempty),
        ∃ (N : ℕ) (K' : Finset (Fin (N + 1))) (hK' : K'.Nonempty) (f : Fin (N + 1) ↪ ℕ+),
          K'.map f = K ∧ ∀ i ∈ K', (tower N).y i = y (f i) := by
      classical
      intro K hK; let N : ℕ := (K.max' hK : ℕ) - 1
      let f : Fin (N + 1) ↪ ℕ+ := ⟨fun i ↦ ⟨i.1 + 1, Nat.succ_pos _⟩, fun a b h ↦ by
        have := congrArg PNat.val h; exact Fin.ext (by dsimp at this; omega)⟩
      let K' : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ f i ∈ K
      have hKeq : K'.map f = K := by
        ext k; simp only [Finset.mem_map, K', Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ?_⟩
        have hle : (k : ℕ) ≤ (K.max' hK : ℕ) := Finset.le_max' K k hk
        let i : Fin (N + 1) := ⟨(k : ℕ) - 1, by dsimp [N]; have := k.pos; omega⟩
        have hfi : f i = k := PNat.eq (by have := k.pos; change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
        exact ⟨i, hfi.symm ▸ hk, hfi⟩
      obtain ⟨k₀, hk₀⟩ := hK; obtain ⟨i₀, hi₀, _⟩ := Finset.mem_map.mp (hKeq.symm ▸ hk₀)
      refine ⟨N, K', ⟨i₀, hi₀⟩, f, hKeq, fun i _ ↦ ?_⟩
      have hfi_sub : ((f i : ℕ+) : ℕ) - 1 = i.1 := by change (i.1 + 1) - 1 = i.1; omega
      have hc := (hcoh_k (m := N) (f i) (by rw [hfi_sub]; exact Nat.le_of_lt_succ i.2)).1
      rwa [show (⟨((f i : ℕ+) : ℕ) - 1, Nat.lt_succ_of_le
        (by rw [hfi_sub]; exact Nat.le_of_lt_succ i.2)⟩ : Fin (N + 1)) =
        i from Fin.ext hfi_sub] at hc
    rintro s (hs | hs)
    · obtain ⟨K, hK, rfl⟩ := mem_finiteSums_iff.mp hs
      obtain ⟨N, K', hK', f, hKeq, hyeq⟩ := lift_finset K hK
      have hsum : K.nonemptyAddSum hK y = K'.nonemptyAddSum hK' (tower N).y := by
        rw [Finset.nonemptyAddSum_congr (hH₁ := hK) (hH₂ := hK'.map) hKeq.symm fun _ _ ↦ rfl,
          Finset.nonemptyAddSum_map K' hK' f hK'.map y]
        exact Finset.nonemptyAddSum_congr rfl fun i hi ↦ (hyeq i hi).symm
      rw [hsum]; exact Ultrafilter.betaAddStar_subset p A ((tower N).hFS K' hK')
    · obtain ⟨K, hK, rfl⟩ := mem_finiteProducts_iff.mp hs
      obtain ⟨N, K', hK', f, hKeq, hyeq⟩ := lift_finset K hK
      have hprod : ∏ k ∈ K, y k = ∏ i ∈ K', (tower N).y i := by
        rw [← hKeq, Finset.prod_map]; exact Finset.prod_congr rfl fun i hi ↦ (hyeq i hi).symm
      rw [hprod]; exact (tower N).hFP K' hK'

/-- **Theorem 2.2** (`[BH, Theorem 2.6]`): every `IP*` subset `A` of `(ℕ+, +)` contains
`FS(y) ∪ FP(y)` for some sum subsystem `y` of any sequence `x : ℕ+ → ℕ+`. -/
theorem ipStar_sum_subsystem_fs_fp {A : Set ℕ+} (hA : A.IsIPStar) (x : ℕ+ → ℕ+) :
    ∃ y : ℕ+ → ℕ+, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  obtain ⟨p, hp_tail, hpp⟩ := Ultrafilter.exists_idempotent_mem_tailFinsetSumsClosure x
  have hA_left : ∀ s : ℕ+, (Set.leftPreimageSet s A).IsIPStar := fun s B ⟨a, ha⟩ ↦ by
    let mulHom : ℕ+ →ₙ+ ℕ+ := ⟨fun n ↦ s * n, fun u v ↦ mul_add s u v⟩
    have hC : ((s * ·) '' B).IsIPSet := by
      refine ⟨a.map mulHom, fun m hm ↦ ?_⟩
      obtain ⟨H, hH, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hm
      have ⟨t₀, ht₀⟩ := hH
      have hb_pos : 0 < ∑ t ∈ H, (a.get t : ℕ) := lt_of_lt_of_le (a.get t₀).pos
        (Finset.single_le_sum (fun t _ ↦ Nat.zero_le (a.get t : ℕ)) ht₀)
      let b : ℕ+ := ⟨∑ t ∈ H, (a.get t : ℕ), hb_pos⟩
      have hm_eq : m = s * b := PNat.eq <| by
        rw [PNat.mul_coe, ← hsum]
        change _ = (s : ℕ) * ∑ t ∈ H, (a.get t : ℕ)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [mulHom]
      exact ⟨b, ha b (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH, rfl⟩), hm_eq.symm⟩
    obtain ⟨k, hkA, b, hbB, rfl⟩ := hA hC
    exact ⟨b, Set.mem_leftPreimageSet_iff.mpr hkA, hbB⟩
  exact exists_sumSubsystem_fs_fp_of_idempotent hp_tail hpp (hA.mem_of_add_self hpp)
    fun s _ ↦ (hA_left s).mem_of_add_self hpp

/-- **Theorem 2.4** (`[D]`): every `central*` subset `A` of `(ℕ+, +)` contains `FS(y) ∪ FP(y)` for
some sum subsystem `y` of any minimal sequence `x : ℕ+ → ℕ+`. -/
theorem centralStar_minimalSeq_sum_subsystem_fs_fp {A : Set ℕ+}
    (hA : Set.IsAddCentralStarSet A) {x : ℕ+ → ℕ+} (hx : IsMinimalSeq x) :
    ∃ y : ℕ+ → ℕ+, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  obtain ⟨p, hp_tail, hp_min⟩ := isMinimalSeq_iff_exists_minimalIdempotent.mp hx
  have hA_left : ∀ s : ℕ+, Set.IsAddCentralStarSet (Set.leftPreimageSet s A) := fun s ↦
    Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty.mpr fun C hC ↦ by
      let φ : ℕ+ →ₙ+ ℕ+ := ⟨fun n ↦ s * n, fun a b ↦ mul_add s a b⟩
      let F : Finset ℕ+ := (Finset.Icc 1 (s : ℕ)).image fun k ↦ if hk : 0 < k then ⟨k, hk⟩ else 1
      have hsyn : Set.IsAddSyndeticSet (Set.range φ) := by
        refine Set.isAddSyndeticSet_iff.mpr ⟨F, fun n ↦ ?_⟩
        let r := (n : ℕ) % (s : ℕ); have hr_lt : r < (s : ℕ) := Nat.mod_lt _ s.pos
        let t : ℕ+ := ⟨(s : ℕ) - r, by omega⟩
        have htF : t ∈ F := Finset.mem_image.mpr
          ⟨(t : ℕ), Finset.mem_Icc.mpr ⟨t.pos, by dsimp [t]; omega⟩, PNat.eq (by simp [t.pos])⟩
        refine ⟨t, htF, ⟨(n : ℕ) / (s : ℕ) + 1, Nat.succ_pos _⟩, PNat.eq ?_⟩
        have hdiv := Nat.div_add_mod (n : ℕ) (s : ℕ)
        change (s : ℕ) * ((n : ℕ) / (s : ℕ) + 1) = (s : ℕ) - r + (n : ℕ)
        rw [mul_add, mul_one]; dsimp [r] at *; omega
      obtain ⟨m, hmA, c, hcC, rfl⟩ :=
        (Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty.mp hA)
          (φ '' C) (hC.image_of_isAddPiecewiseSyndeticSet φ hsyn.isAddPiecewiseSyndeticSet)
      exact ⟨c, Set.mem_leftPreimageSet_iff.mpr hmA, hcC⟩
  exact exists_sumSubsystem_fs_fp_of_idempotent hp_tail hp_min.add_self (hA p hp_min)
    fun s _ ↦ hA_left s p hp_min

/-- **Theorem 2.5 (Central Sets Theorem for commutative semigroups)**: every additively central
subset `C` of an `AddCommSemigroup` is an additive $C$-set. -/
theorem central_sets_theorem {S : Type*} [AddCommSemigroup S] {C : Set S}
    (hC : Set.IsAddCentralSet C) : Set.IsAddCSet C :=
  hC.isAddCSet

/-- **Theorem 2.8(i)**: in a nonempty commutative additive semigroup `S`, `A` is an additive $J$-set
if and only if `Ultrafilter.addJUltrafilters S ∩ {p : Ultrafilter S | A ∈ p}` is nonempty. -/
theorem jSet_iff_inter_addJUltrafilters_nonempty {S : Type*} [AddCommSemigroup S] [Nonempty S]
    {A : Set S} :
    Set.IsAddJSet A ↔
      (Ultrafilter.addJUltrafilters S ∩ {p : Ultrafilter S | A ∈ p}).Nonempty := by
  rw [Set.isAddJSet_iff_inter_addJUltrafilters_nonempty, Set.inter_comm]

/-- **Theorem 2.8(ii)**: in a commutative additive semigroup `S`, `A` is an additive $C$-set if and
only if there exists an additive idempotent `p ∈ {q | A ∈ q} ∩ Ultrafilter.addJUltrafilters S`. -/
theorem cSet_iff_exists_idempotent_addJUltrafilters {S : Type*} [AddCommSemigroup S]
    {A : Set S} :
    Set.IsAddCSet A ↔
      ∃ p : Ultrafilter S, p ∈ {q | A ∈ q} ∩ Ultrafilter.addJUltrafilters S ∧ p + p = p := by
  rw [Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters]
  exact ⟨fun ⟨p, hp, hpp, hAp⟩ ↦ ⟨p, ⟨hAp, hp⟩, hpp⟩,
    fun ⟨p, ⟨hAp, hp⟩, hpp⟩ ↦ ⟨p, hp, hpp, hAp⟩⟩

/-- **Implication chain** (`IP* → C* → central*`) for subsets of a commutative additive semigroup.
-/
theorem ipStar_imp_cStar_and_centralStar {S : Type*} [AddCommSemigroup S] {A : Set S} :
    (A.IsIPStar → Set.IsAddCStarSet A) ∧ (Set.IsAddCStarSet A → Set.IsAddCentralStarSet A) :=
  ⟨Set.IsIPStar.isAddCStarSet, Set.IsAddCStarSet.isAddCentralStarSet⟩

private lemma exists_block_all_dvd_pnat (s : ℕ+) (F : Finset (ℕ+ → ℕ+)) (M : ℕ+) :
    ∃ (K : Finset ℕ+) (_ : K.Nonempty),
      (∀ u ∈ K, M ≤ u) ∧ ∀ f ∈ F, (s : ℕ) ∣ ∑ u ∈ K, (f u : ℕ) := by
  classical
  let N : ℕ := (s : ℕ) ^ F.card
  let uAt : ℕ → ℕ+ := fun i ↦ ⟨(M : ℕ) + i, by have := M.pos; omega⟩
  let pref : Fin (N + 1) → ↥F → ℕ := fun j f ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1), (f.1 (uAt i.1) : ℕ)
  let res : Fin (N + 1) → (↥F → Fin (s : ℕ)) := fun j f ↦ ⟨pref j f % (s : ℕ), Nat.mod_lt _ s.pos⟩
  obtain ⟨j₁, j₂, hne, hres⟩ := Fintype.exists_ne_map_eq_of_card_lt res (by simp [N])
  wlog hj : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hres.symm (lt_of_le_of_ne (le_of_not_gt hj) hne.symm)
  let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1
  have hI : I.Nonempty := ⟨⟨j₁.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj⟩⟩
  let emb : Fin N ↪ ℕ+ := ⟨fun i ↦ uAt i.1, fun a b h ↦ by
    have := congrArg PNat.val h; exact Fin.ext (by dsimp [uAt] at this; omega)⟩
  let K : Finset ℕ+ := I.map emb
  refine ⟨K, hI.map, fun u hu ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu; change (M : ℕ) ≤ (M : ℕ) + i.1; omega
  · let f' : ↥F := ⟨f, hf⟩
    let S₁ := Finset.univ.filter (fun i : Fin N ↦ i.1 < j₁.1)
    let S₂ := Finset.univ.filter (fun i : Fin N ↦ i.1 < j₂.1)
    have hdisj : Disjoint S₁ I := Finset.disjoint_left.mpr fun i hi₁ hiI ↦ by
      simp only [S₁, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiI; omega
    have hunion : S₁ ∪ I = S₂ := by
      ext i; simp only [S₁, I, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : j₁.1 < j₂.1 := hj; omega
    have hsumK : ∑ u ∈ K, (f u : ℕ) = ∑ i ∈ I, (f'.1 (uAt i.1) : ℕ) := by
      dsimp only [K, emb]; rw [Finset.sum_map]; rfl
    have hsplit : pref j₁ f' + ∑ u ∈ K, (f u : ℕ) = pref j₂ f' := by
      rw [hsumK]; dsimp only [pref]; rw [← Finset.sum_union hdisj, hunion]
    have hmod : pref j₁ f' % (s : ℕ) = pref j₂ f' % (s : ℕ) :=
      congrArg (fun φ : ↥F → Fin (s : ℕ) ↦ (φ f').1) hres
    refine ⟨pref j₂ f' / (s : ℕ) - pref j₁ f' / (s : ℕ), ?_⟩
    have h1 := Nat.div_add_mod (pref j₁ f') (s : ℕ)
    have h2 := Nat.div_add_mod (pref j₂ f') (s : ℕ)
    have := Nat.mul_le_mul_left (s : ℕ)
      (Nat.div_le_div_right (c := (s : ℕ)) (show pref j₁ f' ≤ pref j₂ f' by omega))
    rw [Nat.mul_sub]; omega

private lemma isAddCSet_mul_pnat_image {s : ℕ+} {C : Set ℕ+} (hC : Set.IsAddCSet C) :
    Set.IsAddCSet ((s * ·) '' C) := by
  classical
  obtain ⟨q, hqJ, hqq, hCq⟩ := Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mp hC
  let mulHom : ℕ+ →ₙ+ ℕ+ := ⟨fun n ↦ s * n, fun a b ↦ mul_add s a b⟩
  let q' : Ultrafilter ℕ+ := q.map mulHom
  have hq'J : q' ∈ Ultrafilter.addJUltrafilters ℕ+ := by
    rw [Ultrafilter.mem_addJUltrafilters_iff]; intro B hB F hF
    have hpreJ : Set.IsAddJSet (Set.leftPreimageSet s B) := hqJ _ (Ultrafilter.mem_map.mp hB)
    let Block := {K : Finset ℕ+ // K.Nonempty ∧ ∀ f ∈ F, (s : ℕ) ∣ ∑ u ∈ K, (f u : ℕ)}
    have hex : ∀ M : ℕ+, ∃ b : Block, ∀ u ∈ b.1, M ≤ u := fun M ↦ by
      obtain ⟨K, hK, hM, hdvd⟩ := exists_block_all_dvd_pnat s F M; exact ⟨⟨K, hK, hdvd⟩, hM⟩
    let recB : ℕ → Block := Nat.rec (hex 1).choose fun _ p ↦ (hex (p.1.max' p.2.1 + 1)).choose
    let K : ℕ+ → Finset ℕ+ := fun t ↦ (recB ((t : ℕ) - 1)).1
    have hK : ∀ t, (K t).Nonempty := fun t ↦ (recB ((t : ℕ) - 1)).2.1
    have hK_lt : ∀ t, (K t).max' (hK t) < (K (t + 1)).min' (hK (t + 1)) := fun t ↦ by
      have hk : ((t + 1 : ℕ+) : ℕ) - 1 = ((t : ℕ) - 1) + 1 := by
        rw [PNat.add_coe, PNat.one_coe]; have := t.pos; omega
      let minVal := (K (t + 1)).min' (hK (t + 1))
      have hm : minVal ∈ (recB (((t : ℕ) - 1) + 1)).1 := by
        have hm0 : minVal ∈ (recB (((t + 1 : ℕ+) : ℕ) - 1)).1 :=
          Finset.min'_mem (K (t + 1)) (hK (t + 1))
        rwa [hk] at hm0
      have hge := (hex ((recB ((t : ℕ) - 1)).1.max' (recB ((t : ℕ) - 1)).2.1 + 1)).choose_spec
        minVal hm
      change ((recB ((t : ℕ) - 1)).1.max' _ : ℕ) < (minVal : ℕ)
      have : ((recB ((t : ℕ) - 1)).1.max' _ : ℕ) + 1 ≤ (minVal : ℕ) := hge
      omega
    let g : ↥F → (ℕ+ → ℕ+) := fun f t ↦
      ⟨(∑ u ∈ K t, (f.1 u : ℕ)) / (s : ℕ), Nat.div_pos
        (Nat.le_of_dvd (Finset.sum_pos (fun u _ ↦ (f.1 u).pos) (hK t))
          ((recB ((t : ℕ) - 1)).2.2 f.1 f.2)) s.pos⟩
    obtain ⟨a₀, H₀, hH₀, hmem⟩ := hpreJ (F.attach.image g) (Finset.Nonempty.image hF.attach g)
    have hdisj : Set.PairwiseDisjoint (H₀ : Set ℕ+) K := fun i _ j _ hij ↦
      pairwise_disjoint_of_strictlyOrdered_blocks hK hK_lt hij
    have hH : (H₀.biUnion K).Nonempty :=
      let ⟨t, ht⟩ := hH₀; (hK t).mono (Finset.subset_biUnion_of_mem K ht)
    refine ⟨s * a₀, H₀.biUnion K, hH, fun f hf ↦ ?_⟩
    have hsum_eq : s * a₀ + (H₀.biUnion K).nonemptyAddSum hH f =
        s * (a₀ + H₀.nonemptyAddSum hH₀ (g ⟨f, hf⟩)) := PNat.eq <| by
      have h1 : ((s * a₀ + (H₀.biUnion K).nonemptyAddSum hH f : ℕ+) : ℕ) =
          (s : ℕ) * (a₀ : ℕ) + ∑ u ∈ H₀.biUnion K, (f u : ℕ) := by
        rw [PNat.add_coe, PNat.mul_coe]
        change (s : ℕ) * (a₀ : ℕ) + PNat.coeAddHom ((H₀.biUnion K).nonemptyAddSum hH f) = _
        rw [Finset.map_nonemptyAddSum PNat.coeAddHom _ hH f, Finset.nonemptyAddSum_eq_sum]; rfl
      have h2 : ((s * (a₀ + H₀.nonemptyAddSum hH₀ (g ⟨f, hf⟩)) : ℕ+) : ℕ) =
          (s : ℕ) * (a₀ : ℕ) + (s : ℕ) * ∑ t ∈ H₀, (g ⟨f, hf⟩ t : ℕ) := by
        rw [PNat.mul_coe, PNat.add_coe]
        change (s : ℕ) * ((a₀ : ℕ) + PNat.coeAddHom (H₀.nonemptyAddSum hH₀ (g ⟨f, hf⟩))) = _
        rw [Finset.map_nonemptyAddSum PNat.coeAddHom _ hH₀ _,
          Finset.nonemptyAddSum_eq_sum, mul_add]; rfl
      rw [h1, h2, Finset.sum_biUnion hdisj, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦
        (Nat.mul_div_cancel' ((recB ((t : ℕ) - 1)).2.2 f hf)).symm
    rw [hsum_eq]; exact Set.mem_leftPreimageSet_iff.mp
      (hmem (g ⟨f, hf⟩) (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨f, hf⟩)))
  exact Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mpr
    ⟨q', hq'J, by rw [← Ultrafilter.map_add_hom mulHom q q, hqq],
      Ultrafilter.mem_map.mpr (Filter.mem_of_superset hCq (Set.subset_preimage_image (s * ·) C))⟩

/-- **Theorem 2.11** (`[D1]`): every `C*` subset `A` of `(ℕ+, +)` contains `FS(y) ∪ FP(y)` for
some sum subsystem `y` of any almost minimal sequence `x : ℕ+ → ℕ+`. -/
theorem cStar_almostMinimalSeq_sum_subsystem_fs_fp {A : Set ℕ+} (hA : Set.IsAddCStarSet A)
    {x : ℕ+ → ℕ+} (hx : IsAlmostMinimalSeq x) :
    ∃ y : ℕ+ → ℕ+, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  let U : Set (Ultrafilter ℕ+) :=
    Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters ℕ+
  obtain ⟨p, hpU, hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left U (isAlmostMinimalSeq_def x ▸ hx)
    ((Ultrafilter.isClosed_tailFinsetSumsClosure x).inter
      (Ultrafilter.isClosed_addJUltrafilters ℕ+)).isCompact
    fun p hp q hq ↦ ⟨Ultrafilter.tailFinsetSumsClosure_add_mem x hp.1 hq.1,
      (Ultrafilter.isAddTwoSidedIdeal_addJUltrafilters ℕ+).add_left p hq.2⟩
  have hA_left : ∀ s : ℕ+, Set.IsAddCStarSet (Set.leftPreimageSet s A) := fun s ↦
    Set.isAddCStarSet_iff_forall_inter_isAddCSet_nonempty.mpr fun C hC ↦ by
      obtain ⟨m, hmA, c, hcC, rfl⟩ :=
        (Set.isAddCStarSet_iff_forall_inter_isAddCSet_nonempty.mp hA) ((s * ·) '' C)
          (isAddCSet_mul_pnat_image hC)
      exact ⟨c, Set.mem_leftPreimageSet_iff.mpr hmA, hcC⟩
  exact exists_sumSubsystem_fs_fp_of_idempotent hpU.1 hpp (hA p hpU.2 hpp)
    fun s _ ↦ hA_left s p hpU.2 hpp

end Papers.arxiv_2010_10306
