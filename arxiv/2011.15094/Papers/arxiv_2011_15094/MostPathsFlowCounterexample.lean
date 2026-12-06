module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.MostPaths
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Theorem 3.1 Flow Congestion After Fixing the Mass Typo

In `main.tex:243-249`, Theorem 3.1 (citing Crosson–Harrow 2016) claims that whenever
`3 a² ρ̃ π̃(Ω_θ) < 1`, there is a good subset `Ω_G` with a multi-commodity canonical flow inside
`Ω_G` achieving length-weighted congestion `ρ ≤ 16 R a² ρ̃ θ⁻¹`.

`most_paths_corrected_flow_counterexample` constructs a 2004-state lazy reversible Markov chain
pair `(P, π)` and `(P̃, π̃)` sharing the exact same adjacency graph, with `θ = 1/2`, `Ω_θ = {2003}`,
exact maximum density ratio `a = max_x π(x)/π̃(x) < 101/100`, exact transition ratio
`R = a` on `Ω₀ = Ω \ Ω_θ`, canonical paths `Γ̃` with congestion `ρ̃ = 3 · 10¹¹`, and
`3 a² ρ̃ π̃(Ω_θ) < 1/30 < 1`, such that EVERY pair of subsets `G, H ⊆ Ω₀` satisfying the
corrected Crosson–Harrow mass lower bound `π(G) ≥ 1 - π(Ω_θ) - 3 a² ρ̃ π̃(Ω_θ)` and EVERY
multi-commodity canonical flow `F : CanonicalFlowOn P G H` has length-weighted congestion
strictly exceeding `16 R a² ρ̃ θ⁻¹`.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Cslib.Probability.PMF

private def fcMid : Finset (Fin 2004) :=
  Finset.univ.filter fun x ↦ 2 ≤ x.val ∧ x.val ≤ 2001

private theorem fcMid_card : fcMid.card = 2000 := by
  have h : fcMid.card = (Finset.range 2000).card := by
    refine Finset.card_bij (fun x _ ↦ x.val - 2) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, h2, h2001⟩
      rw [Finset.mem_range]; omega
    · intro x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨_, hx1, hx2⟩
      rcases Finset.mem_filter.mp hy with ⟨_, hy1, hy2⟩
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
      simp
  simpa using h

private theorem fc_sum_univ_eq (f : Fin 2004 → ℝ) (c : ℝ) (hc : ∀ x ∈ fcMid, f x = c) :
    ∑ x : Fin 2004, f x = f 0 + f 1 + f 2002 + f 2003 + 2000 * c := by
  let S4 : Finset (Fin 2004) := {0, 1, 2002, 2003}
  have h2002 : (2002 : Fin 2004).val = 2002 := rfl
  have h2003 : (2003 : Fin 2004).val = 2003 := rfl
  have huniv : (Finset.univ : Finset (Fin 2004)) = S4 ∪ fcMid := by
    ext x
    rcases x with ⟨xv, hxlt⟩
    simp only [Finset.mem_univ, Finset.mem_union, S4, Finset.mem_insert, Finset.mem_singleton,
      fcMid, Finset.mem_filter, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_one, h2002, h2003,
      true_iff]
    omega
  have hdisj : Disjoint S4 fcMid := by
    rw [Finset.disjoint_left]
    intro x hx hmid
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, h2002, h2003] at hx
    rcases Finset.mem_filter.mp hmid with ⟨_, h2, h2001⟩
    omega
  rw [huniv, Finset.sum_union hdisj]
  have hS4 : ∑ x ∈ S4, f x = f 0 + f 1 + f 2002 + f 2003 := by
    simp only [S4, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have hmid : ∑ x ∈ fcMid, f x = 2000 * c := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, fcMid_card, nsmul_eq_mul]; norm_num
  rw [hS4, hmid]

private noncomputable def fcWBase (w1 w2003 : ℝ) (x : Fin 2004) : ℝ :=
  if x.val = 0 then 1 / 30
  else if x.val = 1 then w1
  else if x.val = 2002 then 1 / 30
  else if x.val = 2003 then w2003
  else 1 / 10 ^ 9

private noncomputable def fcWtilde : Fin 2004 → ℝ :=
  fcWBase (1 - 1 / 30 - 1 / 30 - 2000 * (1 / 10 ^ 9) - 32 / 10 ^ 15) (32 / 10 ^ 15)

private noncomputable def fcW : Fin 2004 → ℝ :=
  fcWBase (1 - 1 / 30 - 1 / 30 - 2000 * (1 / 10 ^ 9) - 1 / 10 ^ 20) (1 / 10 ^ 20)

private theorem fcWtilde_pos (x : Fin 2004) : 0 < fcWtilde x := by
  dsimp only [fcWtilde, fcWBase]; split_ifs <;> norm_num

private theorem fcW_pos (x : Fin 2004) : 0 < fcW x := by
  dsimp only [fcW, fcWBase]; split_ifs <;> norm_num

private theorem fcWtilde_mid {x : Fin 2004} (hx : x ∈ fcMid) : fcWtilde x = 1 / 10 ^ 9 := by
  rcases Finset.mem_filter.mp hx with ⟨_, h2, h2001⟩
  dsimp only [fcWtilde, fcWBase]; split_ifs <;> first | rfl | omega

private theorem fcW_mid {x : Fin 2004} (hx : x ∈ fcMid) : fcW x = 1 / 10 ^ 9 := by
  rcases Finset.mem_filter.mp hx with ⟨_, h2, h2001⟩
  dsimp only [fcW, fcWBase]; split_ifs <;> first | rfl | omega

private theorem fcWtilde_sum : ∑ x : Fin 2004, fcWtilde x = 1 := by
  rw [fc_sum_univ_eq fcWtilde (1 / 10 ^ 9) fun _ hx ↦ fcWtilde_mid hx]
  norm_num [fcWtilde, fcWBase]

private theorem fcW_sum : ∑ x : Fin 2004, fcW x = 1 := by
  rw [fc_sum_univ_eq fcW (1 / 10 ^ 9) fun _ hx ↦ fcW_mid hx]
  norm_num [fcW, fcWBase]

private noncomputable def fcFlux (cap : ℝ) (u v : Fin 2004) : ℝ :=
  if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) then 1 / (7 * 10 ^ 12)
  else if (1 ≤ u.val ∧ u.val ≤ 2001 ∧ v.val = u.val + 1) ∨
          (1 ≤ v.val ∧ v.val ≤ 2001 ∧ u.val = v.val + 1) then 1 / (4 * 10 ^ 9)
  else if (u.val = 0 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 0) ∨
          (u.val = 2002 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 2002) then cap
  else 0

private theorem fcFlux_nonneg {cap : ℝ} (hcap : 0 ≤ cap) (u v : Fin 2004) :
    0 ≤ fcFlux cap u v := by
  dsimp only [fcFlux]; split_ifs <;> positivity

private theorem fcFlux_symm (cap : ℝ) (u v : Fin 2004) : fcFlux cap u v = fcFlux cap v u := by
  dsimp only [fcFlux]
  have h1 : ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) ↔
      ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 0)) := by
    constructor
    all_goals
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> [exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩]
  have h2 : ((1 ≤ u.val ∧ u.val ≤ 2001 ∧ v.val = u.val + 1) ∨
        (1 ≤ v.val ∧ v.val ≤ 2001 ∧ u.val = v.val + 1)) ↔
      ((1 ≤ v.val ∧ v.val ≤ 2001 ∧ u.val = v.val + 1) ∨
        (1 ≤ u.val ∧ u.val ≤ 2001 ∧ v.val = u.val + 1)) := or_comm
  have h3 : ((u.val = 0 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 0) ∨
        (u.val = 2002 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 2002)) ↔
      ((v.val = 0 ∧ u.val = 2003) ∨ (v.val = 2003 ∧ u.val = 0) ∨
        (v.val = 2002 ∧ u.val = 2003) ∨ (v.val = 2003 ∧ u.val = 2002)) := by
    constructor
    all_goals
      rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
        [exact Or.inr (Or.inl ⟨b, a⟩); exact Or.inl ⟨b, a⟩;
         exact Or.inr (Or.inr (Or.inr ⟨b, a⟩)); exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))]
  simp only [h1, h2, h3]

private theorem fcFlux_ne_zero_side {cap : ℝ} {u v : Fin 2004} (h : fcFlux cap u v ≠ 0) :
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (1 ≤ u.val ∧ u.val ≤ 2001 ∧ v.val = u.val + 1) ∨
    (1 ≤ v.val ∧ v.val ≤ 2001 ∧ u.val = v.val + 1) ∨
    (u.val = 0 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 0) ∨
    (u.val = 2002 ∧ v.val = 2003) ∨ (u.val = 2003 ∧ v.val = 2002) := by
  dsimp only [fcFlux] at h
  split_ifs at h with h1 h2 h3
  · rcases h1 with ha | hb <;> [exact Or.inl ha; exact Or.inr (Or.inl hb)]
  · rcases h2 with ha | hb <;>
      [exact Or.inr (Or.inr (Or.inl ha)); exact Or.inr (Or.inr (Or.inr (Or.inl hb)))]
  · rcases h3 with ha | hb | hc | hd <;>
      [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hd))))))]
  · exact absurd rfl h

private def fcNbrs (x : Fin 2004) : Finset (Fin 2004) :=
  if x.val = 0 then {1, 2003}
  else if x.val = 2002 then {2001, 2003}
  else if _h2003 : x.val = 2003 then {0, 2002}
  else {⟨x.val - 1, by have := x.isLt; omega⟩, ⟨x.val + 1, by have := x.isLt; omega⟩}

private theorem fcFlux_mem_nbrs {cap : ℝ} {x y : Fin 2004} (h : fcFlux cap x y ≠ 0) :
    y ∈ fcNbrs x := by
  have hxlt := x.isLt; have hylt := y.isLt
  have h2001 : (2001 : Fin 2004).val = 2001 := rfl
  have h2002 : (2002 : Fin 2004).val = 2002 := rfl
  have h2003 : (2003 : Fin 2004).val = 2003 := rfl
  rcases fcFlux_ne_zero_side h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · dsimp only [fcNbrs]
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, h2001, h2002, h2003] <;> omega

private theorem fcFlux_sum_le_half {w : Fin 2004 → ℝ} {cap : ℝ}
    (hcap_pos : 0 < cap) (hcap_le : cap ≤ 8 / 10 ^ 15)
    (hw0 : w 0 = 1 / 30) (hw1 : 1 / 2 ≤ w 1) (hw2002 : w 2002 = 1 / 30)
    (hw2003 : 4 * cap ≤ w 2003) (hwmid : ∀ x ∈ fcMid, w x = 1 / 10 ^ 9)
    (x : Fin 2004) :
    ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2 := by
  have hw_pos : ∀ z : Fin 2004, 0 < w z := by
    intro z
    by_cases h0 : z = 0; · subst h0; linarith
    by_cases h1 : z = 1; · subst h1; linarith
    by_cases h2 : z = 2002; · subst h2; linarith
    by_cases h3 : z = 2003; · subst h3; linarith
    have hz : z ∈ fcMid := by
      have hzlt := z.isLt
      have h2002' : (2002 : Fin 2004).val = 2002 := rfl
      have h2003' : (2003 : Fin 2004).val = 2003 := rfl
      rw [Fin.ext_iff, Fin.val_zero] at h0; rw [Fin.ext_iff, Fin.val_one] at h1
      rw [Fin.ext_iff, h2002'] at h2; rw [Fin.ext_iff, h2003'] at h3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hwmid z hz]; norm_num
  have hle_nbr : ∑ y ∈ Finset.univ.erase x, fcFlux cap x y ≤ ∑ y ∈ fcNbrs x, fcFlux cap x y := by
    rw [← Finset.sum_filter_ne_zero (s := Finset.univ.erase x)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ fcFlux_nonneg hcap_pos.le _ _
    intro y hy; exact fcFlux_mem_nbrs (Finset.mem_filter.mp hy).2
  have hflux_le : ∑ y ∈ fcNbrs x, fcFlux cap x y ≤ w x / 2 := by
    dsimp only [fcNbrs]
    split_ifs with h0 h2002 h2003
    · have hx0 : x = 0 := Fin.ext h0
      subst hx0; rw [Finset.sum_pair (by decide), hw0]; norm_num [fcFlux]; linarith
    · have hx2 : x = 2002 := Fin.ext h2002
      subst hx2; rw [Finset.sum_pair (by decide), hw2002]; norm_num [fcFlux]; linarith
    · have hx3 : x = 2003 := Fin.ext h2003
      subst hx3; rw [Finset.sum_pair (by decide)]; norm_num [fcFlux]; linarith
    · by_cases h1 : x = 1
      · subst h1
        have hne1 :
            (⟨(1 : Fin 2004).val - 1, by omega⟩ : Fin 2004) ≠
              ⟨(1 : Fin 2004).val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_pair hne1]; norm_num [fcFlux]; linarith
      · have hxlt := x.isLt
        have hxmid : x ∈ fcMid := by
          have h1' : x.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hwmid x hxmid]
        have hxge2 : 2 ≤ x.val := (Finset.mem_filter.mp hxmid).2.1
        have hxle2001 : x.val ≤ 2001 := (Finset.mem_filter.mp hxmid).2.2
        have hne : (⟨x.val - 1, by omega⟩ : Fin 2004) ≠ ⟨x.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_pair hne]
        have hlt : fcFlux cap x ⟨x.val - 1, by omega⟩ = 1 / (4 * 10 ^ 9) := by
          dsimp only [fcFlux]
          rw [ite_eq_right (by omega), ite_eq_left (by right; exact ⟨by omega, by omega, by omega⟩)]
        have hrt : fcFlux cap x ⟨x.val + 1, by omega⟩ = 1 / (4 * 10 ^ 9) := by
          dsimp only [fcFlux]
          rw [ite_eq_right (by omega), ite_eq_left (by left; exact ⟨by omega, by omega, rfl⟩)]
        rw [hlt, hrt]; norm_num
  rw [← Finset.sum_div, div_le_iff₀ (hw_pos x)]; linarith

private theorem fc_off_sum_le_half (x : Fin 2004) :
    ∑ y ∈ Finset.univ.erase x, fcFlux (1 / (4 * 10 ^ 20)) x y / fcW x ≤ 1 / 2 :=
  fcFlux_sum_le_half (by norm_num) (by norm_num) (by norm_num [fcW, fcWBase])
    (by norm_num [fcW, fcWBase]) (by norm_num [fcW, fcWBase]) (by norm_num [fcW, fcWBase])
    (fun _ hx ↦ fcW_mid hx) x

private theorem fct_off_sum_le_half (x : Fin 2004) :
    ∑ y ∈ Finset.univ.erase x, fcFlux (8 / 10 ^ 15) x y / fcWtilde x ≤ 1 / 2 :=
  fcFlux_sum_le_half (by norm_num) (by norm_num) (by norm_num [fcWtilde, fcWBase])
    (by norm_num [fcWtilde, fcWBase]) (by norm_num [fcWtilde, fcWBase])
    (by norm_num [fcWtilde, fcWBase]) (fun _ hx ↦ fcWtilde_mid hx) x

private theorem fcChain_sum_one {w : Fin 2004 → ℝ} {cap : ℝ}
    (hcap_nn : 0 ≤ cap) (hw_pos : ∀ x, 0 < w x)
    (hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2)
    (x : Fin 2004) :
    ∑ y : Fin 2004, ENNReal.ofReal (if y = x then
      1 - ∑ z ∈ Finset.univ.erase x, fcFlux cap x z / w x
    else fcFlux cap x y / w x) = 1 := by
  have hdiag_nn : 0 ≤ 1 - ∑ z ∈ Finset.univ.erase x, fcFlux cap x z / w x := by
    linarith [hoff x]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
    split_ifs
    · exact hdiag_nn
    · exact div_nonneg (fcFlux_nonneg hcap_nn x y) (hw_pos x).le)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl]
  have hrest :
      ∑ y ∈ Finset.univ.erase x,
        (if y = x then 1 - ∑ z ∈ Finset.univ.erase x, fcFlux cap x z / w x
        else fcFlux cap x y / w x) =
      ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x :=
    Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy)
  rw [hrest, sub_add_cancel, ENNReal.ofReal_one]

private noncomputable def fcPMF (w : Fin 2004 → ℝ) (hw_pos : ∀ x, 0 < w x)
    (hw_sum : ∑ x : Fin 2004, w x = 1) : PMF (Fin 2004) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hw_pos x).le), hw_sum, ENNReal.ofReal_one]

private theorem fcPMF_apply {w : Fin 2004 → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_sum : ∑ x : Fin 2004, w x = 1) (x : Fin 2004) :
    (fcPMF w hw_pos hw_sum x).toReal = w x := by
  change (PMF.ofFintype _ _ x).toReal = w x
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_pos x).le]

private noncomputable def fcChain (w : Fin 2004 → ℝ) (cap : ℝ) (hcap_nn : 0 ≤ cap)
    (hw_pos : ∀ x, 0 < w x)
    (hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2) :
    Cslib.Probability.MarkovChain (Fin 2004) where
  step x :=
    PMF.ofFintype
      (fun y ↦ ENNReal.ofReal (if y = x then
        1 - ∑ z ∈ Finset.univ.erase x, fcFlux cap x z / w x
      else fcFlux cap x y / w x))
      (fcChain_sum_one hcap_nn hw_pos hoff x)

private theorem fcChain_apply_ne {w : Fin 2004 → ℝ} {cap : ℝ} {hcap_nn : 0 ≤ cap}
    {hw_pos : ∀ x, 0 < w x}
    {hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2}
    {x y : Fin 2004} (hxy : x ≠ y) :
    (fcChain w cap hcap_nn hw_pos hoff x y).toReal = fcFlux cap x y / w x := by
  change (PMF.ofFintype _ (fcChain_sum_one hcap_nn hw_pos hoff x) y).toReal = _
  rw [PMF.ofFintype_apply, ite_eq_right hxy.symm,
    ENNReal.toReal_ofReal (div_nonneg (fcFlux_nonneg hcap_nn x y) (hw_pos x).le)]

private theorem fcChain_apply_self {w : Fin 2004 → ℝ} {cap : ℝ} {hcap_nn : 0 ≤ cap}
    {hw_pos : ∀ x, 0 < w x}
    {hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2}
    (x : Fin 2004) :
    (fcChain w cap hcap_nn hw_pos hoff x x).toReal =
      1 - ∑ z ∈ Finset.univ.erase x, fcFlux cap x z / w x := by
  change (PMF.ofFintype _ (fcChain_sum_one hcap_nn hw_pos hoff x) x).toReal = _
  rw [PMF.ofFintype_apply, ite_eq_left rfl, ENNReal.toReal_ofReal (by linarith [hoff x])]

private theorem fcChain_isReversible {w : Fin 2004 → ℝ} {cap : ℝ} (hcap_nn : 0 ≤ cap)
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x : Fin 2004, w x = 1)
    (hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2) :
    (fcChain w cap hcap_nn hw_pos hoff).IsReversible (fcPMF w hw_pos hw_sum) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  have hne1 : fcPMF w hw_pos hw_sum x * fcChain w cap hcap_nn hw_pos hoff x y ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hne2 : fcPMF w hw_pos hw_sum y * fcChain w cap hcap_nn hw_pos hoff y x ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, fcPMF_apply, fcPMF_apply,
    fcChain_apply_ne hxy, fcChain_apply_ne hxy.symm,
    mul_div_cancel₀ _ (hw_pos x).ne', mul_div_cancel₀ _ (hw_pos y).ne', fcFlux_symm]

private theorem fcChain_ne_zero_iff {w : Fin 2004 → ℝ} {cap : ℝ} {hcap_nn : 0 ≤ cap}
    {hw_pos : ∀ x, 0 < w x}
    {hoff : ∀ x : Fin 2004, ∑ y ∈ Finset.univ.erase x, fcFlux cap x y / w x ≤ 1 / 2}
    {x y : Fin 2004} (hxy : x ≠ y) :
    fcChain w cap hcap_nn hw_pos hoff x y ≠ 0 ↔ fcFlux cap x y ≠ 0 := by
  have hiff : fcChain w cap hcap_nn hw_pos hoff x y ≠ 0 ↔
      0 < (fcChain w cap hcap_nn hw_pos hoff x y).toReal :=
    ⟨fun h ↦ ENNReal.toReal_pos h (PMF.apply_ne_top _ _),
     fun h h0 ↦ by rw [h0, ENNReal.toReal_zero] at h; exact lt_irrefl 0 h⟩
  rw [hiff, fcChain_apply_ne hxy]
  constructor
  · intro h0 hc; rw [hc, zero_div] at h0; exact lt_irrefl 0 h0
  · intro hne
    exact div_pos (lt_of_le_of_ne (fcFlux_nonneg hcap_nn x y) (Ne.symm hne)) (hw_pos x)

private def fin2004Asc (a : ℕ) : (k : ℕ) → a + k < 2004 → List (Fin 2004)
  | 0, h => [⟨a, by omega⟩]
  | k + 1, h => ⟨a, by omega⟩ :: fin2004Asc (a + 1) k (by omega)

private def fin2004Desc (a : ℕ) : (k : ℕ) → a < 2004 → List (Fin 2004)
  | 0, h => [⟨a, h⟩]
  | k + 1, h => ⟨a, h⟩ :: fin2004Desc (a - 1) k (by omega)

private def fcDesc2003 : (k : ℕ) → k ≤ 2001 → List (Fin 2004)
  | 0, _ => [0, 2003]
  | k + 1, hk => ⟨k + 1, by omega⟩ :: fcDesc2003 k (by omega)

private theorem fin2004Asc_head (a k : ℕ) (h : a + k < 2004) :
    (fin2004Asc a k h).head? = some ⟨a, by omega⟩ := by cases k <;> rfl

private theorem fin2004Desc_head (a k : ℕ) (h : a < 2004) :
    (fin2004Desc a k h).head? = some ⟨a, h⟩ := by cases k <;> rfl

private theorem fcDesc2003_head (k : ℕ) (hk : k ≤ 2001) :
    (fcDesc2003 k hk).head? = some ⟨k, by omega⟩ := by cases k <;> rfl

private theorem fin2004Asc_last (a k : ℕ) (h : a + k < 2004) :
    (fin2004Asc a k h).getLast? = some ⟨a + k, h⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (⟨a, by omega⟩ :: fin2004Asc (a + 1) k (by omega)).getLast? = _
    rw [List.getLast?_cons, ih (a + 1) (by omega), Option.getD_some]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem fin2004Desc_last (a k : ℕ) (h : a < 2004) (hka : k ≤ a) :
    (fin2004Desc a k h).getLast? = some ⟨a - k, by omega⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (⟨a, h⟩ :: fin2004Desc (a - 1) k (by omega)).getLast? = _
    rw [List.getLast?_cons, ih (a - 1) (by omega) (by omega), Option.getD_some]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem fcDesc2003_last (k : ℕ) (hk : k ≤ 2001) :
    (fcDesc2003 k hk).getLast? = some 2003 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (⟨k + 1, by omega⟩ :: fcDesc2003 k (by omega)).getLast? = _
    rw [List.getLast?_cons, ih (by omega), Option.getD_some]

private theorem fin2004Asc_mem_bounds {a k : ℕ} {h : a + k < 2004} {v : Fin 2004}
    (hv : v ∈ fin2004Asc a k h) : a ≤ v.val ∧ v.val ≤ a + k := by
  induction k generalizing a with
  | zero =>
    simp only [fin2004Asc, List.mem_singleton] at hv
    rw [hv]; exact ⟨le_rfl, by dsimp; omega⟩
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact ⟨le_rfl, by dsimp; omega⟩
    · obtain ⟨h1, h2⟩ := ih htail; exact ⟨by omega, by omega⟩

private theorem fin2004Desc_mem_le {a k : ℕ} {h : a < 2004} {v : Fin 2004} (hka : k ≤ a)
    (hv : v ∈ fin2004Desc a k h) : v.val ≤ a := by
  induction k generalizing a with
  | zero =>
    simp only [fin2004Desc, List.mem_singleton] at hv; rw [hv]
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact le_rfl
    · have := ih (by omega) htail; omega

private theorem fcDesc2003_mem_le {k : ℕ} {hk : k ≤ 2001} {v : Fin 2004}
    (hv : v ∈ fcDesc2003 k hk) : v = 2003 ∨ v.val ≤ k := by
  induction k with
  | zero =>
    simp only [fcDesc2003, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (by norm_num)
    · exact Or.inl rfl
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact Or.inr le_rfl
    · rcases ih htail with h3 | hle
      · exact Or.inl h3
      · exact Or.inr (by omega)

private theorem fin2004Asc_nodup (a k : ℕ) (h : a + k < 2004) : (fin2004Asc a k h).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    exact List.nodup_cons.mpr
      ⟨fun hm ↦ by have hge := (fin2004Asc_mem_bounds hm).1; dsimp at hge; omega,
       ih (a + 1) (by omega)⟩

private theorem fin2004Desc_nodup (a k : ℕ) (h : a < 2004) (hka : k ≤ a) :
    (fin2004Desc a k h).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    exact List.nodup_cons.mpr
      ⟨fun hm ↦ by have hle := fin2004Desc_mem_le (by omega) hm; dsimp at hle; omega,
       ih (a - 1) (by omega) (by omega)⟩

private theorem fcDesc2003_nodup (k : ℕ) (hk : k ≤ 2001) : (fcDesc2003 k hk).Nodup := by
  induction k with
  | zero => simp [fcDesc2003]
  | succ k ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih (by omega)⟩
    rcases fcDesc2003_mem_le hm with h3 | hle
    · rw [Fin.ext_iff] at h3; change k + 1 = 2003 at h3; omega
    · dsimp at hle; omega

private theorem fin2004Asc_edges {a k : ℕ} {h : a + k < 2004} {e : Fin 2004 × Fin 2004}
    (he : e ∈ pathEdges (fin2004Asc a k h)) :
    e.1.val + 1 = e.2.val ∧ a ≤ e.1.val ∧ e.2.val ≤ a + k := by
  induction k generalizing a with
  | zero =>
    change e ∈ pathEdges [⟨a, h⟩] at he; rw [pathEdges_singleton] at he; simp at he
  | succ k ih =>
    cases k with
    | zero =>
      change e ∈ pathEdges [⟨a, by omega⟩, ⟨a + 1, by omega⟩] at he
      rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp; omega
    | succ k' =>
      change e ∈ pathEdges (⟨a, by omega⟩ :: ⟨a + 1, by omega⟩ ::
        fin2004Asc (a + 2) k' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · dsimp; omega
      · obtain ⟨h1, h2, h3⟩ := ih (a := a + 1) (h := by omega) htail
        exact ⟨h1, by omega, by omega⟩

private theorem fin2004Desc_edges {a k : ℕ} {h : a < 2004} {e : Fin 2004 × Fin 2004}
    (hka : k ≤ a) (he : e ∈ pathEdges (fin2004Desc a k h)) :
    e.2.val + 1 = e.1.val ∧ a - k ≤ e.2.val ∧ e.1.val ≤ a := by
  induction k generalizing a with
  | zero =>
    change e ∈ pathEdges [⟨a, h⟩] at he; rw [pathEdges_singleton] at he; simp at he
  | succ k ih =>
    cases k with
    | zero =>
      change e ∈ pathEdges [⟨a, h⟩, ⟨a - 1, by omega⟩] at he
      rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
      subst he; dsimp; omega
    | succ k' =>
      change e ∈ pathEdges (⟨a, h⟩ :: ⟨a - 1, by omega⟩ ::
        fin2004Desc (a - 2) k' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · dsimp; omega
      · obtain ⟨h1, h2, h3⟩ := ih (a := a - 1) (h := by omega) (by omega) htail
        exact ⟨h1, by omega, by omega⟩

private theorem fcDesc2003_edges (k : ℕ) (hk : k ≤ 2001) {e : Fin 2004 × Fin 2004}
    (he : e ∈ pathEdges (fcDesc2003 k hk)) :
    e = (0, 2003) ∨ (e.2.val + 1 = e.1.val ∧ e.1.val ≤ k) := by
  induction k with
  | zero =>
    change e ∈ pathEdges [0, 2003] at he
    rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he; exact Or.inl he
  | succ k ih =>
    cases k with
    | zero =>
      change e ∈ pathEdges [⟨1, by omega⟩, 0, 2003] at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · exact Or.inr ⟨rfl, le_rfl⟩
      · rcases ih (by omega) htail with h0 | ⟨h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h1, by omega⟩
    | succ k' =>
      change e ∈ pathEdges (⟨k' + 2, by omega⟩ :: ⟨k' + 1, by omega⟩ ::
        fcDesc2003 k' (by omega)) at he
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · exact Or.inr ⟨rfl, le_rfl⟩
      · rcases ih (by omega) htail with h0 | ⟨h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h1, by omega⟩

private theorem fin2004Asc_len (a k : ℕ) (h : a + k < 2004) :
    pathLen (fin2004Asc a k h) = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : pathLen (fin2004Asc a (k' + 2) h) =
          pathLen (fin2004Asc (a + 1) (k' + 1) (by omega)) + 1 := rfl
      rw [hstep, ih (a + 1) (by omega)]

private theorem fin2004Desc_len (a k : ℕ) (h : a < 2004) :
    pathLen (fin2004Desc a k h) = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : pathLen (fin2004Desc a (k' + 2) h) =
          pathLen (fin2004Desc (a - 1) (k' + 1) (by omega)) + 1 := rfl
      rw [hstep, ih (a - 1) (by omega)]

private theorem fcDesc2003_len (k : ℕ) (hk : k ≤ 2001) : pathLen (fcDesc2003 k hk) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hstep : pathLen (fcDesc2003 (k' + 2) hk) =
          pathLen (fcDesc2003 (k' + 1) (by omega)) + 1 := rfl
      rw [hstep, ih (by omega)]

private theorem pathEdges_cons_fin2004Asc (a b : ℕ) (ha : a < 2004) (hb : 0 < b)
    (h : 0 + b < 2004) :
    pathEdges (⟨a, ha⟩ :: fin2004Asc 0 b h) = (⟨a, ha⟩, 0) :: pathEdges (fin2004Asc 0 b h) := by
  cases b with
  | zero => omega
  | succ k => rfl

private theorem pathLen_cons_fin2004Asc (a b : ℕ) (ha : a < 2004) (hb : 0 < b)
    (h : 0 + b < 2004) :
    pathLen (⟨a, ha⟩ :: fin2004Asc 0 b h) = pathLen (fin2004Asc 0 b h) + 1 := by
  cases b with
  | zero => omega
  | succ k => rfl

private def fcPath (x y : Fin 2004) : List (Fin 2004) :=
  if x = y then [x]
  else if x.val = 0 ∧ y.val = 2002 then [0, 2003, 2002]
  else if x.val = 2002 ∧ y.val = 0 then [2002, 2003, 0]
  else if hx : x.val = 2003 then
    if hy0 : y.val = 0 then [2003, 0]
    else if hy2 : y.val = 2002 then [2003, 2002]
    else 2003 :: fin2004Asc 0 y.val (by omega)
  else if hy : y.val = 2003 then
    if hx0 : x.val = 0 then [0, 2003]
    else if hx2 : x.val = 2002 then [2002, 2003]
    else fcDesc2003 x.val (by omega)
  else if x.val ≤ y.val then
    fin2004Asc x.val (y.val - x.val) (by omega)
  else
    fin2004Desc x.val (x.val - y.val) x.isLt

private theorem fcPath_head (x y : Fin 2004) : (fcPath x y).head? = some x := by
  dsimp only [fcPath]
  split_ifs with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · subst hxy; rfl
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext h02.1.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext h20.1.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext hx.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext hx.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext hx.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext hx0.symm
  · simp only [List.head?_cons, Option.some.injEq]; exact Fin.ext hx2.symm
  · rw [fcDesc2003_head]
  · rw [fin2004Asc_head]
  · rw [fin2004Desc_head]

private theorem fcPath_last (x y : Fin 2004) : (fcPath x y).getLast? = some y := by
  dsimp only [fcPath]
  split_ifs with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · subst hxy; rfl
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext h02.2.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext h20.2.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext hy0.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext hy2.symm
  · change (2003 :: fin2004Asc 0 y.val (by omega)).getLast? = some y
    rw [List.getLast?_cons, fin2004Asc_last, Option.getD_some]
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext hy.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    exact Fin.ext hy.symm
  · rw [fcDesc2003_last]; congr 1; exact Fin.ext (by dsimp; omega)
  · rw [fin2004Asc_last]; congr 1; exact Fin.ext (by dsimp; omega)
  · rw [fin2004Desc_last _ _ _ (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem fcPath_nodup (x y : Fin 2004) : (fcPath x y).Nodup := by
  dsimp only [fcPath]
  split_ifs with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · exact List.nodup_singleton _
  · simp
  · simp
  · simp
  · simp
  · refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, fin2004Asc_nodup _ _ _⟩
    have hle := (fin2004Asc_mem_bounds hm).2
    have hylt := y.isLt; dsimp at hle; omega
  · simp
  · simp
  · exact fcDesc2003_nodup _ _
  · exact fin2004Asc_nodup _ _ _
  · exact fin2004Desc_nodup _ _ _ (by omega)

private theorem fcPath_len_le (x y : Fin 2004) : pathLen (fcPath x y) ≤ 2002 := by
  dsimp only [fcPath]
  split_ifs with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · exact Nat.zero_le _
  · decide
  · decide
  · decide
  · decide
  · have hylt := y.isLt
    rw [show (2003 : Fin 2004) = ⟨2003, by omega⟩ from rfl,
      pathLen_cons_fin2004Asc _ _ _ (by omega) (by omega), fin2004Asc_len]
    omega
  · decide
  · decide
  · rw [fcDesc2003_len]; omega
  · rw [fin2004Asc_len]; omega
  · rw [fin2004Desc_len]; omega

private theorem fcFlux_ne_zero_of_adj {e : Fin 2004 × Fin 2004}
    (h : (e.1.val + 1 = e.2.val ∧ e.2.val ≤ 2002) ∨
         (e.2.val + 1 = e.1.val ∧ e.1.val ≤ 2002)) :
    fcFlux (8 / 10 ^ 15) e.1 e.2 ≠ 0 := by
  dsimp only [fcFlux]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h0 : e.1.val = 0
    · rw [ite_eq_left (by left; exact ⟨h0, by omega⟩)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_left (by left; exact ⟨by omega, by omega, h1.symm⟩)]
      norm_num
  · by_cases h0 : e.2.val = 0
    · rw [ite_eq_left (by right; exact ⟨by omega, h0⟩)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_left (by right; exact ⟨by omega, by omega, h1.symm⟩)]
      norm_num

private theorem fcPath_edges_adj {x y : Fin 2004} {e : Fin 2004 × Fin 2004}
    (he : e ∈ pathEdges (fcPath x y)) : fcFlux (8 / 10 ^ 15) e.1 e.2 ≠ 0 := by
  have hxlt := x.isLt; have hylt := y.isLt
  dsimp only [fcPath] at he
  split_ifs at he with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · rw [pathEdges_singleton] at he; simp at he
  · rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton] at he
    rcases List.mem_cons.mp he with rfl | he1'
    · norm_num [fcFlux]
    · rw [List.mem_singleton] at he1'; subst he1'; norm_num [fcFlux]
  · rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton] at he
    rcases List.mem_cons.mp he with rfl | he1'
    · norm_num [fcFlux]
    · rw [List.mem_singleton] at he1'; subst he1'; norm_num [fcFlux]
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
    subst he; norm_num [fcFlux]
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
    subst he; norm_num [fcFlux]
  · rw [show (2003 : Fin 2004) = ⟨2003, by omega⟩ from rfl,
      pathEdges_cons_fin2004Asc _ _ _ (by omega) (by omega), List.mem_cons] at he
    rcases he with he0 | htail
    · rw [he0]; norm_num [fcFlux]
    · obtain ⟨h1, _, h3⟩ := fin2004Asc_edges htail
      have hy_ne : y.val ≠ 2003 := fun h ↦ hxy (Fin.ext (by omega))
      exact fcFlux_ne_zero_of_adj (Or.inl ⟨h1, by omega⟩)
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
    subst he; norm_num [fcFlux]
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
    subst he; norm_num [fcFlux]
  · rcases fcDesc2003_edges _ _ he with rfl | ⟨h1, h2⟩
    · norm_num [fcFlux]
    · exact fcFlux_ne_zero_of_adj (Or.inr ⟨h1, by omega⟩)
  · obtain ⟨h1, _, h3⟩ := fin2004Asc_edges he
    exact fcFlux_ne_zero_of_adj (Or.inl ⟨h1, by omega⟩)
  · obtain ⟨h1, _, h3⟩ := fin2004Desc_edges (by omega) he
    exact fcFlux_ne_zero_of_adj (Or.inr ⟨h1, by omega⟩)

private theorem fcPath_edge_cases {u v x y : Fin 2004} (hm : (u, v) ∈ pathEdges (fcPath x y)) :
    (x = 0 ∧ y = 2002 ∧ ((u = 0 ∧ v = 2003) ∨ (u = 2003 ∧ v = 2002))) ∨
    (x = 2002 ∧ y = 0 ∧ ((u = 2002 ∧ v = 2003) ∨ (u = 2003 ∧ v = 0))) ∨
    (x = 2003 ∧ ((u = 2003 ∧ v = 0) ∨ (u = 2003 ∧ v = 2002) ∨
      (u.val + 1 = v.val ∧ v.val ≤ y.val ∧ y.val ≤ 2001))) ∨
    (y = 2003 ∧ ((u = 0 ∧ v = 2003) ∨ (u = 2002 ∧ v = 2003) ∨
      (v.val + 1 = u.val ∧ u.val ≤ x.val ∧ x.val ≤ 2001))) ∨
    (u.val + 1 = v.val ∧ x.val ≤ u.val ∧ v.val ≤ y.val ∧ y.val ≤ 2002 ∧
      ¬(x.val = 0 ∧ y.val = 2002)) ∨
    (v.val + 1 = u.val ∧ y.val ≤ v.val ∧ u.val ≤ x.val ∧ x.val ≤ 2002 ∧
      ¬(x.val = 2002 ∧ y.val = 0)) := by
  have hxlt := x.isLt; have hylt := y.isLt
  dsimp only [fcPath] at hm
  split_ifs at hm with hxy h02 h20 hx hy0 hy2 hy hx0 hx2 hle
  · rw [pathEdges_singleton] at hm; simp at hm
  · rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton] at hm
    rcases List.mem_cons.mp hm with h1 | h2
    · rw [Prod.ext_iff] at h1; exact Or.inl ⟨Fin.ext h02.1, Fin.ext h02.2, Or.inl h1⟩
    · rw [List.mem_singleton, Prod.ext_iff] at h2
      exact Or.inl ⟨Fin.ext h02.1, Fin.ext h02.2, Or.inr h2⟩
  · rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton] at hm
    rcases List.mem_cons.mp hm with h1 | h2
    · rw [Prod.ext_iff] at h1
      exact Or.inr (Or.inl ⟨Fin.ext h20.1, Fin.ext h20.2, Or.inl h1⟩)
    · rw [List.mem_singleton, Prod.ext_iff] at h2
      exact Or.inr (Or.inl ⟨Fin.ext h20.1, Fin.ext h20.2, Or.inr h2⟩)
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.ext_iff] at hm
    exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hx, Or.inl hm⟩))
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.ext_iff] at hm
    exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hx, Or.inr (Or.inl hm)⟩))
  · rw [show (2003 : Fin 2004) = ⟨2003, by omega⟩ from rfl,
      pathEdges_cons_fin2004Asc _ _ _ (by omega) (by omega), List.mem_cons] at hm
    rcases hm with h1 | htail
    · rw [Prod.ext_iff] at h1
      exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hx,
        Or.inl ⟨Fin.ext (by dsimp at h1; simp [h1.1]), h1.2⟩⟩))
    · obtain ⟨h1, _, h3⟩ := fin2004Asc_edges htail
      dsimp at h1 h3
      exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hx, Or.inr (Or.inr ⟨h1, by omega, by omega⟩)⟩))
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.ext_iff] at hm
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hy, Or.inl hm⟩)))
  · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.ext_iff] at hm
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hy, Or.inr (Or.inl hm)⟩)))
  · rcases fcDesc2003_edges _ _ hm with h1 | ⟨h1, h2⟩
    · rw [Prod.ext_iff] at h1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hy, Or.inl h1⟩)))
    · dsimp at h1 h2
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext hy, Or.inr (Or.inr ⟨h1, h2, by omega⟩)⟩)))
  · obtain ⟨h1, h2, h3⟩ := fin2004Asc_edges hm
    dsimp at h1 h2 h3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega, by omega, h02⟩))))
  · obtain ⟨h1, h2, h3⟩ := fin2004Desc_edges (by omega) hm
    dsimp at h1 h2 h3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by omega, h3, by omega, h20⟩))))

private noncomputable def fcGammaTilde :
    CanonicalPathsOn (fcChain fcWtilde (8 / 10 ^ 15) (by norm_num) fcWtilde_pos fct_off_sum_le_half)
      Finset.univ where
  path := fcPath
  head_eq := fun x _ y _ ↦ fcPath_head x y
  last_eq := fun x _ y _ ↦ fcPath_last x y
  mem_sub := fun _ _ _ _ v _ ↦ Finset.mem_univ v
  adj := fun _ _ _ _ e he ↦ by
    have hf := fcPath_edges_adj he
    have hne : e.1 ≠ e.2 := by
      intro heq
      have hv : e.1.val = e.2.val := congrArg Fin.val heq
      rcases fcFlux_ne_zero_side hf with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact (fcChain_ne_zero_iff hne).mpr hf
  nodup := fun x _ y _ ↦ fcPath_nodup x y

private theorem fc_edge_sum_le_three {f g1 g2 g3 : Fin 2004 → Fin 2004 → ℝ}
    {P : Fin 2004 → Fin 2004 → Prop} [∀ x y, Decidable (P x y)]
    (hnn1 : ∀ x y, 0 ≤ g1 x y) (hnn2 : ∀ x y, 0 ≤ g2 x y) (hnn3 : ∀ x y, 0 ≤ g3 x y)
    (hcov : ∀ x y, P x y → f x y ≤ g1 x y ∨ f x y ≤ g2 x y ∨ f x y ≤ g3 x y) :
    ∑ x : Fin 2004, ∑ y : Fin 2004, (if P x y then f x y else 0) ≤
      (∑ x : Fin 2004, ∑ y : Fin 2004, g1 x y) +
      (∑ x : Fin 2004, ∑ y : Fin 2004, g2 x y) +
      (∑ x : Fin 2004, ∑ y : Fin 2004, g3 x y) := by
  calc ∑ x : Fin 2004, ∑ y : Fin 2004, (if P x y then f x y else 0)
      ≤ ∑ x : Fin 2004, ∑ y : Fin 2004, (g1 x y + g2 x y + g3 x y) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs with hp
        · rcases hcov x y hp with h | h | h <;> linarith [hnn1 x y, hnn2 x y, hnn3 x y]
        · linarith [hnn1 x y, hnn2 x y, hnn3 x y]
    _ = (∑ x : Fin 2004, ∑ y : Fin 2004, g1 x y) +
        (∑ x : Fin 2004, ∑ y : Fin 2004, g2 x y) +
        (∑ x : Fin 2004, ∑ y : Fin 2004, g3 x y) := by
        simp_rw [Finset.sum_add_distrib]

private theorem fc_congestion :
    HasPathCongestionOn
      (fcChain fcWtilde (8 / 10 ^ 15) (by norm_num) fcWtilde_pos fct_off_sum_le_half)
      (fcPMF fcWtilde fcWtilde_pos fcWtilde_sum) Finset.univ fcGammaTilde (3 * 10 ^ 11) := by
  let πt := fcPMF fcWtilde fcWtilde_pos fcWtilde_sum
  have hπt : ∀ x : Fin 2004, (πt x).toReal = fcWtilde x := fun x ↦ fcPMF_apply _ _ x
  have hsum_univ : ∑ x : Fin 2004, (πt x).toReal = 1 := Cslib.Probability.PMF.sum_toReal πt
  have hsum_mid : ∑ x ∈ fcMid, (πt x).toReal = 2 / 10 ^ 6 := by
    have hcongr : ∑ x ∈ fcMid, (πt x).toReal = ∑ x ∈ fcMid, (1 / 10 ^ 9 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hπt x, fcWtilde_mid hx]
    rw [hcongr, Finset.sum_const, fcMid_card, nsmul_eq_mul]; norm_num
  have hpt0 : (πt 0).toReal = 1 / 30 := by rw [hπt]; norm_num [fcWtilde, fcWBase]
  have hpt2002 : (πt 2002).toReal = 1 / 30 := by rw [hπt]; norm_num [fcWtilde, fcWBase]
  have hpt2003 : (πt 2003).toReal = 32 / 10 ^ 15 := by rw [hπt]; norm_num [fcWtilde, fcWBase]
  have hpt1_le1 : (πt 1).toReal ≤ 1 := by
    rw [← hsum_univ]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ 1)
  have hnn : ∀ x : Fin 2004, 0 ≤ (πt x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hsum_row_set : ∀ (A : Finset (Fin 2004)) (c : ℝ),
      ∑ x : Fin 2004, ∑ y : Fin 2004,
        (if x ∈ A then (πt x).toReal * (πt y).toReal * c else 0) =
      (∑ x ∈ A, (πt x).toReal) * c := by
    intro A c
    have h1 : ∀ x : Fin 2004,
        (∑ y : Fin 2004, if x ∈ A then (πt x).toReal * (πt y).toReal * c else 0) =
        if x ∈ A then (πt x).toReal * c else 0 := fun x ↦ by
      by_cases hx : x ∈ A
      · simp only [hx, ite_true]
        rw [show (∑ y : Fin 2004, (πt x).toReal * (πt y).toReal * c) =
          ((πt x).toReal * c) * ∑ y : Fin 2004, (πt y).toReal from by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
          hsum_univ, mul_one]
      · simp [hx]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_mul]
  have hsum_col_set : ∀ (B : Finset (Fin 2004)) (c : ℝ),
      ∑ x : Fin 2004, ∑ y : Fin 2004,
        (if y ∈ B then (πt x).toReal * (πt y).toReal * c else 0) =
      (∑ y ∈ B, (πt y).toReal) * c := by
    intro B c; rw [Finset.sum_comm]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_row_set B c
  have hsum_row (a : Fin 2004) (c : ℝ) :
      ∑ x : Fin 2004, ∑ y : Fin 2004,
        (if x = a then (πt x).toReal * (πt y).toReal * c else 0) = (πt a).toReal * c := by
    simpa only [Finset.mem_singleton, Finset.sum_singleton] using hsum_row_set {a} c
  have hsum_col (b : Fin 2004) (c : ℝ) :
      ∑ x : Fin 2004, ∑ y : Fin 2004,
        (if y = b then (πt x).toReal * (πt y).toReal * c else 0) = (πt b).toReal * c := by
    simpa only [Finset.mem_singleton, Finset.sum_singleton] using hsum_col_set {b} c
  have hsum_pt (a b : Fin 2004) (w : ℝ) :
      ∑ x : Fin 2004, ∑ y : Fin 2004, (if x = a ∧ y = b then w else 0) = w := by
    have h1 : ∀ x : Fin 2004,
        (∑ y : Fin 2004, if x = a ∧ y = b then w else 0) = if x = a then w else 0 := fun x ↦ by
      by_cases hx : x = a <;> simp [hx]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  intro u _ v _ huv hPne
  have hf_ne : fcFlux (8 / 10 ^ 15) u v ≠ 0 := (fcChain_ne_zero_iff huv).mp hPne
  have hcap : (πt u).toReal *
      (fcChain fcWtilde (8 / 10 ^ 15) (by norm_num) fcWtilde_pos fct_off_sum_le_half u v).toReal =
      fcFlux (8 / 10 ^ 15) u v := by
    rw [hπt u, fcChain_apply_ne huv, mul_div_cancel₀ _ (fcWtilde_pos u).ne']
  rw [mul_assoc, hcap]
  have hterm_le : ∀ x y : Fin 2004,
      (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ) ≤
        (πt x).toReal * (πt y).toReal * 2002 := fun x y ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast fcPath_len_le x y)
      (mul_nonneg (hnn x) (hnn y))
  rcases fcFlux_ne_zero_side hf_ne with
    ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩ | ⟨hu1, hu2, huv1⟩ | ⟨hv1, hv2, hvu1⟩ |
    ⟨hu0, hv3⟩ | ⟨hu3, hv0⟩ | ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
  · have hu' : u = 0 := Fin.ext hu0; have hv' : v = 1 := Fin.ext hv1; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 0 1 = 1 / (7 * 10 ^ 12) by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 0 ∧ y = 1 then (πt 0).toReal * (πt 1).toReal * 1 else 0)
      (g2 := fun x y ↦ if x = 0 ∧ y ∈ fcMid then (πt 0).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun x y ↦ if x = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ by split_ifs <;> positivity) fun x y hm ↦ by
        have hxlt := x.isLt; have hylt := y.isLt
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨rfl, _⟩ |
          ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩⟩ | ⟨h1, h2, h3, h4, h02⟩ | ⟨h1, _, _, _, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inr (Or.inr (by simp [hterm_le]))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · dsimp at h2 h3 h4
          have hx0 : x = 0 := Fin.ext (by omega)
          by_cases hy1 : y = 1
          · exact Or.inl (by
              have hlen1 : pathLen (fcGammaTilde.path 0 1) = 1 := by decide
              simp [hx0, hy1, hlen1])
          · have hym : y ∈ fcMid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hy1' : y.val ≠ 1 := fun hv ↦ hy1 (Fin.ext hv)
              have hy2' : y.val ≠ 2002 := fun hv ↦ h02 ⟨by omega, hv⟩
              omega⟩
            exact Or.inr (Or.inl (by simp [hx0, hym, hterm_le]))
        · omega
    have h2 : (∑ x : Fin 2004, ∑ y : Fin 2004,
        if x = 0 ∧ y ∈ fcMid then (πt 0).toReal * (πt y).toReal * 2002 else 0) =
        (πt 0).toReal * (∑ y ∈ fcMid, (πt y).toReal) * 2002 := by
      have hx0 : ∀ x : Fin 2004,
          (∑ y : Fin 2004,
            if x = 0 ∧ y ∈ fcMid then (πt 0).toReal * (πt y).toReal * 2002 else 0) =
          if x = 0 then (πt 0).toReal * (∑ y ∈ fcMid, (πt y).toReal) * 2002 else 0 := by
        intro x; by_cases hx : x = 0
        · subst hx; simp only [true_and, ite_true, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [Finset.mul_sum, Finset.sum_mul]
        · simp [hx]
      simp_rw [hx0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum_pt, h2, hsum_row, hpt0, hsum_mid, hpt2003] at hbox
    have h1 : (1 / 30 : ℝ) * (πt 1).toReal * 1 ≤ (1 / 30 : ℝ) * 1 * 1 := by linarith
    linarith
  · have hu' : u = 1 := Fin.ext hu1; have hv' : v = 0 := Fin.ext hv0; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 1 0 = 1 / (7 * 10 ^ 12) by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((1 : Fin 2004), (0 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 1 ∧ y = 0 then (πt 1).toReal * (πt 0).toReal * 1 else 0)
      (g2 := fun x y ↦ if x ∈ fcMid ∧ y = 0 then (πt x).toReal * (πt 0).toReal * 2002 else 0)
      (g3 := fun x y ↦ if y = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ by split_ifs <;> positivity) fun x y hm ↦ by
        have hxlt := x.isLt; have hylt := y.isLt
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ |
          ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩⟩ | ⟨rfl, _⟩ |
          ⟨h1, _, _, _, _⟩ | ⟨h1, h2, h3, h4, h20⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · exact Or.inr (Or.inr (by simp [hterm_le]))
        · omega
        · dsimp at h2 h3 h4
          have hy0 : y = 0 := Fin.ext (by omega)
          by_cases hx1 : x = 1
          · exact Or.inl (by
              have hlen1 : pathLen (fcGammaTilde.path 1 0) = 1 := by decide
              simp [hx1, hy0, hlen1])
          · have hxm : x ∈ fcMid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hx1' : x.val ≠ 1 := fun hv ↦ hx1 (Fin.ext hv)
              have hx2' : x.val ≠ 2002 := fun hv ↦ h20 ⟨hv, by omega⟩
              omega⟩
            exact Or.inr (Or.inl (by simp [hxm, hy0, hterm_le]))
    have h2 : (∑ x : Fin 2004, ∑ y : Fin 2004,
        if x ∈ fcMid ∧ y = 0 then (πt x).toReal * (πt 0).toReal * 2002 else 0) =
        (∑ x ∈ fcMid, (πt x).toReal) * (πt 0).toReal * 2002 := by
      have hx : ∀ x : Fin 2004,
          (∑ y : Fin 2004,
            if x ∈ fcMid ∧ y = 0 then (πt x).toReal * (πt 0).toReal * 2002 else 0) =
          if x ∈ fcMid then (πt x).toReal * (πt 0).toReal * 2002 else 0 := by
        intro x; by_cases hxm : x ∈ fcMid <;> simp [hxm]
      simp_rw [hx, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_mul]
    rw [hsum_pt, h2, hsum_col, hpt0, hsum_mid, hpt2003] at hbox
    have h1 : (πt 1).toReal * (1 / 30 : ℝ) * 1 ≤ 1 * (1 / 30 : ℝ) * 1 := by linarith
    linarith
  · have hfval : fcFlux (8 / 10 ^ 15) u v = 1 / (4 * 10 ^ 9) := by
      dsimp only [fcFlux]; split_ifs <;> first | omega | rfl
    rw [hfval]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ (u, v) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 1 ∧ y = 2002 then (πt 1).toReal * (πt 2002).toReal * 2002 else 0)
      (g2 := fun x y ↦ if x ∈ fcMid then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun x y ↦ if y ∈ fcMid then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ by split_ifs <;> positivity) fun x y hm ↦ by
        have hxlt := x.isLt; have hylt := y.isLt
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ |
          ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, hy⟩⟩ | ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩⟩ |
          ⟨_, h2, h3, h4, h02⟩ | ⟨h1, _, _, _, _⟩
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · have hym : y ∈ fcMid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact Or.inr (Or.inr (by simp [hym, hterm_le]))
        · subst h; omega
        · subst h; omega
        · omega
        · by_cases hxm : x ∈ fcMid
          · exact Or.inr (Or.inl (by simp [hxm, hterm_le]))
          · by_cases hym : y ∈ fcMid
            · exact Or.inr (Or.inr (by simp [hym, hterm_le]))
            · rw [fcMid, Finset.mem_filter] at hxm hym
              simp only [Finset.mem_univ, true_and, not_and, not_le] at hxm hym
              exact Or.inl (by
                have hx1 : x = 1 := Fin.ext (by omega)
                have hy2 : y = 2002 := Fin.ext (by omega)
                simp [hx1, hy2, hterm_le])
        · omega
    rw [hsum_pt, hsum_row_set, hsum_col_set, hpt2002, hsum_mid] at hbox
    have h1 : (πt 1).toReal * (1 / 30 : ℝ) * 2002 ≤ 1 * (1 / 30 : ℝ) * 2002 := by linarith
    linarith
  · have hfval : fcFlux (8 / 10 ^ 15) u v = 1 / (4 * 10 ^ 9) := by
      dsimp only [fcFlux]; split_ifs <;> first | omega | rfl
    rw [hfval]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ (u, v) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 2002 ∧ y = 1 then (πt 2002).toReal * (πt 1).toReal * 2002 else 0)
      (g2 := fun x y ↦ if x ∈ fcMid then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun x y ↦ if y ∈ fcMid then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ by split_ifs <;> positivity) fun x y hm ↦ by
        have hxlt := x.isLt; have hylt := y.isLt
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨_, h⟩ | ⟨_, h⟩⟩ |
          ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩⟩ | ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, hx⟩⟩ |
          ⟨h1, _, _, _, _⟩ | ⟨_, h2, h3, h4, h20⟩
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · subst h; omega
        · omega
        · subst h; omega
        · subst h; omega
        · have hxm : x ∈ fcMid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact Or.inr (Or.inl (by simp [hxm, hterm_le]))
        · omega
        · by_cases hxm : x ∈ fcMid
          · exact Or.inr (Or.inl (by simp [hxm, hterm_le]))
          · by_cases hym : y ∈ fcMid
            · exact Or.inr (Or.inr (by simp [hym, hterm_le]))
            · rw [fcMid, Finset.mem_filter] at hxm hym
              simp only [Finset.mem_univ, true_and, not_and, not_le] at hxm hym
              exact Or.inl (by
                have hx2 : x = 2002 := Fin.ext (by omega)
                have hy1 : y = 1 := Fin.ext (by omega)
                simp [hx2, hy1, hterm_le])
    rw [hsum_pt, hsum_row_set, hsum_col_set, hpt2002, hsum_mid] at hbox
    have h1 : (1 / 30 : ℝ) * (πt 1).toReal * 2002 ≤ (1 / 30 : ℝ) * 1 * 2002 := by linarith
    linarith
  · have hu' : u = 0 := Fin.ext hu0; have hv' : v = 2003 := Fin.ext hv3; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 0 2003 = 8 / 10 ^ 15 by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((0 : Fin 2004), (2003 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 0 ∧ y = 2002 then (πt 0).toReal * (πt 2002).toReal * 2 else 0)
      (g2 := fun x y ↦ if y = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun _ _ ↦ 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ le_rfl) fun x y hm ↦ by
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨_, _⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ |
          ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩⟩ | ⟨rfl, _⟩ |
          ⟨_, _, h1, h2, _⟩ | ⟨h, _, _, _, _⟩
        · exact Or.inl (by
            have h2 : pathLen (fcGammaTilde.path 0 2002) = 2 := by decide
            rw [h2]; simp)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · exact Or.inr (Or.inl (by simp [hterm_le]))
        · omega
        · omega
    rw [hsum_pt, hsum_col, Finset.sum_const_zero, Finset.sum_const_zero, add_zero] at hbox
    rw [hpt0, hpt2002, hpt2003] at hbox; linarith
  · have hu' : u = 2003 := Fin.ext hu3; have hv' : v = 0 := Fin.ext hv0; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 2003 0 = 8 / 10 ^ 15 by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((2003 : Fin 2004), (0 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 2002 ∧ y = 0 then (πt 2002).toReal * (πt 0).toReal * 2 else 0)
      (g2 := fun x y ↦ if x = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun _ _ ↦ 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ le_rfl) fun x y hm ↦ by
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨_, _⟩⟩ |
          ⟨rfl, _⟩ | ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩⟩ |
          ⟨h, _, _, _, _⟩ | ⟨_, _, h1, h2, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inl (by
            have h2 : pathLen (fcGammaTilde.path 2002 0) = 2 := by decide
            rw [h2]; simp)
        · exact Or.inr (Or.inl (by simp [hterm_le]))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · omega
        · omega
    rw [hsum_pt, hsum_row, Finset.sum_const_zero, Finset.sum_const_zero, add_zero] at hbox
    rw [hpt0, hpt2002, hpt2003] at hbox; linarith
  · have hu' : u = 2002 := Fin.ext hu2; have hv' : v = 2003 := Fin.ext hv3; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 2002 2003 = 8 / 10 ^ 15 by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((2002 : Fin 2004), (2003 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 2002 ∧ y = 0 then (πt 2002).toReal * (πt 0).toReal * 2 else 0)
      (g2 := fun x y ↦ if y = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun _ _ ↦ 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ le_rfl) fun x y hm ↦ by
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨rfl, rfl, ⟨_, _⟩ | ⟨h, _⟩⟩ |
          ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩⟩ | ⟨rfl, _⟩ |
          ⟨_, _, h1, h2, _⟩ | ⟨h, _, _, _, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inl (by
            have h2 : pathLen (fcGammaTilde.path 2002 0) = 2 := by decide
            rw [h2]; simp)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · exact Or.inr (Or.inl (by simp [hterm_le]))
        · omega
        · omega
    rw [hsum_pt, hsum_col, Finset.sum_const_zero, Finset.sum_const_zero, add_zero] at hbox
    rw [hpt0, hpt2002, hpt2003] at hbox; linarith
  · have hu' : u = 2003 := Fin.ext hu3; have hv' : v = 2002 := Fin.ext hv2; subst hu'; subst hv'
    rw [show fcFlux (8 / 10 ^ 15) 2003 2002 = 8 / 10 ^ 15 by norm_num [fcFlux]]
    have hbox := fc_edge_sum_le_three
      (f := fun x y ↦ (πt x).toReal * (πt y).toReal * (pathLen (fcGammaTilde.path x y) : ℝ))
      (P := fun x y ↦ ((2003 : Fin 2004), (2002 : Fin 2004)) ∈ pathEdges (fcGammaTilde.path x y))
      (g1 := fun x y ↦ if x = 0 ∧ y = 2002 then (πt 0).toReal * (πt 2002).toReal * 2 else 0)
      (g2 := fun x y ↦ if x = 2003 then (πt x).toReal * (πt y).toReal * 2002 else 0)
      (g3 := fun _ _ ↦ 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (fun _ _ ↦ by split_ifs <;> positivity)
      (fun _ _ ↦ le_rfl) fun x y hm ↦ by
        rcases fcPath_edge_cases hm with
          ⟨rfl, rfl, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨rfl, rfl, ⟨h, _⟩ | ⟨_, h⟩⟩ |
          ⟨rfl, _⟩ | ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩⟩ |
          ⟨h, _, _, _, _⟩ | ⟨_, _, h1, h2, _⟩
        · exact absurd h (by decide)
        · exact Or.inl (by
            have h2 : pathLen (fcGammaTilde.path 0 2002) = 2 := by decide
            rw [h2]; simp)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inr (Or.inl (by simp [hterm_le]))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · omega
        · omega
        · omega
    rw [hsum_pt, hsum_row, Finset.sum_const_zero, Finset.sum_const_zero, add_zero] at hbox
    rw [hpt0, hpt2002, hpt2003] at hbox; linarith

private theorem fc_path_crosses_0_1_and_long {l : List (Fin 2004)}
    (hhead : l.head? = some 0) (hlast : l.getLast? = some 2002)
    (hno2003 : (2003 : Fin 2004) ∉ l)
    (hadj : ∀ e ∈ pathEdges l, fcFlux (1 / (4 * 10 ^ 20)) e.1 e.2 ≠ 0) :
    ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges l ∧ 2002 ≤ pathLen l := by
  have h01 : ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges l := by
    cases l with
    | nil => simp at hhead
    | cons u t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases t with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq, Fin.ext_iff] at hlast; omega
      | cons v t' =>
        have he0 : (0, v) ∈ pathEdges (0 :: v :: t') := by
          rw [pathEdges_cons_cons]; exact List.mem_cons_self
        have hf0 := hadj (0, v) he0
        have hv2003 : v ≠ 2003 := fun h ↦ hno2003 (by subst h; simp)
        rcases fcFlux_ne_zero_side hf0 with
          ⟨_, hv1⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩ |
          ⟨_, hv3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv' : v = 1 := Fin.ext hv1; subst hv'; exact he0
        · exfalso; simp at h1
        · exfalso; simp at h1
        · exfalso; dsimp at h3; omega
        · exfalso; apply hv2003; exact Fin.ext (by dsimp at hv3; simp [hv3])
        · exfalso; simp at h1
        · exfalso; simp at h1
        · exfalso; simp at h1
  have hstep : ∀ (a b : Fin 2004) (m : List (Fin 2004)),
      m.head? = some a → m.getLast? = some b →
      (∀ e ∈ pathEdges m, e.2.val ≤ e.1.val + 1) → b.val ≤ a.val + pathLen m := by
    intro a b m hmhead hmlast hmstep
    induction m generalizing a with
    | nil => simp at hmhead
    | cons u t ih =>
      simp only [List.head?_cons, Option.some.injEq] at hmhead; subst hmhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hmlast; subst hmlast
        rw [pathLen_eq_length, pathEdges_singleton, List.length_nil]; exact Nat.le_add_right _ _
      | cons v t' =>
        simp only [List.getLast?_cons_cons] at hmlast
        have h1 : v.val ≤ u.val + 1 :=
          hmstep (u, v) (by rw [pathEdges_cons_cons]; exact List.mem_cons_self)
        have hrec := ih v rfl hmlast fun e he ↦
          hmstep e (by rw [pathEdges_cons_cons]; exact List.mem_cons_of_mem _ he)
        have hlen : pathLen (u :: v :: t') = pathLen (v :: t') + 1 := by
          rw [pathLen_eq_length, pathEdges_cons_cons, List.length_cons, pathLen_eq_length]
        omega
  have hlen : 2002 ≤ pathLen l := by
    have hle := hstep 0 2002 l hhead hlast fun e he ↦ by
      rcases fcFlux_ne_zero_side (hadj e he) with
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ |
        ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · omega
      · omega
      · omega
      · omega
      · exact absurd (pathEdges_mem_left_right he).2
          (by rw [show e.2 = 2003 from Fin.ext h2]; exact hno2003)
      · exact absurd (pathEdges_mem_left_right he).1
          (by rw [show e.1 = 2003 from Fin.ext h1]; exact hno2003)
      · exact absurd (pathEdges_mem_left_right he).2
          (by rw [show e.2 = 2003 from Fin.ext h2]; exact hno2003)
      · exact absurd (pathEdges_mem_left_right he).1
          (by rw [show e.1 = 2003 from Fin.ext h1]; exact hno2003)
    dsimp at hle; omega
  exact ⟨h01, hlen⟩

/-- **Counterexample to Theorem 3.1 (`main.tex:243-249`) after fixing the
copying typo**:
Even after replacing Bergamaschi's literal mass bound `1 - 3 a² ρ̃ θ π(Ω_θ)` with Crosson–Harrow's
`1 - π(Ω_θ) - 3 a² ρ̃ π̃(Ω_θ)`, there exists a 2004-state lazy reversible Markov chain pair
`(P, π)` and `(P̃, π̃)` sharing the exact same adjacency graph, with exact density ratio
`a = max_x π(x)/π̃(x) < 101/100`, `θ = 1/2`, `Ω_θ = {2003}`, exact transition ratio
`P̃(u, v) ≤ a P(u, v)` on `Ω₀ = Ω \ Ω_θ`, canonical paths `Γ̃` with congestion `ρ̃ = 3 · 10¹¹`,
and `3 a² ρ̃ π̃(Ω_θ) < 1/30 < 1`, such that EVERY pair of subsets `G, H ⊆ Ω₀` satisfying
`π(G) ≥ 1 - π(Ω_θ) - 3 a² ρ̃ π̃(Ω_θ)` and EVERY multi-commodity canonical flow
`F : CanonicalFlowOn P G H` has length-weighted congestion strictly exceeding
`16 a · a² · ρ̃ · θ⁻¹` (showing no canonical flow inside `Ω₀` or `Ω_G` satisfies Eq. (21)). -/
theorem most_paths_corrected_flow_counterexample :
    ∃ (P Ptilde : Cslib.Probability.MarkovChain (Fin 2004)) (π πtilde : PMF (Fin 2004))
      (a : ℝ) (Γtilde : CanonicalPathsOn Ptilde Finset.univ),
      let Ωθ := omegaThetaSet π πtilde (1 / 2)
      let Ω0 := Finset.univ \ Ωθ
      P.IsReversible π ∧
      Ptilde.IsReversible πtilde ∧
      (∀ x : Fin 2004, (2 : ℝ≥0∞)⁻¹ ≤ P x x) ∧
      (∀ x : Fin 2004, (2 : ℝ≥0∞)⁻¹ ≤ Ptilde x x) ∧
      (∀ u v : Fin 2004, u ≠ v → (P u v ≠ 0 ↔ Ptilde u v ≠ 0)) ∧
      (∀ x : Fin 2004, (π x).toReal ≤ a * (πtilde x).toReal) ∧
      (∃ x : Fin 2004, (π x).toReal = a * (πtilde x).toReal) ∧
      (∀ u ∈ Ω0, ∀ v ∈ Ω0, (Ptilde u v).toReal ≤ a * (P u v).toReal) ∧
      HasPathCongestionOn Ptilde πtilde Finset.univ Γtilde (3 * 10 ^ 11) ∧
      3 * a ^ 2 * (3 * 10 ^ 11) * (∑ x ∈ Ωθ, (πtilde x).toReal) < 1 ∧
      ∀ (G H : Finset (Fin 2004)) (F : CanonicalFlowOn P G H) (ρ : ℝ),
        H ⊆ Ω0 →
        1 - (∑ x ∈ Ωθ, (π x).toReal) - 3 * a ^ 2 * (3 * 10 ^ 11) * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
          ∑ x ∈ G, (π x).toReal →
        HasFlowCongestionOn P π G H F ρ →
        16 * a * a ^ 2 * (3 * 10 ^ 11) * (1 / 2 : ℝ)⁻¹ < ρ := by
  let πtilde := fcPMF fcWtilde fcWtilde_pos fcWtilde_sum
  let π := fcPMF fcW fcW_pos fcW_sum
  let Ptilde := fcChain fcWtilde (8 / 10 ^ 15) (by norm_num) fcWtilde_pos fct_off_sum_le_half
  let P := fcChain fcW (1 / (4 * 10 ^ 20)) (by norm_num) fcW_pos fc_off_sum_le_half
  have hπt : ∀ x : Fin 2004, (πtilde x).toReal = fcWtilde x := fun x ↦ fcPMF_apply _ _ x
  have hπ : ∀ x : Fin 2004, (π x).toReal = fcW x := fun x ↦ fcPMF_apply _ _ x
  set a : ℝ := fcW 1 / fcWtilde 1
  have ha_gt1 : 1 < a := by dsimp only [a]; norm_num [fcW, fcWtilde, fcWBase]
  have ha_lt : a < 101 / 100 := by dsimp only [a]; norm_num [fcW, fcWtilde, fcWBase]
  have hhalf_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hlazy_P : ∀ x : Fin 2004, (2 : ℝ≥0∞)⁻¹ ≤ P x x := fun x ↦ by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (P x) x), hhalf_eq]
    exact ENNReal.ofReal_le_ofReal (by rw [fcChain_apply_self x]; linarith [fc_off_sum_le_half x])
  have hlazy_Pt : ∀ x : Fin 2004, (2 : ℝ≥0∞)⁻¹ ≤ Ptilde x x := fun x ↦ by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (Ptilde x) x), hhalf_eq]
    exact ENNReal.ofReal_le_ofReal (by rw [fcChain_apply_self x]; linarith [fct_off_sum_le_half x])
  have hsame : ∀ u v : Fin 2004, u ≠ v → (P u v ≠ 0 ↔ Ptilde u v ≠ 0) := fun u v huv ↦ by
    rw [fcChain_ne_zero_iff huv, fcChain_ne_zero_iff huv]
    dsimp only [fcFlux]; split_ifs <;> norm_num
  have ha_bound : ∀ x : Fin 2004, (π x).toReal ≤ a * (πtilde x).toReal := fun x ↦ by
    rw [hπ x, hπt x]
    by_cases h1 : x = 1
    · subst h1; dsimp only [a]; rw [div_mul_cancel₀ _ (fcWtilde_pos 1).ne']
    · have h1v : x.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
      have hle : fcW x ≤ fcWtilde x := by
        dsimp only [fcW, fcWtilde, fcWBase]; split_ifs <;> norm_num
      exact hle.trans (le_mul_of_one_le_left (fcWtilde_pos x).le ha_gt1.le)
  have ha_eq : (π 1).toReal = a * (πtilde 1).toReal := by
    rw [hπ 1, hπt 1]; dsimp only [a]; rw [div_mul_cancel₀ _ (fcWtilde_pos 1).ne']
  have hΩθ : omegaThetaSet π πtilde (1 / 2) = {2003} := by
    ext x
    rw [mem_omegaThetaSet, Finset.mem_singleton, hπ x, hπt x]
    constructor
    · intro hle
      by_contra hne
      have hneq : x.val ≠ 2003 := fun hv ↦ hne (Fin.ext hv)
      by_cases h1 : x.val = 1
      · have hx1 : x = 1 := Fin.ext h1
        subst hx1; norm_num [fcW, fcWtilde, fcWBase] at hle
      · have heq : fcW x = fcWtilde x := by dsimp only [fcW, fcWtilde, fcWBase]; split_ifs <;> rfl
        rw [heq] at hle; linarith [fcWtilde_pos x]
    · rintro rfl; norm_num [fcW, fcWtilde, fcWBase]
  have hR_bound : ∀ u ∈ Finset.univ \ omegaThetaSet π πtilde (1 / 2),
      ∀ v ∈ Finset.univ \ omegaThetaSet π πtilde (1 / 2),
      (Ptilde u v).toReal ≤ a * (P u v).toReal := by
    intro u hu v hv
    rw [hΩθ, Finset.mem_sdiff, Finset.mem_singleton] at hu hv
    rcases eq_or_ne u v with rfl | huv
    · have hoff_le :
          ∑ z ∈ Finset.univ.erase u, fcFlux (1 / (4 * 10 ^ 20)) u z / fcW u ≤
            ∑ z ∈ Finset.univ.erase u, fcFlux (8 / 10 ^ 15) u z / fcWtilde u := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hflux_le : fcFlux (1 / (4 * 10 ^ 20)) u z ≤ fcFlux (8 / 10 ^ 15) u z := by
          dsimp only [fcFlux]; split_ifs <;> norm_num
        have hw_le : fcWtilde u ≤ fcW u := by
          dsimp only [fcW, fcWtilde, fcWBase]
          split_ifs with h0 h1 h2 h3
          · rfl
          · norm_num
          · rfl
          · exact absurd (Fin.ext h3) hu.2
          · rfl
        exact div_le_div₀ (fcFlux_nonneg (by norm_num) u z) hflux_le (fcWtilde_pos u) hw_le
      have hdiag : (Ptilde u u).toReal ≤ (P u u).toReal := by
        rw [fcChain_apply_self u, fcChain_apply_self u]; linarith
      exact hdiag.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg ha_gt1.le)
    · rw [fcChain_apply_ne huv, fcChain_apply_ne huv]
      have hflux_eq : fcFlux (8 / 10 ^ 15) u v = fcFlux (1 / (4 * 10 ^ 20)) u v := by
        dsimp only [fcFlux]
        have hu2003 : u.val ≠ 2003 := fun h ↦ hu.2 (Fin.ext h)
        have hv2003 : v.val ≠ 2003 := fun h ↦ hv.2 (Fin.ext h)
        split_ifs <;> first | rfl | omega
      rw [hflux_eq]
      have hle_wt : fcW u ≤ a * fcWtilde u := by rw [← hπ u, ← hπt u]; exact ha_bound u
      have hdiv_le : (fcWtilde u)⁻¹ ≤ a * (fcW u)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (fcWtilde_pos u)]
        calc 1 = fcW u * (fcW u)⁻¹ := (mul_inv_cancel₀ (fcW_pos u).ne').symm
          _ ≤ (a * fcWtilde u) * (fcW u)⁻¹ :=
            mul_le_mul_of_nonneg_right hle_wt (inv_nonneg.mpr (fcW_pos u).le)
          _ = (a * (fcW u)⁻¹) * fcWtilde u := by ring
      calc fcFlux (1 / (4 * 10 ^ 20)) u v / fcWtilde u
          = fcFlux (1 / (4 * 10 ^ 20)) u v * (fcWtilde u)⁻¹ := div_eq_mul_inv _ _
        _ ≤ fcFlux (1 / (4 * 10 ^ 20)) u v * (a * (fcW u)⁻¹) :=
          mul_le_mul_of_nonneg_left hdiv_le (fcFlux_nonneg (by norm_num) u v)
        _ = a * (fcFlux (1 / (4 * 10 ^ 20)) u v / fcW u) := by ring
  have hπt_Ωθ : ∑ x ∈ omegaThetaSet π πtilde (1 / 2), (πtilde x).toReal = 32 / 10 ^ 15 := by
    rw [hΩθ, Finset.sum_singleton, hπt 2003]; norm_num [fcWtilde, fcWBase]
  have hπ_Ωθ : ∑ x ∈ omegaThetaSet π πtilde (1 / 2), (π x).toReal = 1 / 10 ^ 20 := by
    rw [hΩθ, Finset.sum_singleton, hπ 2003]; norm_num [fcW, fcWBase]
  have ha2_lt : a ^ 2 < 103 / 100 := by
    have h := pow_lt_pow_left₀ ha_lt (by linarith only [ha_gt1]) (by norm_num : 2 ≠ 0)
    linarith only [h]
  have hhyp : 3 * a ^ 2 * (3 * 10 ^ 11) *
      (∑ x ∈ omegaThetaSet π πtilde (1 / 2), (πtilde x).toReal) < 1 := by
    rw [hπt_Ωθ]; nlinarith only [ha2_lt]
  refine ⟨P, Ptilde, π, πtilde, a, fcGammaTilde,
    fcChain_isReversible (by norm_num) fcW_pos fcW_sum fc_off_sum_le_half,
    fcChain_isReversible (by norm_num) fcWtilde_pos fcWtilde_sum fct_off_sum_le_half,
    hlazy_P, hlazy_Pt, hsame, ha_bound, ⟨1, ha_eq⟩, hR_bound, fc_congestion, hhyp, ?_⟩
  intro G H F ρ hH_sub hG_mass hcongF
  have hloss_lt :
      (∑ x ∈ omegaThetaSet π πtilde (1 / 2), (π x).toReal) +
        3 * a ^ 2 * (3 * 10 ^ 11) *
          (∑ x ∈ omegaThetaSet π πtilde (1 / 2), (πtilde x).toReal) < 1 / 30 := by
    rw [hπ_Ωθ, hπt_Ωθ]; nlinarith only [ha2_lt]
  have hmem_of_1_30 : ∀ z : Fin 2004, (π z).toReal = 1 / 30 → z ∈ G := by
    intro z hz
    by_contra hnz
    have hsub : G ⊆ Finset.univ.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnz (h ▸ hx), Finset.mem_univ x⟩
    have hle : ∑ x ∈ G, (π x).toReal ≤ 1 - (π z).toReal := by
      have h1 := Cslib.Probability.PMF.sum_toReal π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at h1
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (π x).toReal) hsub
        fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith only [h1, h2]
    linarith only [hG_mass, hloss_lt, hle, hz]
  have h0_mem : (0 : Fin 2004) ∈ G := hmem_of_1_30 0 (by rw [hπ 0]; norm_num [fcW, fcWBase])
  have h2002_mem : (2002 : Fin 2004) ∈ G :=
    hmem_of_1_30 2002 (by rw [hπ 2002]; norm_num [fcW, fcWBase])
  have hF_ne : F.flow 0 2002 ≠ [] := by
    intro hemp; have h1 := F.sum_one 0 h0_mem 2002 h2002_mem; rw [hemp] at h1; norm_num at h1
  obtain ⟨pw0, hpw0_mem⟩ := List.exists_mem_of_ne_nil _ hF_ne
  have h01_and_len : ∀ pw ∈ F.flow 0 2002,
      ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 ∧ 2002 ≤ pathLen pw.2 := by
    intro pw hpw
    refine fc_path_crosses_0_1_and_long (F.head_eq 0 h0_mem 2002 h2002_mem pw hpw)
      (F.last_eq 0 h0_mem 2002 h2002_mem pw hpw) ?_ ?_
    · intro hm
      have hm0 := hH_sub (F.mem_sub 0 h0_mem 2002 h2002_mem pw hpw 2003 hm)
      rw [hΩθ, Finset.mem_sdiff, Finset.mem_singleton] at hm0; exact hm0.2 rfl
    · intro e he
      have hne : e.1 ≠ e.2 := pathEdges_ne_of_nodup (F.nodup 0 h0_mem 2002 h2002_mem pw hpw) he
      exact (fcChain_ne_zero_iff hne).mp (F.adj 0 h0_mem 2002 h2002_mem pw hpw e he)
  have h0_H : (0 : Fin 2004) ∈ H := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (F.head_eq 0 h0_mem 2002 h2002_mem pw0 hpw0_mem)
    exact F.mem_sub 0 h0_mem 2002 h2002_mem pw0 hpw0_mem 0 (by rw [ht]; exact List.mem_cons_self)
  have h1_H : (1 : Fin 2004) ∈ H := by
    have h01 := (h01_and_len pw0 hpw0_mem).1
    exact F.mem_sub 0 h0_mem 2002 h2002_mem pw0 hpw0_mem 1 (pathEdges_mem_left_right h01).2
  have hP01_ne : P 0 1 ≠ 0 := (fcChain_ne_zero_iff (by decide)).mpr (by norm_num [fcFlux])
  have hcong01 := hcongF 0 h0_H 1 h1_H (by decide) hP01_ne
  have hflow_0_2002 :
      (π 0).toReal * (π 2002).toReal * 2002 ≤
        ((F.flow 0 2002).map fun pw ↦
          if ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 then
            pw.1 * (π 0).toReal * (π 2002).toReal * (pathLen pw.2 : ℝ)
          else 0).sum := by
    have hpw_le : ∀ pw ∈ F.flow 0 2002,
        pw.1 * ((π 0).toReal * (π 2002).toReal * 2002) ≤
          if ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 then
            pw.1 * (π 0).toReal * (π 2002).toReal * (pathLen pw.2 : ℝ)
          else 0 := by
      intro pw hpw
      obtain ⟨h01, hlen⟩ := h01_and_len pw hpw
      rw [ite_eq_left h01]
      have hlenR : (2002 : ℝ) ≤ (pathLen pw.2 : ℝ) := by exact_mod_cast hlen
      have hw_nn : 0 ≤ pw.1 := F.nonneg 0 h0_mem 2002 h2002_mem pw hpw
      have hprod_nn : 0 ≤ pw.1 * (π 0).toReal * (π 2002).toReal :=
        mul_nonneg (mul_nonneg hw_nn ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      nlinarith
    have hmap : ∀ (l : List (ℝ × List (Fin 2004))) (f g : ℝ × List (Fin 2004) → ℝ),
        (∀ pw ∈ l, f pw ≤ g pw) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a List.mem_cons_self)
          (ih fun pw hpw ↦ hfg pw (List.mem_cons_of_mem a hpw))
    calc (π 0).toReal * (π 2002).toReal * 2002
        = ((F.flow 0 2002).map Prod.fst).sum * ((π 0).toReal * (π 2002).toReal * 2002) := by
          rw [F.sum_one 0 h0_mem 2002 h2002_mem, one_mul]
      _ = ((F.flow 0 2002).map fun pw ↦ pw.1 * ((π 0).toReal * (π 2002).toReal * 2002)).sum := by
          rw [List.sum_map_mul_right]
      _ ≤ _ := hmap _ _ _ hpw_le
  have hterm_le :
      ((F.flow 0 2002).map fun pw ↦
        if ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 then
          pw.1 * (π 0).toReal * (π 2002).toReal * (pathLen pw.2 : ℝ)
        else 0).sum ≤
      ∑ x ∈ G, ∑ y ∈ G,
        ((F.flow x y).map fun pw ↦
          if ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 then
            pw.1 * (π x).toReal * (π y).toReal * (pathLen pw.2 : ℝ)
          else 0).sum := by
    let term : Fin 2004 → Fin 2004 → ℝ := fun x y ↦ ((F.flow x y).map fun pw ↦
      if ((0 : Fin 2004), (1 : Fin 2004)) ∈ pathEdges pw.2 then
        pw.1 * (π x).toReal * (π y).toReal * (pathLen pw.2 : ℝ) else 0).sum
    have hterm_nn : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ term x y := fun x hx y hy ↦
      List.sum_nonneg fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨pw, hpw, rfl⟩
        split_ifs
        · have hw_nn := F.nonneg x hx y hy pw hpw; positivity
        · exact le_rfl
    exact (Finset.single_le_sum (f := term 0) (fun y hy ↦ hterm_nn 0 h0_mem y hy) h2002_mem).trans
      (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ G, term x y)
        (fun x hx ↦ Finset.sum_nonneg fun y hy ↦ hterm_nn x hx y hy) h0_mem)
  have hcap01 : (π 0).toReal * (P 0 1).toReal = 1 / (7 * 10 ^ 12) := by
    rw [hπ 0, fcChain_apply_ne (by decide), mul_div_cancel₀ _ (fcW_pos 0).ne']; norm_num [fcFlux]
  have hprod : (π 0).toReal * (π 2002).toReal * 2002 = 2002 / 900 := by
    rw [hπ 0, hπ 2002]; norm_num [fcW, fcWBase]
  have hρ_lb : (2002 / 900 : ℝ) ≤ ρ * (1 / (7 * 10 ^ 12)) := by
    rw [← hprod, ← hcap01, ← mul_assoc]; exact (hflow_0_2002.trans hterm_le).trans hcong01
  have hρ_gt : (15 * 10 ^ 12 : ℝ) < ρ := by linarith only [hρ_lb]
  have ha3_lt : a ^ 3 < 104 / 100 := by
    have hpow : a ^ 3 < (101 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ ha_lt (by linarith) (by norm_num)
    linarith only [hpow]
  have hclaimed_lt : 16 * a * a ^ 2 * (3 * 10 ^ 11) * (1 / 2 : ℝ)⁻¹ < 10 * 10 ^ 12 := by
    have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    have hpow : 16 * a * a ^ 2 * (3 * 10 ^ 11) * 2 = 96 * 10 ^ 11 * a ^ 3 := by ring
    rw [hinv, hpow]; linarith only [ha3_lt]
  linarith only [hρ_gt, hclaimed_lt]

end Papers.arxiv_2011_15094
