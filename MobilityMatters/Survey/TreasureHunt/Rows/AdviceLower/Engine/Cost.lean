module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Tree

@[expose] public section

/-!
# Cost: every leaf excursion before the forward exit costs two moves (hub #3085 piece)

The walk counted by `missCount x W i` enters a leaf child of `v_i`; a leaf's only neighbour is
its parent, so the number of moves into leaves equals the number of moves out of leaves while the
walk ends at the non-leaf `v_D` (`moves_balance`). The first forward exits `v_i → v_(i+1)` exist
(`forward_exit`: the walk has to enter the subtree of `v_(i+1)`, and its only entrance is that
edge) and are `D` further moves between non-leaves.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- A leaf of `T x`: a non-root node that is not the forward child of its spine node. -/
abbrev mLeaf {D k : ℕ} (x : Fin D → Fin k) (v : ℕ) : Prop :=
  v ≠ 0 ∧ mPrt k v ≠ xAt x (mLvl k v)

/-- For `m < D`, the spine node `v_(m+1)` sits at level `m` and its parent is the `m`-th choice `xAt x m`; this is the index fact behind every spine argument in this file. -/
theorem cost_spine_lvl {D k : ℕ} (x : Fin D → Fin k) {m : ℕ} (hm : m < D) :
    mLvl k (mSpine x (m + 1)) = m ∧ mPrt k (mSpine x (m + 1)) = xAt x m := by
  rw [spine_succ]; exact lvl_of (xAt_lt x hm)

/-- The spine starts at the root: `v_0 = 0`. -/
theorem cost_spine_zero {D k : ℕ} (x : Fin D → Fin k) : mSpine x 0 = 0 := by simp [mSpine]

/-- Every spine node `v_(m+1)` after the first is not the root, since its index is `1 + ...`. -/
theorem cost_spine_ne_zero {D k : ℕ} (x : Fin D → Fin k) (m : ℕ) : mSpine x (m + 1) ≠ 0 := by
  rw [spine_succ]; omega

/-- No spine node `v_j` with `j ≤ D` is a leaf (`mLeaf`): `v_0` is the root, and `v_(m+1)` is the forward child of its parent by `cost_spine_lvl`. This lets the forward exits and the end node `v_D` be counted as moves between non-leaves. -/
theorem cost_spine_not_leaf {D k : ℕ} (x : Fin D → Fin k) {j : ℕ} (hj : j ≤ D) :
    ¬ mLeaf x (mSpine x j) := by
  rintro ⟨h0, hp⟩
  rcases j with _ | m
  · exact h0 (cost_spine_zero x)
  · obtain ⟨hl, hpr⟩ := cost_spine_lvl x (show m < D by omega)
    exact hp (by rw [hl, hpr])

theorem cost_spine_inj {D k : ℕ} (x : Fin D → Fin k) {i j : ℕ} (hi : i ≤ D) (hj : j ≤ D)
    (h : mSpine x i = mSpine x j) : i = j := by
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rw [cost_spine_zero] at h; exact absurd h.symm (cost_spine_ne_zero x j)
  · rw [cost_spine_zero] at h; exact absurd h (cost_spine_ne_zero x i)
  · have h1 := (cost_spine_lvl x (show i < D by omega)).1
    have h2 := (cost_spine_lvl x (show j < D by omega)).1
    rw [h] at h1; omega

/-- The three kinds of edges of `T x`, at the level of indices. -/
theorem cost_adj_cases {D k : ℕ} (x : Fin D → Fin k) {u v : Fin (D * k + 1)}
    (h : millerAdj x u v) :
    (u.val = 0 ∧ ∃ p, p < k ∧ v.val = 1 + p) ∨
    (u.val ≠ 0 ∧ v.val = mSpine x (mLvl k u.val)) ∨
    (u.val ≠ 0 ∧ mInternal x u.val = true ∧
      ∃ p, 1 ≤ p ∧ p ≤ k ∧ v.val = (mLvl k u.val + 1) * k + p) := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [mNbr_val x u p hp]
  by_cases hu0 : u.val = 0
  · left
    rw [hu0] at hp ⊢
    refine ⟨rfl, p.val, ?_, ?_⟩
    · unfold mDeg at hp; split_ifs at hp <;> omega
    · simp [mNbrN, hp]
  · right
    rcases nbrN_cases x hu0 hp with ⟨-, hn⟩ | ⟨hp0, hpk, hi, hn⟩
    · exact Or.inl ⟨hu0, hn⟩
    · exact Or.inr ⟨hu0, hi, p.val, by omega, hpk, hn⟩

/-- A leaf's only neighbour is its spine node. -/
theorem cost_leaf_step {D k : ℕ} (x : Fin D → Fin k) {u v : Fin (D * k + 1)}
    (h : millerAdj x u v) (hl : mLeaf x u.val) : v.val = mSpine x (mLvl k u.val) := by
  rcases cost_adj_cases x h with ⟨h0, -⟩ | ⟨-, hv⟩ | ⟨-, hi, -⟩
  · exact absurd h0 hl.1
  · exact hv
  · rw [internal_iff] at hi; exact absurd hi.2.1 hl.2

/-- The subtree of `v_(i+1)`: the node `v_(i+1)` and every node at a level `> i`. -/
def mBelow {D k : ℕ} (x : Fin D → Fin k) (i v : ℕ) : Prop :=
  v = mSpine x (i + 1) ∨ (v ≠ 0 ∧ i + 1 ≤ mLvl k v)

/-- The only edge into the subtree of `v_(i+1)` is `v_i – v_(i+1)`. -/
theorem cost_below_enter {D k : ℕ} (x : Fin D → Fin k) {i : ℕ} (hi : i < D)
    {u v : Fin (D * k + 1)} (h : millerAdj x u v) (hu : ¬ mBelow x i u.val)
    (hv : mBelow x i v.val) : u.val = mSpine x i ∧ v.val = mSpine x (i + 1) := by
  obtain ⟨hsl, -⟩ := cost_spine_lvl x hi
  have hs0 := cost_spine_ne_zero x i
  rcases cost_adj_cases x h with ⟨hu0, p, hpk, hvp⟩ | ⟨hu0, hvs⟩ | ⟨hu0, hin, p, hp1, hpk, hvp⟩
  · have hl0 : mLvl k v.val = 0 := by
      rw [hvp]; have := (lvl_of (k := k) (l := 0) hpk).1; rwa [zero_mul, zero_add] at this
    rcases hv with hv | ⟨-, hv⟩
    · have hi0 : i = 0 := by rw [← hv, hl0] at hsl; omega
      subst hi0
      exact ⟨by rw [hu0, cost_spine_zero], hv⟩
    · omega
  · exfalso; apply hu
    obtain ⟨hlu, -, -⟩ := decomp_node hu0 u.isLt
    rcases hm : mLvl k u.val with _ | m
    · rw [hm, cost_spine_zero] at hvs
      rcases hv with hv | ⟨hv0, -⟩ <;> omega
    · rw [hm] at hvs hlu
      have hvl := (cost_spine_lvl x (show m < D by omega)).1
      rw [← hvs] at hvl
      right; refine ⟨hu0, ?_⟩
      rcases hv with hv | ⟨-, hv⟩
      · have := cost_spine_inj x (show m + 1 ≤ D by omega) (show i + 1 ≤ D by omega)
          (hvs.symm.trans hv)
        omega
      · omega
  · rw [internal_iff] at hin
    obtain ⟨-, hpx, hlD⟩ := hin
    obtain ⟨-, -, hud⟩ := decomp_node hu0 u.isLt
    have hus : u.val = mSpine x (mLvl k u.val + 1) := by
      rw [spine_succ, ← hpx]; exact hud
    have hvl : mLvl k v.val = mLvl k u.val + 1 := by
      have e : (mLvl k u.val + 1) * k + 1 + (p - 1) = v.val := by rw [hvp]; omega
      have := (lvl_of (k := k) (l := mLvl k u.val + 1) (j := p - 1) (by omega)).1
      rwa [e] at this
    rcases hv with hv | ⟨-, hv⟩
    · have hli : mLvl k u.val + 1 = i := by rw [← hv, hvl] at hsl; exact hsl
      exact ⟨by rw [hus, hli], hv⟩
    · exfalso; apply hu
      by_cases hli : mLvl k u.val = i
      · left; rw [hus, hli]
      · right; exact ⟨hu0, by omega⟩

theorem cost_exists_cross (P : ℕ → Prop) (h0 : ¬ P 0) : ∀ r, P r → ∃ t < r, ¬ P t ∧ P (t + 1)
  | 0, h => absurd h h0
  | r + 1, h => by
    by_cases hr : P r
    · obtain ⟨t, ht, h1, h2⟩ := cost_exists_cross P h0 r hr
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨r, by omega, hr, h⟩

/-- A walk from the root that reaches `v_D` crosses every spine edge `v_i → v_(i+1)`. -/
theorem forward_exit {D k : ℕ} (x : Fin D → Fin k) {W : ℕ → Fin (D * k + 1)}
    (hW : MillerTreeWalk x W) {r : ℕ} (hr : (W r).val = mSpine x D) {i : ℕ} (hi : i < D) :
    ∃ t < r, (W t).val = mSpine x i ∧ (W (t + 1)).val = mSpine x (i + 1) := by
  have hw0 : (W 0).val = 0 := by rw [hW.1]; rfl
  have h0 : ¬ mBelow x i (W 0).val := by
    rintro (h | ⟨h, -⟩)
    · have := cost_spine_ne_zero x i; omega
    · exact h hw0
  have hrb : mBelow x i (W r).val := by
    rw [hr]
    by_cases hD : D = i + 1
    · left; subst hD; rfl
    · right
      obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
      exact ⟨cost_spine_ne_zero x m, by rw [(cost_spine_lvl x (by omega : m < m + 1)).1]; omega⟩
  obtain ⟨t, ht, h1, h2⟩ := cost_exists_cross (fun t => mBelow x i (W t).val) h0 r hrb
  rcases hW.2 t with he | ha
  · exact absurd (he ▸ h2) h1
  · exact ⟨t, ht, cost_below_enter x hi ha h1 h2⟩

/-- Moves into leaves and moves out of leaves balance, up to the current position. -/
theorem moves_balance {D k : ℕ} (x : Fin D → Fin k) (W : ℕ → Fin (D * k + 1)) (hW0 : W 0 = 0)
    (n : ℕ) :
    (∑ t ∈ Finset.range n, if W (t + 1) ≠ W t ∧ mLeaf x (W (t + 1)).val then 1 else 0)
      = (∑ t ∈ Finset.range n, if W (t + 1) ≠ W t ∧ mLeaf x (W t).val then 1 else 0)
        + (if mLeaf x (W n).val then 1 else 0) := by
  induction n with
  | zero =>
    have : ¬ mLeaf x (W 0).val := by rw [hW0]; exact fun h => h.1 rfl
    simp [this]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    by_cases hm : W (n + 1) = W n
    · simp [hm]
    · simp only [ne_eq, hm, not_false_eq_true, true_and]

theorem millerCost {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (x : Fin D → Fin k)
    (W : ℕ → Fin (D * k + 1)) (hW : MillerTreeWalk x W) (r : ℕ) (hr : (W r).val = mSpine x D) :
    D + 2 * ∑ i, missCount x W i ≤ MoveCost W r := by
  -- the bound holds for every `D` and `k`; the stub's range hypotheses are not needed
  clear hD hk
  have hf : ∀ i : Fin D, ∃ t < r,
      (W t).val = mSpine x i.val ∧ (W (t + 1)).val = mSpine x (i.val + 1) :=
    fun i => forward_exit x hW hr i.isLt
  choose f hfr hf1 hf2 using hf
  have hstep : ∀ t, W (t + 1) ≠ W t → mLeaf x (W t).val → ¬ mLeaf x (W (t + 1)).val := by
    intro t hne hl
    rcases hW.2 t with he | ha
    · exact absurd he hne
    · rw [cost_leaf_step x ha hl]
      exact cost_spine_not_leaf x (le_of_lt (decomp_node hl.1 (W t).isLt).1)
  -- the forward exits
  set C : Finset ℕ := Finset.univ.image f with hCdef
  have hCsub : C ⊆ Finset.range r := by
    intro t ht
    rw [hCdef, Finset.mem_image] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact Finset.mem_range.mpr (hfr i)
  have hCcard : C.card = D := by
    rw [hCdef, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    have h := (hf1 i).symm.trans (hij ▸ hf1 j)
    exact Fin.ext (cost_spine_inj x (le_of_lt i.isLt) (le_of_lt j.isLt) h)
  have hC : ∀ t ∈ C, W (t + 1) ≠ W t ∧ ¬ mLeaf x (W t).val ∧ ¬ mLeaf x (W (t + 1)).val := by
    intro t ht
    rw [hCdef, Finset.mem_image] at ht
    obtain ⟨i, -, rfl⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have h := (hf2 i).symm.trans ((congrArg Fin.val he).trans (hf1 i))
      have := cost_spine_inj x (show i.val + 1 ≤ D from i.isLt) (le_of_lt i.isLt) h
      omega
    · rw [hf1 i]; exact cost_spine_not_leaf x (le_of_lt i.isLt)
    · rw [hf2 i]; exact cost_spine_not_leaf x i.isLt
  -- each move is counted at most once
  have hpt : ∀ t, ((if W (t + 1) ≠ W t ∧ mLeaf x (W (t + 1)).val then 1 else 0)
      + (if W (t + 1) ≠ W t ∧ mLeaf x (W t).val then 1 else 0)
      + (if t ∈ C then 1 else 0) : ℕ) ≤ (if W (t + 1) = W t then 0 else 1) := by
    intro t
    have hCt := hC t
    have hst := hstep t
    split_ifs <;> first | omega | (exfalso; tauto)
  have hsum := Finset.sum_le_sum (s := Finset.range r) (fun t _ => hpt t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hCs : (∑ t ∈ Finset.range r, if t ∈ C then 1 else 0) = D := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hCsub, hCcard]
  -- the miss rounds
  set N : Fin D → Finset ℕ := fun i => (Finset.range r).filter (fun t =>
    (W t).val = mSpine x i.val ∧ (W (t + 1) ≠ W t ∧ mLeaf x (W (t + 1)).val)) with hN
  have hg : ∀ i, missCount x W i ≤ (N i).card := by
    intro i
    have hex : ∃ t, (W t).val = mSpine x i.val ∧ (W (t + 1)).val = mSpine x (i.val + 1) :=
      ⟨f i, hf1 i, hf2 i⟩
    unfold missCount
    rw [dite_eq_left hex]
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htl, hw, hn0, hlv, hpr⟩ := ht
    have htf : t < f i := lt_of_lt_of_le htl (Nat.find_min' _ ⟨hf1 i, hf2 i⟩)
    have hleaf : mLeaf x (W (t + 1)).val := ⟨hn0, by rw [hlv]; exact hpr⟩
    rw [hN, Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := hfr i; omega, hw, ?_, hleaf⟩
    intro he
    rw [he, hw] at hleaf
    exact cost_spine_not_leaf x (le_of_lt i.isLt) hleaf
  have hdisj : ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint N := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t hti htj
    rw [hN, Finset.mem_filter] at hti htj
    exact hij (Fin.ext (cost_spine_inj x (le_of_lt i.isLt) (le_of_lt j.isLt)
      (hti.2.1.symm.trans htj.2.1)))
  have hA : (Finset.univ.biUnion N).card ≤ ((Finset.range r).filter
      (fun t => W (t + 1) ≠ W t ∧ mLeaf x (W (t + 1)).val)).card := by
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨i, -, ht⟩ := ht
    rw [hN, Finset.mem_filter] at ht
    rw [Finset.mem_filter]
    exact ⟨ht.1, ht.2.2⟩
  rw [Finset.card_biUnion hdisj, Finset.card_filter] at hA
  have hgs : ∑ i, missCount x W i ≤ ∑ i, (N i).card := Finset.sum_le_sum fun i _ => hg i
  have hbal := moves_balance x W hW.1 r
  have hrl : ¬ mLeaf x (W r).val := by rw [hr]; exact cost_spine_not_leaf x le_rfl
  rw [ite_eq_right hrl] at hbal
  have hmc : (∑ t ∈ Finset.range r, if W (t + 1) = W t then 0 else 1) = MoveCost W r := by
    unfold MoveCost
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : W (t + 1) = W t <;> simp [h]
  omega

end MobilityMatters.Survey.TreasureHunt.AdviceLower
