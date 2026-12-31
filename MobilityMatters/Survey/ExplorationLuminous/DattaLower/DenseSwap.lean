module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: one block that stays or swaps

Subtask of hub task 13.  The start is one block of `k ≥ 2` robots.  A border robot sees
`(1, 1, 0)` or `(0, 1, 1)` according to its orientation, a robot inside the block sees
`(1, 1, 1)`.  Three cases ([Datta2013Local], Lemmas 3.2 and 3.3, p. 7, and the terminal start):

1. a border robot can stay, and there is no robot inside (`k = 2`) or it stays: nothing ever
   moves and the hole is never visited;
2. a border robot can step in, and a robot inside moves (or `k = 2`): two adjacent robots
   exchange their nodes; the class of one-block placements is recurrent;
3. border robots stay under both orientations, robots inside move, `k ≥ 4`: two adjacent robots
   inside exchange their nodes, a border robot is activated where it stays.

| source | Lean name | status |
|---|---|---|
| Lemmas 3.2, 3.3 (`k > 3`) and the terminal one-block start | `dense_swap` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The number of robots on the node `v`. -/
def cnt {n k : ℕ} (p : Fin k → ZMod n) (v : ZMod n) : ℕ :=
  (Finset.univ.filter (fun j => p j = v)).card

/-- Where the robot `i` goes when it is activated with the orientation `o`. -/
def rdest {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n) (i : Fin k)
    (o : Bool) : ZMod n :=
  match R (cnt p (p i - (if o then 1 else -1))) (cnt p (p i))
      (cnt p (p i + (if o then 1 else -1))) with
  | none => p i
  | some false => p i - (if o then 1 else -1)
  | some true => p i + (if o then 1 else -1)

/-- **One round, robot by robot**: in `FairRuns.ringNext`, an activated robot `i ∈ s` goes to
`rdest R p i (o i)` and a robot outside `s` stays at `p i`.  Holds by `rfl`: `rdest` is the
`match` of `ringNext` with the three filtered counts written as `cnt`.  Used to unfold a round in
`swap_round` and `dense_swap`, and in `DenseThree.round_eq`, `DenseThree.three_5`,
`DenseThree.three_4`, `DenseOut.gap_forward`, `DenseOut.gap_backward`,
`DenseOut.singleton_round`, `DenseInLargeCompress.ringNext_relabel`,
`DenseInLargeCompress.round_of_moves`, `DenseInLargeCompress.compress`,
`DenseInLargeFreeze.freeze` and in `DenseInSmall`, `DenseInLargeOneSingleton`,
`DenseInLargePeelAway`. -/
theorem ringNext_eq {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (s : Finset (Fin k)) (o : Fin k → Bool) (i : Fin k) :
    ringNext R p s o i = if i ∈ s then rdest R p i (o i) else p i := rfl

/-- **Destination under orientation `true`**: the robot reads the view (robots on `p i - 1`,
on `p i`, on `p i + 1`); the rule's `none` keeps it in place, `some false` sends it to `p i - 1`,
`some true` to `p i + 1`.  Used in `can_right`, `can_left`, `can_stay_border`, `dense_swap`,
`DenseThree.move_opts`, `DenseOut.left_end`, `DenseOut.right_end`,
`DenseInLargeCompress.compress`, `DenseInLargeFreeze.inward_round`, `DenseInLargeFreeze.freeze`
and in `DenseInLargeOneSingleton`. -/
theorem rdest_true {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n) (i : Fin k) :
    rdest R p i true = match R (cnt p (p i - 1)) (cnt p (p i)) (cnt p (p i + 1)) with
      | none => p i
      | some false => p i - 1
      | some true => p i + 1 := by
  simp [rdest]

/-- **Destination under orientation `false`** (the mirror of `rdest_true`): the view is read
right to left (robots on `p i + 1`, on `p i`, on `p i - 1`); `none` keeps the robot in place,
`some false` sends it to `p i + 1`, `some true` to `p i - 1`.  Used in `can_right`, `can_left`,
`can_stay_border`, `DenseThree.move_opts`, `DenseOut.left_end`, `DenseOut.right_end`,
`DenseInLargeCompress.compress` and `DenseInLargeFreeze.inward_round`. -/
theorem rdest_false {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n) (i : Fin k) :
    rdest R p i false = match R (cnt p (p i + 1)) (cnt p (p i)) (cnt p (p i - 1)) with
      | none => p i
      | some false => p i + 1
      | some true => p i - 1 := by
  simp [rdest, sub_eq_add_neg]

/-- Two natural numbers below `n` with the same residue are equal. -/
theorem natCast_inj_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- The robots occupy the nodes `0, …, k - 1`, one each: **one block**. -/
def Block {n k : ℕ} (p : Fin k → ZMod n) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ j, p j = (((σ j).val : ℕ) : ZMod n)

/-- In a block, the node `a < n` has a robot exactly when `a < k`. -/
theorem cnt_block {n k : ℕ} (hk : k < n) (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (a : ℕ) (ha : a < n) :
    cnt p (a : ZMod n) = if a < k then 1 else 0 := by
  unfold cnt
  split
  · rename_i h
    rw [Finset.card_eq_one]
    refine ⟨σ.symm ⟨a, h⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hσ j]
    constructor
    · intro e
      have hv := natCast_inj_of_lt (n := n) (by have := (σ j).isLt; omega) ha e
      apply σ.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hv
    · rintro rfl
      simp
  · rename_i h
    rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [hσ j]
    intro e
    have hv := natCast_inj_of_lt (n := n) (by have := (σ j).isLt; omega) ha e
    have := (σ j).isLt
    omega

/-- The view of a robot of a block: a robot behind it unless it is on the node `0`, itself, and
a robot ahead unless it is on the node `k - 1`. -/
theorem view_block {n k : ℕ} (hk : k < n) (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (j : Fin k) :
    cnt p (p j - 1) = (if 1 ≤ (σ j).val then 1 else 0) ∧ cnt p (p j) = 1 ∧
      cnt p (p j + 1) = if (σ j).val + 1 < k then 1 else 0 := by
  have hj := (σ j).isLt
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : 1 ≤ (σ j).val
    · have e : p j - 1 = (((σ j).val - 1 : ℕ) : ZMod n) := by
        rw [hσ j, Nat.cast_sub h1]
        simp
      rw [e, cnt_block hk p σ hσ _ (by omega), ite_eq_left (by omega), ite_eq_left h1]
    · have h0 : (σ j).val = 0 := by omega
      have e : p j - 1 = ((n - 1 : ℕ) : ZMod n) := by
        rw [hσ j, h0, Nat.cast_sub (by omega)]
        simp
      rw [e, cnt_block hk p σ hσ _ (by omega), ite_eq_right (by omega), ite_eq_right h1]
  · rw [hσ j, cnt_block hk p σ hσ _ (by omega), ite_eq_left hj]
  · have e : p j + 1 = (((σ j).val + 1 : ℕ) : ZMod n) := by
      rw [hσ j]
      push_cast
      rfl
    rw [e, cnt_block hk p σ hσ _ (by omega)]

/-- A robot of a block that is not on the last node can step ahead: the first robot by stepping
in, the others by the rule of the robots inside. -/
theorem can_right {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (j : Fin k)
    (h : (σ j).val + 1 < k)
    (hin : (σ j).val = 0 → R 1 1 0 = some false ∨ R 0 1 1 = some true)
    (hM : 1 ≤ (σ j).val → R 1 1 1 ≠ none) : ∃ o, rdest R p j o = p j + 1 := by
  obtain ⟨hl, ho, hr⟩ := view_block hk p σ hσ j
  rw [ite_eq_left h] at hr
  by_cases h1 : 1 ≤ (σ j).val
  · rw [ite_eq_left h1] at hl
    cases hR : R 1 1 1 with
    | none => exact absurd hR (hM h1)
    | some b =>
      cases b
      · exact ⟨false, by rw [rdest_false, hr, ho, hl, hR]⟩
      · exact ⟨true, by rw [rdest_true, hr, ho, hl, hR]⟩
  · rw [ite_eq_right h1] at hl
    rcases hin (by omega) with hX | hY
    · exact ⟨false, by rw [rdest_false, hr, ho, hl, hX]⟩
    · exact ⟨true, by rw [rdest_true, hl, ho, hr, hY]⟩

/-- A robot of a block that is not on the first node can step back. -/
theorem can_left {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (j : Fin k)
    (h1 : 1 ≤ (σ j).val)
    (hin : (σ j).val + 1 = k → R 1 1 0 = some false ∨ R 0 1 1 = some true)
    (hM : (σ j).val + 1 < k → R 1 1 1 ≠ none) : ∃ o, rdest R p j o = p j - 1 := by
  obtain ⟨hl, ho, hr⟩ := view_block hk p σ hσ j
  rw [ite_eq_left h1] at hl
  have hj := (σ j).isLt
  by_cases h : (σ j).val + 1 < k
  · rw [ite_eq_left h] at hr
    cases hR : R 1 1 1 with
    | none => exact absurd hR (hM h)
    | some b =>
      cases b
      · exact ⟨true, by rw [rdest_true, hl, ho, hr, hR]⟩
      · exact ⟨false, by rw [rdest_false, hr, ho, hl, hR]⟩
  · rw [ite_eq_right h] at hr
    rcases hin (by omega) with hX | hY
    · exact ⟨true, by rw [rdest_true, hl, ho, hr, hX]⟩
    · exact ⟨false, by rw [rdest_false, hr, ho, hl, hY]⟩

/-- A robot on the first or the last node of a block of at least two robots can stay when
`R 1 1 0 = none` or `R 0 1 1 = none`. -/
theorem can_stay_border {n k : ℕ} (hk : k < n) (h2 : 2 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool)
    (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k)) (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n))
    (j : Fin k) (hb : (σ j).val = 0 ∨ (σ j).val + 1 = k)
    (hstay : R 1 1 0 = none ∨ R 0 1 1 = none) : ∃ o, rdest R p j o = p j := by
  obtain ⟨hl, ho, hr⟩ := view_block hk p σ hσ j
  rcases hb with h0 | hlast
  · rw [ite_eq_right (by omega)] at hl
    rw [ite_eq_left (by omega)] at hr
    rcases hstay with hX | hY
    · exact ⟨false, by rw [rdest_false, hr, ho, hl, hX]⟩
    · exact ⟨true, by rw [rdest_true, hl, ho, hr, hY]⟩
  · rw [ite_eq_left (by omega)] at hl
    rw [ite_eq_right (by omega)] at hr
    rcases hstay with hX | hY
    · exact ⟨true, by rw [rdest_true, hl, ho, hr, hX]⟩
    · exact ⟨false, by rw [rdest_false, hr, ho, hl, hY]⟩

/-- **Two adjacent robots exchange their nodes**: `u` steps ahead onto the node of `v`, `v` steps
back onto the node of `u`, the robots of `E` are activated and stay.  The robots still form one
block, and the positions have changed. -/
theorem swap_round {n k : ℕ} (hn : 1 < n) (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (hB : Block p) (u v : Fin k) (huv : p u + 1 = p v) (ou ov : Bool)
    (hu : rdest R p u ou = p u + 1) (hv : rdest R p v ov = p v - 1)
    (E : Finset (Fin k)) (oe : Fin k → Bool) (hE : ∀ j ∈ E, rdest R p j (oe j) = p j) :
    Block (ringNext R p (insert u (insert v E))
        (fun j => if j = u then ou else if j = v then ov else oe j)) ∧
      ringNext R p (insert u (insert v E))
        (fun j => if j = u then ou else if j = v then ov else oe j) ≠ p := by
  have : Fact (1 < n) := ⟨hn⟩
  have hne : u ≠ v := by
    intro h
    rw [h] at huv
    have h1 : (1 : ZMod n) = 0 := by linear_combination huv
    exact one_ne_zero h1
  have key : ringNext R p (insert u (insert v E))
      (fun j => if j = u then ou else if j = v then ov else oe j) =
      fun j => p (Equiv.swap u v j) := by
    funext j
    rw [ringNext_eq]
    by_cases hju : j = u
    · subst hju
      simp [hu, huv]
    · by_cases hjv : j = v
      · subst hjv
        have e : p j - 1 = p u := by rw [← huv]; ring
        simp [hju, hv, e]
      · rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
        by_cases hjE : j ∈ E
        · simp [hju, hjv, hjE, hE j hjE]
        · simp [hju, hjv, hjE]
  rw [key]
  constructor
  · obtain ⟨σ, hσ⟩ := hB
    exact ⟨(Equiv.swap u v).trans σ, fun j => hσ _⟩
  · intro h
    have h1 := congrFun h u
    simp only [Equiv.swap_apply_left] at h1
    rw [← huv] at h1
    have h2 : (1 : ZMod n) = 0 := by linear_combination h1
    exact one_ne_zero h2

/-- The robot on the node after that of `u` in a block. -/
theorem next_robot {n k : ℕ} (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (u : Fin k) (h : (σ u).val + 1 < k) :
    ∃ v, (σ v).val = (σ u).val + 1 ∧ p u + 1 = p v := by
  refine ⟨σ.symm ⟨(σ u).val + 1, h⟩, by simp, ?_⟩
  rw [hσ u, hσ (σ.symm _)]
  simp

/-- The robot on the node before that of `v` in a block. -/
theorem prev_robot {n k : ℕ} (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ j, p j = (((σ j).val : ℕ) : ZMod n)) (v : Fin k) (h : 1 ≤ (σ v).val) :
    ∃ u, (σ u).val + 1 = (σ v).val ∧ p u + 1 = p v := by
  have hv := (σ v).isLt
  refine ⟨σ.symm ⟨(σ v).val - 1, by omega⟩, by simp; omega, ?_⟩
  rw [hσ v, hσ (σ.symm _)]
  simp only [Equiv.apply_symm_apply]
  have e : (σ v).val = ((σ v).val - 1) + 1 := by omega
  conv_rhs => rw [e]
  push_cast
  rfl

/-- The recurrent class gives the conclusion. -/
theorem defeats_of_recurrent {n k : ℕ} (hk : k < n) (h2 : 2 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool)
    (hC : ∀ p : Fin k → ZMod n, Block p → ∀ i : Fin k,
      ∃ (s : Finset (Fin k)) (o : Fin k → Bool), i ∈ s ∧ Block (ringNext R p s o) ∧
        ringNext R p s o ≠ p) : Defeats n k R := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj : Function.Injective (fun i : Fin k => ((i.val : ℕ) : ZMod n)) := by
    intro i j h
    exact Fin.ext (natCast_inj_of_lt (n := n) (by have := i.isLt; omega)
      (by have := j.isLt; omega) h)
  have h0 : Block (fun i : Fin k => ((i.val : ℕ) : ZMod n)) := ⟨Equiv.refl _, fun _ => rfl⟩
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hchange⟩ :=
    exists_fair_run (ringNext (n := n) (k := k) R) Block
      (fun p hp i => by
        obtain ⟨s, o, his, hB, hne⟩ := hC p hp i
        exact ⟨[], (s, o), [], by simpa [exec] using hB, ⟨(s, o), by simp, his⟩,
          by simpa [exec] using hne⟩)
      (fun i : Fin k => ((i.val : ℕ) : ZMod n)) [] (by simpa [exec] using h0)
  refine ⟨_, hinj, pos, act, orient, hp0, hstep, hfair, ?_⟩
  rintro ⟨-, T, hT⟩
  obtain ⟨t, ht, hne⟩ := hchange T
  exact hne (by rw [hT (t + 1) (by omega), hT t ht])

/-- **One block that stays or swaps**: the scheduler defeats the rule. -/
theorem dense_swap (n k : ℕ) (hk : k < n) (h2 : 2 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool)
    (h : ((R 1 1 0 = none ∨ R 0 1 1 = none) ∧ (k = 2 ∨ R 1 1 1 = none)) ∨
      ((R 1 1 0 = some false ∨ R 0 1 1 = some true) ∧ (R 1 1 1 ≠ none ∨ k = 2)) ∨
      (R 1 1 0 = none ∧ R 0 1 1 = none ∧ R 1 1 1 ≠ none ∧ 4 ≤ k)) : Defeats n k R := by
  have hn : 1 < n := by omega
  rcases h with ⟨hstay, hM⟩ | ⟨hin, hM⟩ | ⟨hX, hY, hM, h4⟩
  · -- nothing ever moves; the node `k` is never visited
    let p₀ : Fin k → ZMod n := fun i => ((i.val : ℕ) : ZMod n)
    have hσ : ∀ j, p₀ j = ((((Equiv.refl (Fin k)) j).val : ℕ) : ZMod n) := fun _ => rfl
    have hall : ∀ j : Fin k, ∃ o, rdest R p₀ j o = p₀ j := by
      intro j
      by_cases hb : j.val = 0 ∨ j.val + 1 = k
      · exact can_stay_border hk h2 R p₀ (Equiv.refl _) hσ j hb hstay
      · have hMn : R 1 1 1 = none := by
          rcases hM with hk2 | hMn
          · have := j.isLt
            omega
          · exact hMn
        obtain ⟨hl, ho, hr⟩ := view_block hk p₀ (Equiv.refl _) hσ j
        have hj := j.isLt
        rw [ite_eq_left (by simp; omega)] at hl
        rw [ite_eq_left (by simp; omega)] at hr
        exact ⟨true, by rw [rdest_true, hl, ho, hr, hMn]⟩
    choose o ho using hall
    have hinj : Function.Injective p₀ := by
      intro i j h
      exact Fin.ext (natCast_inj_of_lt (n := n) (by have := i.isLt; omega)
        (by have := j.isLt; omega) h)
    refine ⟨p₀, hinj, fun _ => p₀, fun _ => Finset.univ, fun _ => o, rfl, ?_, ?_, ?_⟩
    · intro t
      funext j
      rw [ringNext_eq, ite_eq_left (Finset.mem_univ j), ho j]
    · intro i t
      exact ⟨t, le_refl t, Finset.mem_univ i⟩
    · rintro ⟨hvis, -⟩
      obtain ⟨t, i, hti⟩ := hvis ((k : ℕ) : ZMod n)
      have := natCast_inj_of_lt (n := n) (by have := i.isLt; omega) hk hti
      have := i.isLt
      omega
  · -- two adjacent robots exchange their nodes
    apply defeats_of_recurrent hk h2 R
    intro p hB i
    obtain ⟨σ, hσ⟩ := id hB
    have hMk : ∀ j : Fin k, 1 ≤ (σ j).val → (σ j).val + 1 < k → R 1 1 1 ≠ none := by
      intro j h1 hlt
      rcases hM with hM | hk2
      · exact hM
      · omega
    have hi := (σ i).isLt
    by_cases hlt : (σ i).val + 1 < k
    · obtain ⟨v, hv, huv⟩ := next_robot p σ hσ i hlt
      obtain ⟨ou, hu⟩ := can_right hk R p σ hσ i hlt (fun _ => hin) (fun h1 => hMk i h1 hlt)
      obtain ⟨ov, hv'⟩ := can_left hk R p σ hσ v (by omega) (fun _ => hin)
        (fun hlt' => hMk v (by omega) hlt')
      obtain ⟨hB', hne⟩ := swap_round hn R p hB i v huv ou ov hu hv' ∅ (fun _ => true)
        (by simp)
      exact ⟨_, _, by simp, hB', hne⟩
    · obtain ⟨u, hu, huv⟩ := prev_robot p σ hσ i (by omega)
      obtain ⟨ou, hu'⟩ := can_right hk R p σ hσ u (by omega) (fun _ => hin)
        (fun h1 => hMk u h1 (by omega))
      obtain ⟨ov, hv'⟩ := can_left hk R p σ hσ i (by omega) (fun _ => hin)
        (fun hlt' => absurd hlt' hlt)
      obtain ⟨hB', hne⟩ := swap_round hn R p hB u i huv ou ov hu' hv' ∅ (fun _ => true)
        (by simp)
      exact ⟨_, _, by simp, hB', hne⟩
  · -- two adjacent robots inside the block exchange their nodes; the border robots stay
    apply defeats_of_recurrent hk h2 R
    intro p hB i
    obtain ⟨σ, hσ⟩ := id hB
    have hi := (σ i).isLt
    have noin : ∀ j : Fin k, (σ j).val = 0 → R 1 1 0 = some false ∨ R 0 1 1 = some true → False := by
      intro j _ h
      rcases h with h | h
      · rw [hX] at h; cases h
      · rw [hY] at h; cases h
    by_cases hb : (σ i).val = 0 ∨ (σ i).val + 1 = k
    · -- a border robot: it stays while the robots on the nodes 1 and 2 swap
      obtain ⟨oi, hoi⟩ := can_stay_border hk h2 R p σ hσ i hb (Or.inl hX)
      let u : Fin k := σ.symm ⟨1, by omega⟩
      have hu1 : (σ u).val = 1 := by simp [u]
      obtain ⟨v, hv, huv⟩ := next_robot p σ hσ u (by omega)
      obtain ⟨ou, hu⟩ := can_right hk R p σ hσ u (by omega) (fun h0 => by omega) (fun _ => hM)
      obtain ⟨ov, hv'⟩ := can_left hk R p σ hσ v (by omega) (fun hl => by omega) (fun _ => hM)
      obtain ⟨hB', hne⟩ := swap_round hn R p hB u v huv ou ov hu hv' {i} (fun _ => oi)
        (by simpa using hoi)
      exact ⟨_, _, by simp, hB', hne⟩
    · by_cases hlt : (σ i).val + 2 < k
      · obtain ⟨v, hv, huv⟩ := next_robot p σ hσ i (by omega)
        obtain ⟨ou, hu⟩ := can_right hk R p σ hσ i (by omega) (fun h0 => by omega) (fun _ => hM)
        obtain ⟨ov, hv'⟩ := can_left hk R p σ hσ v (by omega) (fun hl => by omega) (fun _ => hM)
        obtain ⟨hB', hne⟩ := swap_round hn R p hB i v huv ou ov hu hv' ∅ (fun _ => true)
          (by simp)
        exact ⟨_, _, by simp, hB', hne⟩
      · obtain ⟨u, hu, huv⟩ := prev_robot p σ hσ i (by omega)
        obtain ⟨ou, hu'⟩ := can_right hk R p σ hσ u (by omega) (fun h0 => by omega) (fun _ => hM)
        obtain ⟨ov, hv'⟩ := can_left hk R p σ hσ i (by omega) (fun hl => by omega) (fun _ => hM)
        obtain ⟨hB', hne⟩ := swap_round hn R p hB u i huv ou ov hu' hv' ∅ (fun _ => true)
          (by simp)
        exact ⟨_, _, by simp, hB', hne⟩

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
