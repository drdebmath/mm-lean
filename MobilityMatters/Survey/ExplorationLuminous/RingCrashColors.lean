module

public import MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1

@[expose] public section

/-!
# [Ooshita2025Colors] Algorithms 1 and 2 at `f = 1`, on the paper's model with crashes (12 Nov 2026)

The variant `ring-fsync-perpetual-crash` (`Assemble/LuminousRingCrash.lean`; FSYNC, `φ = 1`, no
chirality, the light the only memory, a designated start, at most one crash, also between
*Compute* and *Move*).

* **Algorithm 2** (`4f + 2 = 6` robots, colours `F`, `B`): three `F` robots on a node, three `B`
  robots on its neighbour; an `F` robot moves away from a neighbour with at least `f + 1 = 2`
  `B` robots, a `B` robot moves toward a neighbour with at least two `F` robots.
* **Algorithm 1** (`6f + 3 = 9` robots, one colour): six robots on a node, three on its
  neighbour; a robot on a node with at least `3f + 2 = 5` robots moves away from a neighbour with
  at least two (rule H), a robot on a node with at most four moves toward a neighbour with at
  least five (rule L).

No rule changes a colour, so a crash between *Compute* and *Move* is a crash before it.  The
towers keep their sizes up to the one crashed robot, which is alone wherever it is: so every
correct robot keeps walking with its tower (`Good2`, `Good1`, the step lemmas), and a correct robot of the
leading tower visits every node again.

**Simulated first** (`search/crash-perpetual-f1/colors25.py`): every ring `2 ≤ n ≤ 30`, every
crash, every choice of direction; no failure (the source assumes `n ≥ 3`, the model's range).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingCrashColors

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing MobilityMatters.Assemble.LuminousRingCrash
open MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1 (at' at_at at_eq_at at_sub_one
  at_add_one exists_hit)

/-! ## A. Moves named by the two sides -/

/-- The movement toward the sides where a condition holds (either way when both do). -/
def dirOf : Bool → Bool → Move
  | true, true => .either
  | true, false => .left
  | false, true => .right
  | false, false => .stay

theorem mirror_dirOf (a b : Bool) : (dirOf a b).mirror = dirOf b a := by
  cases a <;> cases b <;> rfl

/-! ## B. Counting robots on a node -/

section count

variable {n : ℕ} {Col : Type} [DecidableEq Col] {k : ℕ}

theorem count_occ (c : Config (ZMod n) Col k) (p : ZMod n) (x : Col) :
    Multiset.count x (occ c p) = (Finset.univ.filter fun i => (c i).1 = p ∧ (c i).2 = x).card := by
  unfold occ
  rw [Multiset.count_sum', Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (c i).1 = p
  · by_cases h2 : (c i).2 = x
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

/-- Only robot `j` can hold colour `x` on `p`: at most one. -/
theorem count_le_one (c : Config (ZMod n) Col k) (p : ZMod n) (x : Col) (j : Fin k)
    (h : ∀ i, i ≠ j → (c i).2 = x → (c i).1 ≠ p) : Multiset.count x (occ c p) ≤ 1 := by
  rw [count_occ]
  calc _ ≤ ({j} : Finset (Fin k)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_singleton]
        by_contra hij
        exact h i hij hi.2.2 hi.2.1
    _ = 1 := Finset.card_singleton _

/-- Two robots of colour `x` on `p`. -/
theorem two_le_count (c : Config (ZMod n) Col k) (p : ZMod n) (x : Col) (a b : Fin k)
    (hab : a ≠ b) (ha : c a = (p, x)) (hb : c b = (p, x)) : 2 ≤ Multiset.count x (occ c p) := by
  rw [count_occ]
  calc 2 = ({a, b} : Finset (Fin k)).card := (Finset.card_pair hab).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      rcases hi with rfl | rfl
      · exact ⟨Finset.mem_univ _, by rw [ha], by rw [ha]⟩
      · exact ⟨Finset.mem_univ _, by rw [hb], by rw [hb]⟩

/-- Robots of a set `S`, all with colour `x` on `p`. -/
theorem card_le_count (c : Config (ZMod n) Col k) (p : ZMod n) (x : Col) (S : Finset (Fin k))
    (h : ∀ i ∈ S, (c i).1 = p ∧ (c i).2 = x) : S.card ≤ Multiset.count x (occ c p) := by
  rw [count_occ]
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩

/-- Only robots of a set `S` hold colour `x` on `p`. -/
theorem count_le_card (c : Config (ZMod n) Col k) (p : ZMod n) (x : Col) (S : Finset (Fin k))
    (h : ∀ i, (c i).1 = p → (c i).2 = x → i ∈ S) : Multiset.count x (occ c p) ≤ S.card := by
  rw [count_occ]
  exact Finset.card_le_card fun i hi =>
    h i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2

end count

/-! ## C. Algorithm 2: six robots, two colours -/

section alg2

/-- The colours `F` (`0`) and `B` (`1`). -/
abbrev C2 := Fin 2

/-- **Algorithm 2 at `f = 1`**: rule F (move away from a neighbour with two `B`) and rule B (move
toward a neighbour with two `F`). -/
def rule2F (v : View C2) : C2 × Move :=
  if v.colour = 0 then
    (0, (dirOf (decide (2 ≤ v.left.count 1)) (decide (2 ≤ v.right.count 1))).mirror)
  else (1, dirOf (decide (2 ≤ v.left.count 0)) (decide (2 ≤ v.right.count 0)))

def rule2 : Algo C2 := fun v => some (rule2F v)

theorem rule2_well : WellDefined rule2 := by
  intro v
  simp only [rule2, Option.map_some, mirrorAct, rule2F, View.rev]
  by_cases h : v.colour = 0 <;> simp [h, mirror_dirOf] <;> congr

/-- The robots `0, 1, 2` are `F`, the robots `3, 4, 5` are `B`. -/
def col2 (i : Fin 6) : C2 := if i.val < 3 then 0 else 1

/-- Where robot `i` walks when the `F` tower is on `y`: its tower. -/
def home2 {n : ℕ} (y : ZMod n) (i : Fin 6) : ZMod n := if i.val < 3 then y else at' y 1

/-- **A good configuration**: every robot but `j` stands on its tower, with its colour; `j` has
its colour and stands anywhere. -/
def Good2 {n : ℕ} (c : Config (ZMod n) C2 6) (y : ZMod n) (j : Fin 6) : Prop :=
  (∀ i, i ≠ j → c i = (home2 y i, col2 i)) ∧ (c j).2 = col2 j

variable {n : ℕ} (hn : 3 ≤ n)
include hn

theorem ne_up (y : ZMod n) : y ≠ at' y 1 := by
  intro h
  have : at' y 0 = at' y 1 := by rw [← h]; simp [at']
  rw [at_eq_at (by omega)] at this; omega

theorem down_ne_up (y : ZMod n) : at' y (-1) ≠ at' y 1 := by
  rw [Ne, at_eq_at (by omega)]; omega

theorem upup_ne (y : ZMod n) : at' y 2 ≠ y := by
  intro h
  have : at' y 2 = at' y 0 := by rw [h]; simp [at']
  rw [at_eq_at (by omega)] at this; omega

omit hn in
/-- Two robots of each colour other than `j`, on the towers. -/
theorem good2_counts {c : Config (ZMod n) C2 6} {y : ZMod n} {j : Fin 6} (hg : Good2 c y j) :
    2 ≤ (occ c y).count 0 ∧ 2 ≤ (occ c (at' y 1)).count 1 ∧
      (∀ q, q ≠ y → (occ c q).count 0 ≤ 1) ∧ (∀ q, q ≠ at' y 1 → (occ c q).count 1 ≤ 1) := by
  obtain ⟨hi, hj⟩ := hg
  have hF : ∃ a b : Fin 6, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ a.val < 3 ∧ b.val < 3 := by
    fin_cases j
    exacts [⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩,
      ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩]
  have hB : ∃ a b : Fin 6, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ 3 ≤ a.val ∧ 3 ≤ b.val := by
    fin_cases j
    exacts [⟨3, 4, by decide⟩, ⟨3, 4, by decide⟩, ⟨3, 4, by decide⟩, ⟨4, 5, by decide⟩,
      ⟨3, 5, by decide⟩, ⟨3, 4, by decide⟩]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab, ha, hb, ha3, hb3⟩ := hF
    refine two_le_count c y 0 a b hab ?_ ?_
    · rw [hi a ha]; simp [home2, col2, ha3]
    · rw [hi b hb]; simp [home2, col2, hb3]
  · obtain ⟨a, b, hab, ha, hb, ha3, hb3⟩ := hB
    refine two_le_count c (at' y 1) 1 a b hab ?_ ?_
    · rw [hi a ha]; simp [home2, col2, show ¬ a.val < 3 by omega]
    · rw [hi b hb]; simp [home2, col2, show ¬ b.val < 3 by omega]
  · intro q hq
    refine count_le_one c q 0 j fun i hij hc => ?_
    rw [hi i hij] at hc ⊢
    simp only [home2, col2] at hc ⊢
    split_ifs at hc ⊢ with h3
    · exact Ne.symm hq
    · exact absurd hc (by decide)
  · intro q hq
    refine count_le_one c q 1 j fun i hij hc => ?_
    rw [hi i hij] at hc ⊢
    simp only [home2, col2] at hc ⊢
    split_ifs at hc ⊢ with h3
    · exact absurd hc (by decide)
    · exact Ne.symm hq

/-- **One round of a robot on its tower**: the towers walk one node down. -/
theorem good2_step {c : Config (ZMod n) C2 6} {y : ZMod n} {j : Fin 6} (hg : Good2 c y j)
    (i : Fin 6) (hpos : c i = (home2 y i, col2 i)) (s : ℤ) :
    newPos rule2 c i s = (home2 (at' y (-1)) i, col2 i) := by
  obtain ⟨hF2, hB2, hF1, hB1⟩ := good2_counts hg
  show (target (c i).1 .fwd s (rule2F (view c i .fwd)).2, (rule2F (view c i .fwd)).1) = _
  simp only [view, leftNode, rightNode, rule2F, hpos]
  by_cases h3 : i.val < 3
  · have hc : col2 i = 0 := by simp [col2, h3]
    have hh : home2 y i = y := by simp [home2, h3]
    rw [hc, hh, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hl : ¬ 2 ≤ (occ c (y - 1)).count 1 := by
      have := hB1 (y - 1) (by rw [show y - 1 = at' y (-1) by simp [at', sub_eq_add_neg]]; exact down_ne_up hn y)
      omega
    have hr : 2 ≤ (occ c (y + 1)).count 1 := by
      rw [show y + 1 = at' y 1 by simp [at']]; exact hB2
    simp only [hl, hr, decide_false, decide_true, dirOf, Move.mirror, target, home2, h3, ↓reduceIte,
      leftNode]
    simp [at', sub_eq_add_neg]
  · have hc : col2 i = 1 := by simp [col2, h3]
    have hh : home2 y i = at' y 1 := by simp [home2, h3]
    rw [hc, hh, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    have hl : 2 ≤ (occ c (at' y 1 - 1)).count 0 := by
      rw [show at' y 1 - 1 = y by simp [at']]; exact hF2
    have hr : ¬ 2 ≤ (occ c (at' y 1 + 1)).count 0 := by
      have := hF1 (at' y 1 + 1) (by rw [at_add_one]; exact upup_ne hn y)
      omega
    simp only [hl, hr, decide_false, decide_true, dirOf, target, home2, h3, ↓reduceIte, leftNode]
    rw [at_sub_one, at_at]; norm_num

omit hn in
/-- No rule of Algorithm 2 changes a colour. -/
theorem newPos2_col (c : Config (ZMod n) C2 6) (i : Fin 6) (s : ℤ) :
    (newPos rule2 c i s).2 = (c i).2 := by
  show (rule2F (view c i .fwd)).1 = _
  simp only [rule2F, view]
  by_cases h : (c i).2 = 0
  · simp [h]
  · simp [Fin.eq_one_of_ne_zero _ h]

end alg2

/-! ## D. Executions with at most one crash, for any rule -/

section exec

variable {n : ℕ} {Col : Type} {k : ℕ} {A : Algo Col} {c₀ : Config (ZMod n) Col k}
  (e : CrashExec (G := ZMod n) A c₀ 1)

theorem step_live' {t : ℕ} {i : Fin k} (h : i ∉ e.crashed ∨ t < e.crashAt i) :
    e.conf (t + 1) i = newPos A (e.conf t) i (e.dir t i) := by
  have h1 : ¬ (i ∈ e.crashed ∧ e.crashAt i < t) := by
    rintro ⟨hm, hlt⟩; rcases h with h | h; exacts [h hm, by omega]
  have h2 : ¬ (i ∈ e.crashed ∧ e.crashAt i = t) := by
    rintro ⟨hm, heq⟩; rcases h with h | h; exacts [h hm, by omega]
  rw [e.step, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Whatever happens to a robot in a round, its colour is that of its rule or its own. -/
theorem step_cases' (t : ℕ) (i : Fin k) :
    (e.conf (t + 1) i).2 = (e.conf t i).2 ∨
      (e.conf (t + 1) i).2 = (newPos A (e.conf t) i (e.dir t i)).2 := by
  rw [e.step]
  split_ifs <;> simp

/-- At most one robot crashes: all crashed robots are one robot `j`. -/
theorem crashed_sub (hk : 0 < k) : ∃ j : Fin k, ∀ i ∈ e.crashed, i = j := by
  rcases Finset.eq_empty_or_nonempty e.crashed with h | ⟨c, hc⟩
  · exact ⟨⟨0, hk⟩, fun i hi => by rw [h] at hi; simp at hi⟩
  · exact ⟨c, fun i hi => Finset.card_le_one.1 e.budget i hi c hc⟩

end exec

/-! ## E. Algorithm 2 explores every ring -/

/-- **Algorithm 2 at `f = 1`** as an algorithm of the model: six robots, two colours; three `F`
robots on node `0`, three `B` robots on node `1`. -/
abbrev alg2 : RingAlgo where
  colours := 2
  robots := 6
  robots_pos := by norm_num
  rule := rule2
  well := rule2_well
  start n := fun i => (home2 (0 : ZMod n) i, col2 i)

section alg2exec

variable {n : ℕ} (hn : 3 ≤ n) (e : CrashExec (G := ZMod n) alg2.rule (alg2.start n) 1)
include hn

/-- The `F` tower at time `t`. -/
def y2 (n : ℕ) (t : ℕ) : ZMod n := at' 0 (-(t : ℤ))

omit hn in
theorem y2_succ (t : ℕ) : y2 n (t + 1) = at' (y2 n t) (-1) := by
  unfold y2; rw [at_at]; congr 1; push_cast; ring

/-- **The invariant**: every robot keeps its colour, and a robot that has not crashed walks with
its tower. -/
theorem inv2 (t : ℕ) : (∀ i, (e.conf t i).2 = col2 i) ∧
    ∀ i, (i ∉ e.crashed ∨ t ≤ e.crashAt i) → e.conf t i = (home2 (y2 n t) i, col2 i) := by
  obtain ⟨j, hj⟩ := crashed_sub e (by norm_num)
  induction t with
  | zero =>
    refine ⟨fun i => by rw [e.start], fun i _ => by rw [e.start]; simp [y2, at']⟩
  | succ t ih =>
    obtain ⟨hcol, hpos⟩ := ih
    have hg : Good2 (e.conf t) (y2 n t) j :=
      ⟨fun i hij => hpos i (Or.inl fun hm => hij (hj i hm)), hcol j⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases step_cases' e t i with h | h
      · rw [h, hcol]
      · rw [h, newPos2_col, hcol]
    · have hl : i ∉ e.crashed ∨ t < e.crashAt i := by
        rcases hi with h | h; exacts [Or.inl h, Or.inr (by omega)]
      rw [step_live' e hl, good2_step hn hg i (hpos i (by rcases hl with h | h; exacts [Or.inl h, Or.inr (by omega)])),
        y2_succ]

/-- **Algorithm 2 explores every ring perpetually when at most one robot crashes.** -/
theorem explores2 : ExploresPerpetuallyLive e := by
  have : NeZero n := ⟨by omega⟩
  intro x t
  obtain ⟨j, hj⟩ := crashed_sub e (by norm_num)
  -- an `F` robot other than `j`
  obtain ⟨r, hr3, hrj⟩ : ∃ r : Fin 6, r.val < 3 ∧ r ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨0, by decide, Ne.symm h⟩
  have hrc : r ∉ e.crashed := fun hm => hrj (hj r hm)
  obtain ⟨k, hk, hx⟩ := exists_hit (0 : ZMod n) x (-1) (Or.inr rfl) t
  refine ⟨k, hk, r, Or.inl hrc, ?_⟩
  rw [(inv2 hn e k).2 r (Or.inl hrc)]
  simp only [home2, hr3, ↓reduceIte, y2]
  rw [← hx]; congr 1; ring

end alg2exec

theorem alg2_solves {n : ℕ} (hn : 3 ≤ n) : SolvesPerpCrash 1 alg2 n := fun e => explores2 hn e

/-! ## F. The rows -/

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1 (ring6)

/-- **[Ooshita2025Colors] Algorithm 2 (`4f + 2` robots, two colours) at `f = 1`, as generated**:
at most six robots and two colours explore every ring perpetually when at most one robot
crashes. -/
theorem Ooshita2025Colors_ring_fsync_perpetual_crash_2 :
    Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_2
      Models.model_ring_fsync_perpetual_crash
      Models.model_ring_fsync_perpetual_crash_assumptions :=
  ⟨alg2, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => alg2_solves w.2⟩

/-! ## G. Algorithm 1: nine robots, one colour -/

section alg1

/-- The one colour `X`. -/
abbrev C1 := Fin 1

/-- **Algorithm 1 at `f = 1`**: on a node with at least five robots, move away from a neighbour
with at least two (rule H); on a node with at most four, move toward a neighbour with at least
five (rule L). -/
def rule1F (v : View C1) : C1 × Move :=
  if 5 ≤ v.own.count 0 then
    (0, (dirOf (decide (2 ≤ v.left.count 0)) (decide (2 ≤ v.right.count 0))).mirror)
  else (0, dirOf (decide (5 ≤ v.left.count 0)) (decide (5 ≤ v.right.count 0)))

def rule1 : Algo C1 := fun v => some (rule1F v)

theorem rule1_well : WellDefined rule1 := by
  intro v
  simp only [rule1, Option.map_some, mirrorAct, rule1F, View.rev]
  by_cases h : 5 ≤ v.own.count 0 <;> simp [h, mirror_dirOf] <;> congr

/-- The robots `0, …, 5` form the high tower, the robots `6, 7, 8` the low tower. -/
def home1 {n : ℕ} (y : ZMod n) (i : Fin 9) : ZMod n := if i.val < 6 then y else at' y 1

/-- Every robot but `j` stands on its tower. -/
def Good1 {n : ℕ} (c : Config (ZMod n) C1 9) (y : ZMod n) (j : Fin 9) : Prop :=
  ∀ i, i ≠ j → (c i).1 = home1 y i

theorem col1 {n : ℕ} (c : Config (ZMod n) C1 9) (i : Fin 9) : (c i).2 = 0 := Subsingleton.elim _ _

variable {n : ℕ} (hn : 3 ≤ n)
include hn

theorem down_ne (y : ZMod n) : at' y (-1) ≠ y := by
  intro h
  have : at' y (-1) = at' y 0 := by rw [h]; simp [at']
  rw [at_eq_at (by omega)] at this; omega

theorem upup_ne_up (y : ZMod n) : at' y 2 ≠ at' y 1 := by
  rw [Ne, at_eq_at (by omega)]; omega

/-- The sizes of the towers, up to the one robot `j`. -/
theorem good1_counts {c : Config (ZMod n) C1 9} {y : ZMod n} {j : Fin 9} (hg : Good1 c y j) :
    5 ≤ (occ c y).count 0 ∧ 2 ≤ (occ c (at' y 1)).count 0 ∧ (occ c (at' y 1)).count 0 ≤ 4 ∧
      (∀ q, q ≠ y → q ≠ at' y 1 → (occ c q).count 0 ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 5 ≤ ((Finset.univ.filter fun i : Fin 9 => i.val < 6).erase j).card := by
          clear hg; revert j; decide
      _ ≤ _ := card_le_count c y 0 _ fun i hi => by
          rw [Finset.mem_erase, Finset.mem_filter] at hi
          exact ⟨by rw [hg i hi.1]; simp [home1, hi.2.2], col1 c i⟩
  · calc 2 ≤ ((Finset.univ.filter fun i : Fin 9 => 6 ≤ i.val).erase j).card := by
          clear hg; revert j; decide
      _ ≤ _ := card_le_count c (at' y 1) 0 _ fun i hi => by
          rw [Finset.mem_erase, Finset.mem_filter] at hi
          exact ⟨by rw [hg i hi.1]; simp [home1, show ¬ i.val < 6 by omega], col1 c i⟩
  · calc _ ≤ (insert j (Finset.univ.filter fun i : Fin 9 => 6 ≤ i.val)).card :=
          count_le_card c (at' y 1) 0 _ fun i hp _ => by
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hij : i = j
            · exact Or.inl hij
            · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
              rw [hg i hij] at hp
              by_contra h6
              simp only [home1, show i.val < 6 by omega, ↓reduceIte] at hp
              exact ne_up hn y hp
      _ ≤ 4 := by clear hg; revert j; decide
  · intro q hq1 hq2
    calc _ ≤ ({j} : Finset (Fin 9)).card :=
          count_le_card c q 0 _ fun i hp _ => by
            rw [Finset.mem_singleton]
            by_contra hij
            rw [hg i hij] at hp
            simp only [home1] at hp
            split_ifs at hp
            exacts [hq1 hp.symm, hq2 hp.symm]
      _ = 1 := Finset.card_singleton _

/-- **One round of a robot on its tower**: the towers walk one node down. -/
theorem good1_step {c : Config (ZMod n) C1 9} {y : ZMod n} {j : Fin 9} (hg : Good1 c y j)
    (i : Fin 9) (hpos : (c i).1 = home1 y i) (s : ℤ) :
    newPos rule1 c i s = (home1 (at' y (-1)) i, 0) := by
  obtain ⟨hH, hL2, hL4, hO⟩ := good1_counts hn hg
  show (target (c i).1 .fwd s (rule1F (view c i .fwd)).2, (rule1F (view c i .fwd)).1) = _
  simp only [view, leftNode, rightNode, rule1F, hpos]
  by_cases h6 : i.val < 6
  · have hh : home1 y i = y := by simp [home1, h6]
    rw [hh, ite_eq_left_of_eq_true _ _ (eq_true hH)]
    have hl : ¬ 2 ≤ (occ c (y - 1)).count 0 := by
      have hy : y - 1 = at' y (-1) := by simp [at', sub_eq_add_neg]
      have := hO (y - 1) (by rw [hy]; exact down_ne hn y) (by rw [hy]; exact down_ne_up hn y)
      omega
    have hr : 2 ≤ (occ c (y + 1)).count 0 := by
      rw [show y + 1 = at' y 1 by simp [at']]; exact hL2
    simp only [hl, hr, decide_false, decide_true, dirOf, Move.mirror, target, home1, h6,
      ↓reduceIte, leftNode]
    simp [at', sub_eq_add_neg]
  · have hh : home1 y i = at' y 1 := by simp [home1, h6]
    rw [hh, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have hl : 5 ≤ (occ c (at' y 1 - 1)).count 0 := by
      rw [show at' y 1 - 1 = y by simp [at']]; exact hH
    have hr : ¬ 5 ≤ (occ c (at' y 1 + 1)).count 0 := by
      have := hO (at' y 1 + 1) (by rw [at_add_one]; exact upup_ne hn y)
        (by rw [at_add_one]; exact upup_ne_up hn y)
      omega
    simp only [hl, hr, decide_false, decide_true, dirOf, target, home1, h6, ↓reduceIte, leftNode]
    rw [at_sub_one, at_at]; norm_num

end alg1

/-- **Algorithm 1 at `f = 1`** as an algorithm of the model: nine robots, one colour; six robots
on node `0`, three on node `1`. -/
abbrev alg1 : RingAlgo where
  colours := 1
  robots := 9
  robots_pos := by norm_num
  rule := rule1
  well := rule1_well
  start n := fun i => (home1 (0 : ZMod n) i, 0)

section alg1exec

variable {n : ℕ} (hn : 3 ≤ n) (e : CrashExec (G := ZMod n) alg1.rule (alg1.start n) 1)
include hn

/-- **The invariant**: a robot that has not crashed walks with its tower. -/
theorem inv1 (t : ℕ) :
    ∀ i, (i ∉ e.crashed ∨ t ≤ e.crashAt i) → (e.conf t i).1 = home1 (y2 n t) i := by
  obtain ⟨j, hj⟩ := crashed_sub e (by norm_num)
  induction t with
  | zero => intro i _; rw [e.start]; simp [y2, at']
  | succ t ih =>
    have hg : Good1 (e.conf t) (y2 n t) j := fun i hij => ih i (Or.inl fun hm => hij (hj i hm))
    intro i hi
    have hl : i ∉ e.crashed ∨ t < e.crashAt i := by
      rcases hi with h | h; exacts [Or.inl h, Or.inr (by omega)]
    rw [step_live' e hl, good1_step hn hg i (ih i (by
      rcases hl with h | h; exacts [Or.inl h, Or.inr (by omega)])), y2_succ]

/-- **Algorithm 1 explores every ring perpetually when at most one robot crashes.** -/
theorem explores1 : ExploresPerpetuallyLive e := by
  have : NeZero n := ⟨by omega⟩
  intro x t
  obtain ⟨j, hj⟩ := crashed_sub e (by norm_num)
  obtain ⟨r, hr6, hrj⟩ : ∃ r : Fin 9, r.val < 6 ∧ r ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨0, by decide, Ne.symm h⟩
  have hrc : r ∉ e.crashed := fun hm => hrj (hj r hm)
  obtain ⟨k, hk, hx⟩ := exists_hit (0 : ZMod n) x (-1) (Or.inr rfl) t
  refine ⟨k, hk, r, Or.inl hrc, ?_⟩
  rw [inv1 hn e k r (Or.inl hrc)]
  simp only [home1, hr6, ↓reduceIte, y2]
  rw [← hx]; congr 1; ring

end alg1exec

theorem alg1_solves {n : ℕ} (hn : 3 ≤ n) : SolvesPerpCrash 1 alg1 n := fun e => explores1 hn e

/-- **[Ooshita2025Colors] Algorithm 1 (`6f + 3` robots, one colour) at `f = 1`, as generated**:
at most nine robots and one colour explore every ring perpetually when at most one robot
crashes. -/
theorem Ooshita2025Colors_ring_fsync_perpetual_crash_1 :
    Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1
      Models.model_ring_fsync_perpetual_crash
      Models.model_ring_fsync_perpetual_crash_assumptions :=
  ⟨alg1, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => alg1_solves w.2⟩

end MobilityMatters.Survey.ExplorationLuminous.RingCrashColors
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashColors.Ooshita2025Colors_ring_fsync_perpetual_crash_2
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashColors.Ooshita2025Colors_ring_fsync_perpetual_crash_1
