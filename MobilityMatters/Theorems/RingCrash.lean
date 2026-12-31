module

public import MobilityMatters.Theorems.RingOblivious

@[expose] public section

/-!
# `f + 2` oblivious robots cannot explore a ring perpetually with up to `f` crashes

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model,
bridged.  `Survey/ExplorationLuminous/RingCrashBridge.lean` carries
`exists_execution_missing_node` to the paper's crash model (`crash_three_robots_need_two_colours`)
and bounds the open question `exploration-luminous/ring-fsync-perpetual-crash/open/…`
(`open_ring_fsync_perpetual_crash_exploration_luminous_0`) by `2 ≤ c ≤ 5` (`crash_open_bounds`);
the question stays open.  Also used by the library's own obligation models
`Formalization/ObligationsRing.lean` and `Formalization/Proved.lean`.  Reachable (root import).

This file formalises the theorem of `proof/crash-colours.md` ("Crash-tolerant ring exploration:
f + 2 robots need two colours"), for every `f ≥ 0`.

**Theorem** (`no_perpetual_exploration`, `exists_execution_missing_node`). For every `f ≥ 0`
and every ring of `n ≥ 10 (f + 2)` nodes, whatever the algorithm and the starting configuration
of `f + 2` oblivious robots (one colour, visibility one, strong multiplicity detection, no
chirality, towers allowed), there are a set of at most `f` crashed robots and an FSYNC execution
in which some node is never visited. So the robots do not explore the ring perpetually, and with
`f + 2` robots at least two colours are necessary.

## The model

It extends the model of `RingOblivious.lean` (whose `Act` and `Algo` it reuses) to `f + 2`
robots, FSYNC and crashes.
* The ring has `n` nodes, `ZMod n`; a configuration places the `f + 2` robots, `Fin (f + 2)`,
  on nodes, several robots possibly on one node.
* A robot sees the number of robots (crashed ones included) on its node and on its two
  neighbours. An algorithm `A o f s` decides from the numbers on its node, on the neighbour it
  calls "first" and on the one it calls "second": stay, or move to the first or second
  neighbour. The ring has no common orientation, so which neighbour is "first" (`d = 1` or
  `d = -1`) is chosen by the adversary, for each robot and each round.
* FSYNC with crashes (`Step`, `Execution`): in every round every correct robot looks and moves;
  the crashed robots, a set `C` fixed at time 0, never move. The adversary chooses only `C`
  (of size at most `f`) and the orientations. The algorithm may depend on `n` and `f`, and the
  starting configuration is arbitrary: both are quantified before the adversary plays.
* Two simplifications only make the theorem stronger: the adversary crashes robots only at
  time 0 (a model in which robots may also crash later gives the adversary more executions), and
  a node counts as visited when any robot, even a crashed one, is on it (`ExploresPerpetually`).

## How the proof is organised

* `exists_empty_arc`: some nine consecutive nodes `a + 1, …, a + 9` hold no robot at time 0
  (pigeonhole). This arc plays the role of `I`; `pos a x` is the offset of `x` in it (`0`
  outside) and `depth a x` its distance to the nearer node outside it. The middle node `a + 5`
  has depth 5.
* The adversary (`adversary`) crashes every robot but `0` and `1` (`crashed`), and turns each
  correct robot towards whichever of its two possible targets is shallower (`orient`). For a
  symmetric view this is the rule of the proof by hand: a robot that decides to move goes one
  step shallower.
* The abstract model: each correct robot is abstracted to its offset `0, …, 9` in the arc.
  Deep in the arc (offsets `2, …, 8`) a robot sees only the other correct robot, so its move
  is computed exactly from the two offsets and four entries of the algorithm (`adeep`,
  `tableOf`); outside or at depth one it may make any step (`amoves`). `next_sound` shows that
  every round of the adversary is a round of the abstract model.
* Invariant (J) of the proof by hand (`J`): no correct robot at depth 5, and at most one at
  depth `≥ 3`. The kernel checks that (J) is preserved by every abstract round, for each of the
  `3⁴ = 81` tables (`check_all`), so (J) holds forever (`run_inv`) and nobody visits `a + 5`.

## The steps of the proof by hand

| proof by hand (`crash-colours.md`) | Lean |
| --- | --- |
| the adversary crashes `f` robots at time 0 | `crashed`, `card_crashed`, `adversary` |
| an empty arc `I` of at least 9 nodes (`n ≥ 10 (f + 2)`) | `exists_empty_arc` |
| depth of a node | `pos`, `dep`, `depth` |
| the rule: symmetric view and "move" ⇒ one step shallower | `orient` |
| Fact 1: at depth `≥ 2` a robot sees only the other correct robot | `cnt_eq`, `deep_views` |
| … so its view is `1·0·0`, `2·0·0` or `1·0·1` | `tableOf_eq`, `adeep_tableOf` |
| Fact 2: on a symmetric view a deep robot stays or goes shallower | `adeep`, `next_sound` |
| robots at depth `≤ 1` move arbitrarily (as in `depth_sides.py`) | `amoves`, `pos_out_succ`, … |
| robots near opposite ends of `I` never see each other | `acnt` (counts by offset, not depth) |
| Case `p ∈ {S, B}`, Case `p = A` (items 1–4) | `J`, `check`, `check_all` |
| (J) holds at all times, so no robot reaches depth 5 | `run_inv`, `run_depth_le_four` |
| the middle node of `I` is never visited | `exists_execution_missing_node` |
| hence no perpetual exploration | `no_perpetual_exploration` |

Differences from the proof by hand:
* The proof by hand reads the decision on `1·0·1` as one of `S`, `A`, `B`. Here the algorithm may
  decide differently in its two frames (views `1·1·0` and `1·0·1`), and the adversary picks the
  shallower target; with the decisions on `1·0·0` and `2·0·0` this gives 81 tables instead of 12.
  One invariant, (J), covers all of them; for `p ∈ {S, B}` the proof by hand shows more (depth
  `≤ 2`), which is not needed.
* The arc is any nine empty consecutive nodes, not necessarily the longest empty arc.
* The two cases of the proof by hand are not separate Lean lemmas: the kernel checks (J) for all
  tables at once (`check_all`, by `decide +kernel`, 81 small checks over `10 × 10` offset pairs).
-/

namespace MobilityMatters.Theorems.RingCrash

open MobilityMatters.Theorems.RingOblivious (Act Algo)

/-! ## The model -/

/-- Where each of the `f + 2` robots is. Several robots may share a node (towers). -/
abbrev Config (n f : ℕ) := Fin (f + 2) → ZMod n

variable {n f : ℕ}

/-- The number of robots on node `x`, crashed robots included. -/
def cnt (c : Config n f) (x : ZMod n) : ℕ := (Finset.univ.filter fun i => c i = x).card

/-- Where robot `i` goes if it calls `c i + d` its first neighbour. -/
def target (A : Algo) (c : Config n f) (i : Fin (f + 2)) (d : ZMod n) : ZMod n :=
  match A (cnt c (c i)) (cnt c (c i + d)) (cnt c (c i - d)) with
  | .stay => c i
  | .fst => c i + d
  | .snd => c i - d

/-- One FSYNC round in which the robots of `C` have crashed: crashed robots stay put, and every
correct robot moves to its target for an orientation `d = ±1` chosen by the adversary. -/
def Step (A : Algo) (C : Finset (Fin (f + 2))) (c c' : Config n f) : Prop :=
  ∀ i, (i ∈ C → c' i = c i) ∧
    (i ∉ C → ∃ d : ZMod n, (d = 1 ∨ d = -1) ∧ c' i = target A c i d)

/-- An FSYNC execution from `c₀` in which the robots of `C` crash at time 0 (they stay on their
starting nodes and are seen like any robot). -/
structure Execution (A : Algo) (C : Finset (Fin (f + 2))) (c₀ : Config n f) where
  conf : ℕ → Config n f
  start : conf 0 = c₀
  step : ∀ t, Step A C (conf t) (conf (t + 1))

/-- Perpetual exploration: every node is visited infinitely often (by any robot). -/
def ExploresPerpetually {A : Algo} {C : Finset (Fin (f + 2))} {c₀ : Config n f}
    (e : Execution A C c₀) : Prop :=
  ∀ x : ZMod n, ∀ t, ∃ t' ≥ t, ∃ i, e.conf t' i = x

/-! ## An empty arc of nine nodes -/

/-- **Pigeonhole.** With `f + 2` robots on `n ≥ 10 (f + 2)` nodes, some nine consecutive nodes
`a + 1, …, a + 9` hold no robot: the nodes `a` for which one of them holds a robot are at most
`9 (f + 2) < n`. -/
theorem exists_empty_arc (hn : 10 * (f + 2) ≤ n) (c₀ : Config n f) :
    ∃ a : ZMod n, ∀ i, ∀ m : ℕ, 1 ≤ m → m ≤ 9 → c₀ i ≠ a + m := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (ZMod n) := Finset.univ.biUnion fun i =>
    (Finset.range 9).image fun m => c₀ i - ((m + 1 : ℕ) : ZMod n)
  have hcard : S.card ≤ 9 * (f + 2) := by
    calc S.card ≤ ∑ i : Fin (f + 2),
          ((Finset.range 9).image fun m => c₀ i - ((m + 1 : ℕ) : ZMod n)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (f + 2), 9 :=
          Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (by simp)
      _ = 9 * (f + 2) := by simp [mul_comm]
  obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (ZMod n)).card ≤ S.card := Finset.card_le_card fun x _ => h x
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨a, fun i m h1 h9 he => ha ?_⟩
  simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  refine ⟨i, m - 1, by omega, ?_⟩
  rw [he, Nat.sub_add_cancel h1]
  ring

/-! ## Positions in the arc -/

/-- The offset of node `x` in the arc `a + 1, …, a + 9`, or `0` if `x` is outside it. -/
def pos (a x : ZMod n) : ℕ := if 1 ≤ (x - a).val ∧ (x - a).val ≤ 9 then (x - a).val else 0

/-- The offset of `x` in the arc `a + 1, …, a + 9` is at most `9`: `pos a x` is either `(x - a).val`, known to lie between `1` and `9`, or `0` when `x` is outside the arc. -/
lemma pos_le (a x : ZMod n) : pos a x ≤ 9 := by
  unfold pos; split_ifs with h <;> omega

section
variable [hn : Fact (11 ≤ n)]

/-- Rings of at least eleven nodes are nonempty. -/
theorem neZero_of_fact : NeZero n := ⟨by have := hn.out; omega⟩
attribute [local instance] neZero_of_fact

/-- Small offsets are not reduced. -/
lemma val_cast {m : ℕ} (hm : m ≤ 10) : ((m : ZMod n)).val = m := by
  rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by have := hn.out; omega)

/-- The node `a + m` has offset `m`. -/
lemma pos_add {a : ZMod n} {m : ℕ} (h1 : 1 ≤ m) (h9 : m ≤ 9) : pos a (a + m) = m := by
  unfold pos; rw [add_sub_cancel_left, val_cast (by omega)]; simp [h1, h9]

/-- A node with a nonzero offset `m` is `a + m`. -/
lemma pos_spec {a x : ZMod n} (h : pos a x ≠ 0) :
    1 ≤ pos a x ∧ pos a x ≤ 9 ∧ x = a + (pos a x : ℕ) := by
  by_cases hc : 1 ≤ (x - a).val ∧ (x - a).val ≤ 9
  · simp only [pos, ite_eq_left hc]
    refine ⟨hc.1, hc.2, ?_⟩
    rw [ZMod.natCast_zmod_val]; ring
  · simp [pos, ite_eq_right hc] at h

/-- If `pos a x = m` and `1 ≤ m`, then `x` is the node at offset `m` in the arc, namely `a + m` (with `m` cast to `ZMod n`). -/
lemma eq_of_pos {a x : ZMod n} {m : ℕ} (h : pos a x = m) (h1 : 1 ≤ m) : x = a + m := by
  have := (pos_spec (a := a) (x := x) (by omega)).2.2
  rwa [h] at this

/-- If `pos a x = 0`, so `x` is outside the arc `a + 1, …, a + 9`, then `x` is not `a + m` for any offset `m` with `1 ≤ m` and `m ≤ 9`. -/
lemma pos_zero {a x : ZMod n} (h : pos a x = 0) {m : ℕ} (h1 : 1 ≤ m) (h9 : m ≤ 9) :
    x ≠ a + m := by
  rintro rfl; rw [pos_add h1 h9] at h; omega

/-- For an offset `m` with `1 ≤ m` and `m ≤ 9`, the node `x` has offset `m` in the arc `a + 1, …, a + 9`, that is `pos a x = m`, exactly when `x = a + m`. -/
lemma pos_eq_iff {a x : ZMod n} {m : ℕ} (h1 : 1 ≤ m) (h9 : m ≤ 9) : x = a + m ↔ pos a x = m :=
  ⟨fun h => h ▸ pos_add h1 h9, fun h => eq_of_pos h h1⟩

/-! One step from a node: the offset changes by one inside the arc, and a robot outside can
only enter at an end. -/

lemma pos_succ {a x : ZMod n} {m : ℕ} (h : pos a x = m) (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    pos a (x + 1) = m + 1 := by
  rw [eq_of_pos h h1, add_assoc, ← Nat.cast_succ]
  exact pos_add (by omega) (by omega)

/-- Stepping one node backwards from a node `x` with offset `m`, where `2 ≤ m` and `m ≤ 9`, decreases the offset by one: `pos a (x - 1) = m - 1`. -/
lemma pos_pred {a x : ZMod n} {m : ℕ} (h : pos a x = m) (h2 : 2 ≤ m) (h9 : m ≤ 9) :
    pos a (x - 1) = m - 1 := by
  have e : x - 1 = a + ((m - 1 : ℕ) : ZMod n) := by
    rw [eq_of_pos h (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact pos_add (by omega) (by omega)

/-- Stepping one node backwards from the first node of the arc leaves the arc: if `pos a x = 1`, then `pos a (x - 1) = 0`. -/
lemma pos_one_pred {a x : ZMod n} (h : pos a x = 1) : pos a (x - 1) = 0 := by
  rw [eq_of_pos h le_rfl]; simp [pos]

/-- Stepping one node forwards from the last node of the arc leaves the arc: if `pos a x = 9`, then `pos a (x + 1) = 0`. -/
lemma pos_nine_succ {a x : ZMod n} (h : pos a x = 9) : pos a (x + 1) = 0 := by
  have e : x + 1 = a + ((10 : ℕ) : ZMod n) := by
    rw [eq_of_pos h (by norm_num)]; push_cast; ring
  rw [e]; unfold pos; rw [add_sub_cancel_left, val_cast le_rfl]; simp

/-- Stepping one node forwards from outside the arc, where `pos a x = 0`, either stays outside the arc or enters it at its first node: `pos a (x + 1) = 0` or `pos a (x + 1) = 1`. -/
lemma pos_out_succ {a x : ZMod n} (h : pos a x = 0) : pos a (x + 1) = 0 ∨ pos a (x + 1) = 1 := by
  by_contra hc
  push Not at hc
  have hp := pos_spec hc.1
  apply pos_zero h (m := pos a (x + 1) - 1) (by omega) (by omega)
  calc x = (x + 1) - 1 := by ring
    _ = a + ((pos a (x + 1) : ℕ) : ZMod n) - 1 := by rw [← hp.2.2]
    _ = a + ((pos a (x + 1) - 1 : ℕ) : ZMod n) := by rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Stepping one node backwards from outside the arc, where `pos a x = 0`, either stays outside the arc or enters it at its last node: `pos a (x - 1) = 0` or `pos a (x - 1) = 9`. -/
lemma pos_out_pred {a x : ZMod n} (h : pos a x = 0) : pos a (x - 1) = 0 ∨ pos a (x - 1) = 9 := by
  by_contra hc
  push Not at hc
  have hp := pos_spec hc.1
  apply pos_zero h (m := pos a (x - 1) + 1) (by omega) (by omega)
  calc x = (x - 1) + 1 := by ring
    _ = a + ((pos a (x - 1) : ℕ) : ZMod n) + 1 := by rw [← hp.2.2]
    _ = a + ((pos a (x - 1) + 1 : ℕ) : ZMod n) := by push_cast; ring

end


/-! ## The abstract model: two correct robots seen from the arc -/

/-- The depth of offset `m`: its distance to the nearer node outside the arc (`0` outside). -/
def dep (m : ℕ) : ℕ := if m = 0 then 0 else min m (10 - m)

/-- The depth of node `x` in the arc `a + 1, …, a + 9`. -/
def depth (a x : ZMod n) : ℕ := dep (pos a x)

/-- The number of correct robots on offset `m` when they are on offsets `j` and `k`. -/
def acnt (j k m : ℕ) : ℕ := (if j = m then 1 else 0) + (if k = m then 1 else 0)

/-- The count `acnt j k m` of the two correct robots on offsets `j` and `k` at offset `m` does not depend on the order of the two offsets: `acnt j k m = acnt k j m`. -/
lemma acnt_comm (j k m : ℕ) : acnt j k m = acnt k j m := Nat.add_comm _ _

/-- Where a robot on offset `j` goes, the other correct robot being on `k`, if the robot calls
the neighbour `j + 1` its first neighbour. -/
def tplus (g : Algo) (j k : ℕ) : ℕ :=
  match g (acnt j k j) (acnt j k (j + 1)) (acnt j k (j - 1)) with
  | .stay => j
  | .fst => j + 1
  | .snd => j - 1

/-- The same with the other orientation: `j - 1` is its first neighbour. -/
def tminus (g : Algo) (j k : ℕ) : ℕ :=
  match g (acnt j k j) (acnt j k (j - 1)) (acnt j k (j + 1)) with
  | .stay => j
  | .fst => j - 1
  | .snd => j + 1

/-- The adversary's choice for a robot deep in the arc: the shallower of the two. -/
def adeep (g : Algo) (j k : ℕ) : ℕ :=
  if dep (tplus g j k) ≤ dep (tminus g j k) then tplus g j k else tminus g j k

/-- The offsets a robot on offset `j` may reach in one round, the other correct robot being on
`k`. Outside the arc or at depth one, any step is allowed. -/
def amoves (g : Algo) (j k : ℕ) : List ℕ :=
  if j = 0 then [0, 1, 9] else if j = 1 then [0, 1, 2] else if j = 9 then [0, 8, 9]
  else [adeep g j k]

/-- Invariant (J): no correct robot at depth 5 (the middle offset), and at most one at depth
`≥ 3`. -/
def J (j k : ℕ) : Bool := j != 5 && k != 5 && !(decide (3 ≤ dep j) && decide (3 ≤ dep k))

/-- A decision table on the four views a robot deep in the arc can have:
`1·0·0`, `2·0·0`, `1·1·0` (the other robot on the first neighbour), `1·0·1`. -/
def look (p q u v : Act) : Algo := fun o l r =>
  if o = 1 ∧ l = 0 ∧ r = 0 then p else if o = 2 ∧ l = 0 ∧ r = 0 then q
  else if o = 1 ∧ l = 1 ∧ r = 0 then u else v

/-- The table of `A`. -/
def tableOf (A : Algo) : Algo := look (A 1 0 0) (A 2 0 0) (A 1 1 0) (A 1 0 1)

/-- Does every round of the abstract model lead from a pair of offsets satisfying (J) to a pair
satisfying (J)? -/
def check (g : Algo) : Bool :=
  (List.range 10).all fun j => (List.range 10).all fun k =>
    !J j k || (amoves g j k).all fun j' => (amoves g k j).all fun k' => J j' k'

/-- **Invariant (J) is preserved**, for each of the 81 tables: the kernel checks it. This is the
case analysis of the proof by hand (cases `p ∈ {S, B}` and `p = A`). -/
theorem check_all (p q u v : Act) : check (look p q u v) = true := by
  cases p <;> cases q <;> cases u <;> cases v <;> decide +kernel

/-- What `check` says. -/
lemma check_spec {g : Algo} (h : check g = true) {j k : ℕ} (hj : j ≤ 9) (hk : k ≤ 9)
    (hJ : J j k = true) {j' k' : ℕ} (hj' : j' ∈ amoves g j k) (hk' : k' ∈ amoves g k j) :
    J j' k' = true := by
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h j (by omega) k (by omega) with h | h
  · rw [hJ] at h; cases h
  · exact h j' hj' k' hk'

/-- Deep in the arc a robot sees one of the four views of `look`. -/
lemma deep_views {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {l r : ℕ}
    (hlr : (l = j + 1 ∧ r = j - 1) ∨ (l = j - 1 ∧ r = j + 1)) :
    (acnt j k j = 1 ∧ acnt j k l = 0 ∧ acnt j k r = 0) ∨
    (acnt j k j = 2 ∧ acnt j k l = 0 ∧ acnt j k r = 0) ∨
    (acnt j k j = 1 ∧ acnt j k l = 1 ∧ acnt j k r = 0) ∨
    (acnt j k j = 1 ∧ acnt j k l = 0 ∧ acnt j k r = 1) := by
  unfold acnt; split_ifs <;> omega

/-- On these four views the table of `A` decides like `A`. -/
lemma tableOf_eq (A : Algo) {o l r : ℕ}
    (h : (o = 1 ∧ l = 0 ∧ r = 0) ∨ (o = 2 ∧ l = 0 ∧ r = 0) ∨ (o = 1 ∧ l = 1 ∧ r = 0) ∨
      (o = 1 ∧ l = 0 ∧ r = 1)) : tableOf A o l r = A o l r := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

/-- Deep in the arc, `A` and its table move a robot alike. -/
lemma adeep_tableOf (A : Algo) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    adeep (tableOf A) j k = adeep A j k := by
  have hp : tplus (tableOf A) j k = tplus A j k := by
    unfold tplus; rw [tableOf_eq A (deep_views hj k (Or.inl ⟨rfl, rfl⟩))]
  have hm : tminus (tableOf A) j k = tminus A j k := by
    unfold tminus; rw [tableOf_eq A (deep_views hj k (Or.inr ⟨rfl, rfl⟩))]
  unfold adeep; rw [hp, hm]

/-! ## The adversary -/

/-- The adversary's choice of orientation for robot `i`: the one that leaves it shallower in
the arc (`1` on a tie). -/
def orient (A : Algo) (a : ZMod n) (c : Config n f) (i : Fin (f + 2)) : ZMod n :=
  if depth a (target A c i 1) ≤ depth a (target A c i (-1)) then 1 else -1

/-- The crashed robots: all but robots `0` and `1`. -/
def crashed (f : ℕ) : Finset (Fin (f + 2)) := Finset.univ \ {0, 1}

/-- At most `f` robots are crashed: `crashed f` removes robots `0` and `1` from all `f + 2` robots, leaving a finset of cardinality at most `f`. -/
lemma card_crashed : (crashed f).card ≤ f := by
  unfold crashed
  rw [Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_pair (by simp)]
  omega

/-- A robot `i` is in `crashed f`, the set of all robots except `0` and `1`, exactly when `i ≠ 0` and `i ≠ 1`. -/
lemma mem_crashed {i : Fin (f + 2)} : i ∈ crashed f ↔ i ≠ 0 ∧ i ≠ 1 := by
  simp [crashed]

/-- One FSYNC round played by the adversary. -/
def next (A : Algo) (a : ZMod n) (c : Config n f) : Config n f := fun i =>
  if i ∈ crashed f then c i else target A c i (orient A a c i)

/-- The configurations of the adversary's execution. -/
def run (A : Algo) (a : ZMod n) (c₀ : Config n f) : ℕ → Config n f
  | 0 => c₀
  | t + 1 => next A a (run A a c₀ t)

/-- The adversary's execution is an FSYNC execution with the robots of `crashed f` crashed. -/
def adversary (A : Algo) (a : ZMod n) (c₀ : Config n f) : Execution A (crashed f) c₀ where
  conf := run A a c₀
  start := rfl
  step t i := ⟨fun h => by simp [run, next, h],
    fun h => ⟨orient A a (run A a c₀ t) i, by unfold orient; split_ifs <;> simp,
      by simp [run, next, h]⟩⟩

/-- A robot moves at most one step. -/
lemma target_mem (A : Algo) (c : Config n f) (i : Fin (f + 2)) {d : ZMod n}
    (hd : d = 1 ∨ d = -1) :
    target A c i d = c i ∨ target A c i d = c i + 1 ∨ target A c i d = c i - 1 := by
  unfold target
  rcases hd with rfl | rfl <;> split <;>
    first | (left; rfl) | (right; left; ring1) | (right; right; ring1)

section
variable [Fact (11 ≤ n)]
attribute [local instance] neZero_of_fact

/-- Crashed robots stay outside the arc. -/
def Outside (a : ZMod n) (c : Config n f) : Prop := ∀ i ∈ crashed f, pos a (c i) = 0

/-- Inside the arc only the two correct robots are counted: the crashed robots are outside. -/
lemma cnt_eq {a : ZMod n} {c : Config n f} (hc : Outside a c) {m : ℕ} (h1 : 1 ≤ m)
    (h9 : m ≤ 9) : cnt c (a + m) = acnt (pos a (c 0)) (pos a (c 1)) m := by
  unfold cnt acnt
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin f, (if c i.succ.succ = a + m then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right_iff]
    intro he
    have hi : i.succ.succ ∈ crashed f :=
      mem_crashed.mpr ⟨Fin.succ_ne_zero _, Fin.succ_succ_ne_one _⟩
    exact absurd he (pos_zero (hc _ hi) h1 h9)
  rw [hrest, add_zero]
  simp only [pos_eq_iff h1 h9, Fin.succ_zero_eq_one]

/-- **Soundness of the abstract model.** Seen from the arc, where robot `r` goes in a round of
the adversary is one of the moves `amoves` allows; `s` is the other correct robot. -/
lemma next_sound (A : Algo) {a : ZMod n} {c : Config n f} {r s : Fin (f + 2)}
    (hr : r ∉ crashed f)
    (hcnt : ∀ m : ℕ, 1 ≤ m → m ≤ 9 → cnt c (a + m) = acnt (pos a (c r)) (pos a (c s)) m) :
    pos a (next A a c r) ∈ amoves (tableOf A) (pos a (c r)) (pos a (c s)) := by
  have hnext : next A a c r = target A c r (orient A a c r) := by simp [next, hr]
  have hd : orient A a c r = 1 ∨ orient A a c r = -1 := by unfold orient; split_ifs <;> simp
  obtain ⟨j, hj⟩ : ∃ j, pos a (c r) = j := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, pos a (c s) = k := ⟨_, rfl⟩
  have hle : j ≤ 9 := hj ▸ pos_le a (c r)
  rw [hj, hk] at hcnt
  rw [hj, hk, hnext]
  rcases (show j = 0 ∨ j = 1 ∨ j = 9 ∨ (2 ≤ j ∧ j ≤ 8) by omega) with
    rfl | rfl | rfl | ⟨h2, h8⟩
  · -- outside the arc: one step lands outside or on an end of the arc
    rcases target_mem A c r hd with h | h | h <;> rw [h]
    · simp [amoves, hj]
    · rcases pos_out_succ hj with h' | h' <;> simp [amoves, h']
    · rcases pos_out_pred hj with h' | h' <;> simp [amoves, h']
  · -- depth one, at the end `a + 1`
    rcases target_mem A c r hd with h | h | h <;> rw [h]
    · simp [amoves, hj]
    · simp [amoves, pos_succ hj le_rfl (by norm_num)]
    · simp [amoves, pos_one_pred hj]
  · -- depth one, at the end `a + 9`
    rcases target_mem A c r hd with h | h | h <;> rw [h]
    · simp [amoves, hj]
    · simp [amoves, pos_nine_succ hj]
    · simp [amoves, pos_pred hj (by norm_num) le_rfl]
  · -- deep in the arc: the robot sees only the other correct robot
    have hx : c r = a + j := eq_of_pos hj (by omega)
    have e1 : c r + 1 = a + ((j + 1 : ℕ) : ZMod n) := by rw [hx]; push_cast; ring
    have e2 : c r - 1 = a + ((j - 1 : ℕ) : ZMod n) := by
      rw [hx, Nat.cast_sub (by omega)]; push_cast; ring
    have c0 : cnt c (c r) = acnt j k j := by rw [hx]; exact hcnt j (by omega) hle
    have c1 : cnt c (c r + 1) = acnt j k (j + 1) := by
      rw [e1]; exact hcnt _ (by omega) (by omega)
    have c2 : cnt c (c r - 1) = acnt j k (j - 1) := by
      rw [e2]; exact hcnt _ (by omega) (by omega)
    have p1 : pos a (c r + 1) = j + 1 := pos_succ hj (by omega) h8
    have p2 : pos a (c r - 1) = j - 1 := pos_pred hj h2 hle
    have hplus : pos a (target A c r 1) = tplus A j k := by
      unfold target tplus
      rw [c0, c1, c2]
      cases A (acnt j k j) (acnt j k (j + 1)) (acnt j k (j - 1)) <;> simp only [hj, p1, p2]
    have hminus : pos a (target A c r (-1)) = tminus A j k := by
      unfold target tminus
      have m1 : c r + -1 = c r - 1 := by ring
      have m2 : c r - -1 = c r + 1 := by ring
      rw [m1, m2, c0, c1, c2]
      cases A (acnt j k j) (acnt j k (j - 1)) (acnt j k (j + 1)) <;> simp only [hj, p1, p2]
    have ham : amoves (tableOf A) j k = [adeep A j k] := by
      rw [amoves, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        adeep_tableOf A (by omega)]
    rw [ham]
    unfold orient adeep depth
    rw [hplus, hminus]
    split_ifs <;> simp [hplus, hminus]

/-- **The invariant.** Along the adversary's execution the crashed robots stay where they
started, and the two correct robots satisfy (J). -/
theorem run_inv (A : Algo) {a : ZMod n} {c₀ : Config n f} (h₀ : ∀ i, pos a (c₀ i) = 0)
    (t : ℕ) : (∀ i ∈ crashed f, run A a c₀ t i = c₀ i) ∧
      J (pos a (run A a c₀ t 0)) (pos a (run A a c₀ t 1)) = true := by
  induction t with
  | zero => exact ⟨fun i _ => rfl, by simp only [run, h₀]; decide⟩
  | succ t ih =>
    obtain ⟨hC, hJ⟩ := ih
    have hout : Outside a (run A a c₀ t) := fun i hi => by rw [hC i hi]; exact h₀ i
    refine ⟨fun i hi => by simp only [run, next, ite_eq_left hi]; exact hC i hi, ?_⟩
    have h0 := next_sound A (r := 0) (s := 1) (by simp [mem_crashed])
      (fun m h1 h9 => cnt_eq hout h1 h9)
    have h1 := next_sound A (r := 1) (s := 0) (by simp [mem_crashed])
      (fun m h1 h9 => (cnt_eq hout h1 h9).trans (acnt_comm _ _ _))
    exact check_spec (check_all (A 1 0 0) (A 2 0 0) (A 1 1 0) (A 1 0 1)) (pos_le _ _)
      (pos_le _ _) hJ h0 h1

/-- No robot ever reaches depth 5 (the depth lemma for this execution). -/
theorem run_depth_le_four (A : Algo) {a : ZMod n} {c₀ : Config n f}
    (h₀ : ∀ i, pos a (c₀ i) = 0) (t : ℕ) (i : Fin (f + 2)) : depth a (run A a c₀ t i) ≤ 4 := by
  obtain ⟨hC, hJ⟩ := run_inv A h₀ t
  have h5 : pos a (run A a c₀ t i) ≠ 5 := by
    by_cases hi : i ∈ crashed f
    · rw [hC i hi, h₀ i]; omega
    · have : i = 0 ∨ i = 1 := by rw [mem_crashed] at hi; tauto
      rcases this with rfl | rfl <;> intro h <;> rw [h] at hJ <;> simp [J] at hJ
  have := pos_le a (run A a c₀ t i)
  unfold depth dep
  split_ifs <;> omega

end

/-! ## The theorem -/

variable (f) in
/-- **`f + 2` oblivious robots cannot explore a ring perpetually when up to `f` of them may
crash.** On every ring of at least `10 (f + 2)` nodes, whatever the algorithm and the starting
configuration (towers allowed), the adversary can crash at most `f` robots and play an FSYNC
execution that never visits some node. -/
theorem exists_execution_missing_node (hn : 10 * (f + 2) ≤ n) (A : Algo) (c₀ : Config n f) :
    ∃ C : Finset (Fin (f + 2)), C.card ≤ f ∧
      ∃ e : Execution A C c₀, ∃ x : ZMod n, ∀ t i, e.conf t i ≠ x := by
  have : Fact (11 ≤ n) := ⟨by omega⟩
  obtain ⟨a, ha⟩ := exists_empty_arc hn c₀
  have h₀ : ∀ i, pos a (c₀ i) = 0 := fun i => by
    by_contra h
    obtain ⟨h1, h9, he⟩ := pos_spec h
    exact ha i _ h1 h9 he
  refine ⟨crashed f, card_crashed, adversary A a c₀, a + ((5 : ℕ) : ZMod n), fun t i he => ?_⟩
  have hp : pos a (run A a c₀ t i) = 5 := by
    have : run A a c₀ t i = a + ((5 : ℕ) : ZMod n) := he
    rw [this, pos_add (by norm_num) (by norm_num)]
  have := run_depth_le_four A h₀ t i
  rw [depth, hp] at this
  simp [dep] at this

variable (f) in
/-- The same, in words: no algorithm explores perpetually. -/
theorem no_perpetual_exploration (hn : 10 * (f + 2) ≤ n) (A : Algo) (c₀ : Config n f) :
    ∃ C : Finset (Fin (f + 2)), C.card ≤ f ∧
      ∃ e : Execution A C c₀, ¬ ExploresPerpetually e := by
  obtain ⟨C, hC, e, x, hx⟩ := exists_execution_missing_node f hn A c₀
  refine ⟨C, hC, e, fun h => ?_⟩
  obtain ⟨t, -, i, hi⟩ := h x 0
  exact hx t i hi

end MobilityMatters.Theorems.RingCrash
