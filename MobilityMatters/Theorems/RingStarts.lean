module

public import MobilityMatters.Theorems.RingCrashTerminating

@[expose] public section

/-!
# Three robots, three colours: which starts of a ring admit terminating exploration?

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model (the
necessity direction only), no bridge to a generated model.  Record: the open question
`exploration-luminous/ring-fsync-stop/open/content-34fc766d85b64c27f49810ebe4f8fc07a39dca19c75b2be47763d264401a9802`
(characterise the starts of three robots with `c ≥ 3` colours).  The question is no longer generated
(hub task 250, 22 Nov 2026: the generated model cannot state solvability start by start; its
former declaration `open_ring_fsync_stop_exploration_luminous_0` was removed) and is OPEN, NOT
STATED in the tracker.  About it, this file proves the necessity direction only, in its own model:
from a start of three robots on pairwise non-adjacent nodes of a ring of `n ≥ 9` nodes with no
robot sandwiched, no algorithm solves terminating exploration (`not_solvable_separated`), whatever
the colours.  The sufficiency direction is not formalised, so the question is not settled here.
User: `Survey/ExplorationLuminous/Proofs/Library.lean` (`not_solvable_separated`, read as library
content); `Survey/ExplorationLuminous/Proofs.lean` imports it.  Reachable (root import).

This file formalises the **necessity direction** of the report `proof/ring-starts.md` (*Three
robots, three colours: which initial configurations of a ring admit terminating exploration?*),
whose answer to the survey's question is the characterisation

> **Characterisation.** Let `I` be a configuration of three robots with **three pairwise
> distinct colours** on three distinct nodes of a ring of `n ≥ 9` nodes. Then terminating
> exploration is solvable from `I` **if and only if two of the three robots are on adjacent
> nodes.**
>
> The two solvable shapes are the *L* shape (three robots on three consecutive nodes) and the
> *P* shape (an adjacent pair plus a third robot at distance `≥ 2` from both).

The necessity direction is the report's Section 3 (the *trap*): the adversary keeps the robots
apart, in a small region of the ring, so that some node is never visited.  The sufficiency
direction (the report's Section 4, the *bouncing pair*) is **not** formalised here.

## The model

* The ring `R_n` has `n` nodes, `ZMod n`; it is anonymous and unoriented: a robot cannot
  tell its two neighbours apart.
* Three robots `Fin 3`, each with a light of a colour in a palette `Col`.  A robot may change
  its colour at the end of a round; the colour persists.  The robots are otherwise oblivious
  and identical: one rule table `Algo` for all of them.
* **Visibility `φ = 1`.**  A robot sees its own node and its two neighbours.  Its *view* is
  the multiset of the colours on its own node together with the **unordered** pair of the
  multisets of the colours on its two neighbours (`View`).
* An **action** is one of: stay put (`Action.stay`), move towards the neighbour holding a
  given colour (`Action.toward`), move away from the neighbour holding a given colour
  (`Action.away`), or move one step in a direction the robot cannot tell apart
  (`Action.either`).  In the last case **the scheduler (the adversary) chooses the
  direction**; this is the report's "symmetric view" rule, and the report's own algorithm
  never uses an undirected action except to stay put, so for it the adversary has no freedom.
* **FSYNC.**  Every robot executes one round in every round (`Execution`).
* **Terminating exploration** (`TerminatingExploration`): every node of the ring is visited
  (`Visits`) and from some round on the configuration never changes (`Terminates`).
* **Solvable**: there is an algorithm such that *every* execution solves the task.  The
  negation of solvability is the existence of one bad execution.

## The proof, in outline

1. **The three positions in cyclic order** (`exists_cyclic_order`): three distinct nodes of the
   ring have a cyclic order; the lemma produces that order together with integer lifts
   `a < b < c` of the three positions (the residues of the lifts are the nodes).
2. **The home pairs** (`exists_home_dirs`): the report's Step "choose home pairs".  If the
   three gaps `d₁, d₂, d₃ ≥ 2` of the cyclic order satisfy `d₁ + d₂ + d₃ ≥ 9` and at most one
   of them is `2` (that is: no robot is *sandwiched*), then one can choose, for each robot, a
   direction in which it extends (`e ∈ {0, 1}`) so that the three *home pairs* — the pairs of
   consecutive nodes `{x - 1 + e, x + e}` of a robot at `x` — are pairwise at ring distance at
   least `2`.  The three conditions are `2 ≤ dⱼ - eⱼ - (1 - eⱼ₊₁)`.
3. **The trap** (`trap_exists`): the scheduler keeps every robot inside its home pair.  Since
   the home pairs are pairwise at distance at least `2`, every robot stays *isolated*, so its
   rule is always the rule of the isolated view, and the scheduler is free to choose the
   direction of its moves (`trapStep`, `trapConf`, `trapExec`).
4. **The invariant** (`trap_exists`): the robots stay isolated and inside their home pairs
   for ever; the visited nodes are among the six home nodes.
5. **The theorem** (`not_solvable_separated`): the execution visits at most six nodes, so on a
   ring with `n ≥ 9` nodes some node is never visited; the execution is therefore not a
   terminating exploration, and no algorithm solves the task from such a start.

## Correspondence

| human proof (report `proof/ring-starts.md`) | Lean declaration | status |
|---|---|---|
| §1: the model: ring, three robots with lights, `φ = 1`, unordered view | `Cfg`, `View`, `view`, `Algo`, `Action`, `target` | proved |
| §1: the scheduler chooses the direction of a symmetric move | `Action.either`, `target`, `homeDir` | proved |
| §1: FSYNC, terminating exploration | `Execution`, `Visits`, `Terminates`, `TerminatingExploration` | proved |
| §3: the three occupied nodes, the gaps `d₁, d₂, d₃` | `exists_cyclic_order` | proved |
| §3: home pairs at distance `≥ 2` from each other | `exists_home_dirs` | proved |
| §3: the adversary keeps each robot in its home pair | `trapStep`, `trapConf`, `trapExec`, `trap_exists` | proved |
| §3: the robots stay isolated, so the rule that fires is the isolated rule | `trap_exists` | proved |
| §3, Lemma 3.2 / Corollary 3.3: no algorithm solves terminating exploration from a start in
which no robot sees another (and no robot is sandwiched) | `not_solvable_separated`,
`no_terminating_exploration` | proved |
| §3, the *sandwich* case (a robot whose two neighbours are both at distance `2`) | — | not formalised |
| §4: the rule table of the bouncing pair, the two phases, Theorem A | — | not formalised |
| §5, Theorem C: the characterisation (iff) | — | not formalised |
-/

namespace MobilityMatters.Theorems.RingStarts

open MobilityMatters.Theorems.RingCrashTerminating (Config occ)

universe u

variable {n : ℕ} {Col : Type u} [DecidableEq Col]

/-! ## The model -/

/-- A configuration of the three robots of the report on the ring of `n` nodes: for every
robot, its node and the colour of its light.  Several robots may share a node. -/
abbrev Cfg (n : ℕ) (Col : Type u) := Config (ZMod n) Col 3

/-- What a robot does after looking, in its own frame. -/
inductive Action (Col : Type u) where
  /-- stay put -/
  | stay
  /-- move to the neighbour that holds the colour `c`; meaningless if both neighbours hold
  `c`, in which case the robot stays put -/
  | toward (c : Col)
  /-- move to the neighbour that does *not* hold the colour `c`; meaningless if both
  neighbours hold `c` (or neither does), in which case the robot stays put -/
  | away (c : Col)
  /-- move one step in a direction the robot cannot tell apart: the **scheduler** chooses the
  direction.  This is the report's "symmetric view" case. -/
  | either

/-- The view of a robot: the multiset of the colours on its own node, and the multiset of the
multisets of the colours on its two neighbours.  The ring is unoriented, so the two
neighbours enter the view as an *unordered* pair: a robot that sees the same thing on both
sides cannot tell its two directions apart. -/
structure View (Col : Type u) where
  /-- the colours on the robot's own node (it is alone there iff this multiset is a
  singleton) -/
  own : Multiset Col
  /-- the colours on the two neighbours, as an unordered pair -/
  nb : Multiset (Multiset Col)

/-- The view of robot `i` in the configuration `c`: it sees its own node and its two
neighbours, the latter two as an unordered pair. -/
def view (c : Cfg n Col) (i : Fin 3) : View Col where
  own := occ c (c i).1
  nb := {occ c ((c i).1 + 1), occ c ((c i).1 - 1)}

/-- An algorithm for the three robots: from its own colour, the multiset of the colours on its
own node and the unordered pair of the neighbour multisets, the robot's new colour and its
action.  One table for all three robots: the robots are identical, as in the report. -/
abbrev Algo (Col : Type u) := Col → Multiset Col → Multiset (Multiset Col) → Col × Action Col

/-- The node a robot at `x` moves to.  `L` is the multiset of the colours on the node `x + 1`,
`R` the one on `x - 1`, and `d` is the direction the scheduler picks for the undirected
action `either`. -/
def target {G : Type} [Add G] [One G] [Sub G] (x : G) (L R : Multiset Col)
    (d : G) : Action Col → G
  | .stay => x
  | .either => x + d
  | .toward c => if c ∈ L ∧ c ∉ R then x + 1 else if c ∈ R ∧ c ∉ L then x - 1 else x
  | .away c => if c ∈ L ∧ c ∉ R then x - 1 else if c ∈ R ∧ c ∉ L then x + 1 else x

/-- What robot `i` becomes in one round: the node it moves to and its new colour. -/
def act (A : Algo Col) (c : Cfg n Col) (i : Fin 3) (d : ZMod n) : ZMod n × Col :=
  let v := view c i
  let o := A (c i).2 v.own v.nb
  (target (c i).1 (occ c ((c i).1 + 1)) (occ c ((c i).1 - 1)) d o.2, o.1)

/-- An FSYNC execution of the algorithm `A` from the configuration `c₀`: in every round all
three robots look at the configuration of the round, compute a new colour and an action, and
move; the scheduler picks the direction of an undirected move. -/
structure Execution (A : Algo Col) (c₀ : Cfg n Col) where
  /-- the configuration in each round -/
  conf : ℕ → Cfg n Col
  /-- the configuration in round `0` -/
  start : conf 0 = c₀
  /-- one round: the scheduler picks a direction `d` for each robot -/
  step : ∀ t i, ∃ d : ZMod n, (d = 1 ∨ d = -1) ∧ conf (t + 1) i = act A (conf t) i d

/-- Every node of the ring is visited by some robot at some time. -/
def Visits {A : Algo Col} {c₀ : Cfg n Col} (e : Execution A c₀) : Prop :=
  ∀ x : ZMod n, ∃ t i, (e.conf t i).1 = x

/-- From some round on the configuration never changes again. -/
def Terminates {A : Algo Col} {c₀ : Cfg n Col} (e : Execution A c₀) : Prop :=
  ∃ t₀, ∀ t ≥ t₀, e.conf t = e.conf t₀

/-- Terminating exploration: every node of the ring is visited, and from some round on no
robot moves. -/
def TerminatingExploration {A : Algo Col} {c₀ : Cfg n Col} (e : Execution A c₀) : Prop :=
  Visits e ∧ Terminates e

/-! ## The trap: the necessity direction of the report -/

/-- **Step 1 (arithmetic).** Two nodes of the ring whose integer lifts differ by between `2`
and `n - 2` are neither equal nor adjacent: the difference is too small for the nodes to be the
same, and too small (in either direction round the ring) for them to be neighbours. -/
lemma not_adjacent_of_diff {n : ℕ} [NeZero n] {x y : ℤ}
    (h : 2 ≤ (y - x).natAbs ∧ (y - x).natAbs ≤ n - 2) :
    (x : ZMod n) ≠ (y : ZMod n) ∧ (x : ZMod n) + 1 ≠ (y : ZMod n) ∧
      (x : ZMod n) - 1 ≠ (y : ZMod n) := by
  have key : ∀ z : ℤ, z.natAbs ≤ n - 1 → ((z : ZMod n) = 0 ↔ z = 0) := by
    intro z hz
    have hn : 1 ≤ n := Nat.pos_of_neZero _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [Int.abs_eq_natAbs]; omega)
      omega
    · intro h
      subst h
      simp
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h0 : ((x - y : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [he, sub_self]
    have := (key (x - y) (by omega)).mp h0
    omega
  · intro he
    have h0 : ((x + 1 - y : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [he]
      ring
    have hle : (x + 1 - y).natAbs ≤ n - 1 := by omega
    have := (key (x + 1 - y) hle).mp h0
    omega
  · intro he
    have h0 : ((x - 1 - y : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [he]
      ring
    have hle : (x - 1 - y).natAbs ≤ n - 1 := by omega
    have := (key (x - 1 - y) hle).mp h0
    omega


/-- **Step 2 (the report's home pairs).** Let the three robots of a ring of `n ≥ 9` nodes
stand at pairwise distances `≥ 2`, and let `d₁, d₂, d₃ ≥ 2` be the three gaps between them in
the cyclic order.  Suppose that at most one of the gaps is `2` (that is: no robot is
*sandwiched*, i.e. no robot has both of its two neighbours in the cyclic order at distance
exactly `2`).  Then one can choose, for each robot, an amount `e ∈ {0, 1}` saying in which
direction it extends, so that the three *home pairs* — the pair of consecutive nodes
`{x - 1 + e, x + e}` of a robot at `x` — are pairwise at ring distance at least `2`.

The three conditions are, with `g₁ = d₁ - e₀ - (1 - e₁)`, `g₂ = d₂ - e₁ - (1 - e₂)` and
`g₃ = d₃ - e₂ - (1 - e₀)`: `2 ≤ g₁`, `2 ≤ g₂`, `2 ≤ g₃`.  This is the report's home-pair
analysis of Section 3, in the case in which no robot is sandwiched. -/
lemma exists_home_dirs {d1 d2 d3 : ℤ} (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) (h3 : 2 ≤ d3)
    (hn : 9 ≤ d1 + d2 + d3)
    (hs : ¬ (d1 = 2 ∧ d2 = 2) ∧ ¬ (d2 = 2 ∧ d3 = 2) ∧ ¬ (d3 = 2 ∧ d1 = 2)) :
    ∃ e0 e1 e2 : ℤ, 0 ≤ e0 ∧ e0 ≤ 1 ∧ 0 ≤ e1 ∧ e1 ≤ 1 ∧ 0 ≤ e2 ∧ e2 ≤ 1 ∧
      2 ≤ d1 - e0 - (1 - e1) ∧ 2 ≤ d2 - e1 - (1 - e2) ∧ 2 ≤ d3 - e2 - (1 - e0) := by
  by_cases hd1 : d1 = 2
  · -- the first gap is the short one
    have h2' : 3 ≤ d2 := by omega
    have h3' : 3 ≤ d3 := by omega
    by_cases hd2 : d2 = 3
    · have hd3 : 4 ≤ d3 := by omega
      exact ⟨0, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hd2' : 4 ≤ d2 := by omega
      exact ⟨0, 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hd2 : d2 = 2
    · -- the second gap is the short one
      have h1' : 3 ≤ d1 := by omega
      have h3' : 3 ≤ d3 := by omega
      by_cases hd1' : d1 = 3
      · have hd3 : 4 ≤ d3 := by omega
        exact ⟨0, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hd1'' : 4 ≤ d1 := by omega
        exact ⟨1, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hd3 : d3 = 2
      · -- the third gap is the short one
        have h1' : 3 ≤ d1 := by omega
        have h2' : 3 ≤ d2 := by omega
        by_cases hd2' : d2 = 3
        · have hd1 : 4 ≤ d1 := by omega
          exact ⟨1, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · have hd2'' : 4 ≤ d2 := by omega
          exact ⟨1, 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · -- no gap is the short one
        exact ⟨0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The multiset of the colours on the node of an isolated robot is the singleton of its own
colour. -/
lemma occ_singleton {c : Cfg n Col} {i : Fin 3} (h : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    occ c (c i).1 = {(c i).2} := by
  unfold occ
  have hset : (Finset.univ.filter fun j => (c j).1 = (c i).1) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact hji ▸ rfl
      · exact absurd hj (h j hji)
    · intro hj
      subst hj
      rfl
  rw [hset]
  simp

/-- The multiset of the colours on an empty node is empty. -/
lemma occ_empty {c : Cfg n Col} {x : ZMod n} (h : ∀ i, (c i).1 ≠ x) : occ c x = 0 := by
  unfold occ
  rw [Finset.filter_false_of_mem (fun i _ => h i)]
  rfl

/-- On a ring with at least two nodes a node is not its own successor. -/
lemma ne_add_one {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) : x ≠ x + 1 := by
  have hn0 : NeZero n := ⟨by omega⟩
  intro hh
  have hx : (x + 1 : ZMod n) = x := hh.symm
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by
    have h2 : ((1 : ℕ) : ZMod n) = (x + 1 : ZMod n) - x := by
      rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from by simp]
      push_cast
      ring
    rw [h2, hx]
    simp
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- On a ring with at least two nodes a node is not its own predecessor. -/
lemma ne_sub_one {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) : x ≠ x - 1 := by
  have hn0 : NeZero n := ⟨by omega⟩
  intro hh
  have hx : (x - 1 : ZMod n) = x := hh.symm
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by
    have h2 : ((1 : ℕ) : ZMod n) = -(x - 1 : ZMod n) + x := by
      rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from by simp]
      push_cast
      ring
    rw [h2, hx]
    simp
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- On a ring with at least two nodes the integer `1` is not `0`. -/
lemma int_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : ((1 : ℤ) : ZMod n) ≠ 0 := by
  have hn0 : NeZero n := ⟨by omega⟩
  have h : ((1 : ℕ) : ZMod n) ≠ 0 := by
    intro hh
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have heq : ((1 : ℤ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rfl
  rw [heq]
  exact h

/-- On a ring with at least two nodes, adding one to a node gives a different node. -/
lemma ne_add_int_one {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) : x ≠ x + ((1 : ℤ) : ZMod n) := by
  intro hh
  have h1 : ((1 : ℤ) : ZMod n) = 0 := by
    have hx : (x + ((1 : ℤ) : ZMod n) : ZMod n) = x := hh.symm
    have h2 : ((1 : ℤ) : ZMod n) = (x + ((1 : ℤ) : ZMod n) : ZMod n) - x := by
      push_cast
      ring
    rw [h2, hx]
    simp
  exact (int_one_ne_zero hn) h1

/-- A pair of two distinct elements is a finset of at most two elements. -/
lemma card_two {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (({a, b} : Finset α)).card ≤ 2 := by
  rw [Finset.card_insert_of_notMem (by simp [h])]
  simp

/-- On the ring of `n` nodes, the integer `1` is the node `1`. -/
lemma int_one_eq_one {n : ℕ} : ((1 : ℤ) : ZMod n) = 1 := by
  push_cast
  simp

/-- **The isolated view.** A robot that is isolated and whose rule asks for a move towards (or
away from) a colour it cannot see does not move: the rule is not applicable.  Only the
undirected action moves it, and then the scheduler chooses the direction. -/
lemma target_isolated (x : ZMod n) (d : ZMod n) (a : Action Col) :
    target x 0 0 d a = x ∨ (a = .either ∧ target x 0 0 d a = x + d) := by
  cases a with
  | stay => exact Or.inl rfl
  | toward c => simp [target]
  | away c => simp [target]
  | either => exact Or.inr ⟨rfl, rfl⟩

/-- Robot `i` is **isolated**: it is alone on its node and both its neighbours are empty.
This is the report's notion: an isolated robot sees the *isolated view*, which is symmetric,
so the scheduler is free to choose the direction of its moves. -/
def Isolated (c : Cfg n Col) (i : Fin 3) : Prop :=
  ∀ j, j ≠ i → (c j).1 ≠ (c i).1 ∧ (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1

/-- The right end of the home pair of robot `i`: the home pair of `i` is the pair of
consecutive nodes `{lo i, hi lo i}`. -/
def hi (lo : Fin 3 → ℤ) (i : Fin 3) : ℤ := lo i + 1

/-- The right end of a home pair is the successor of the left end. -/
lemma hi_cast (lo : Fin 3 → ℤ) (i : Fin 3) : (hi lo i : ZMod n) = (lo i : ZMod n) + 1 := by
  simp only [hi]
  push_cast
  ring

/-- The direction the scheduler takes for robot `i`: towards the *other* node of its home pair.
This is the report's choice of direction for a robot whose view is symmetric. -/
def homeDir (lo : Fin 3 → ℤ) (i : Fin 3) (c : Cfg n Col) : ZMod n :=
  if (c i).1 = (lo i : ZMod n) then 1 else -1

/-- One round of the trap: a robot that asks for an undirected move — the report's "symmetric
view" — is sent to the other node of its home pair.  Every other rule is forced and is applied
as it stands. -/
def trapStep (A : Algo Col) (lo : Fin 3 → ℤ) (c : Cfg n Col) : Cfg n Col :=
  fun i => act A c i (homeDir lo i c)

/-- The configurations of the trap execution. -/
def trapConf (A : Algo Col) (lo : Fin 3 → ℤ) (c₀ : Cfg n Col) : ℕ → Cfg n Col
  | 0 => c₀
  | t + 1 => trapStep A lo (trapConf A lo c₀ t)

/-- The **trap execution**: the scheduler keeps every robot inside its home pair. -/
def trapExec (A : Algo Col) (lo : Fin 3 → ℤ) (c₀ : Cfg n Col) : Execution A c₀ where
  conf t := trapConf A lo c₀ t
  start := rfl
  step t i := by
    refine ⟨homeDir lo i (trapConf A lo c₀ t), ?_, ?_⟩
    · simp only [homeDir]
      split <;> simp
    · show trapConf A lo c₀ (t + 1) i = act A (trapConf A lo c₀ t) i (homeDir lo i (trapConf A lo c₀ t))
      rfl

/-- **Step 3 (the trap).** Let `n ≥ 2` and let three robots stand on a ring of `n` nodes, each
of them inside a *home pair* of two consecutive nodes, the three home pairs being pairwise at
ring distance at least `2`.  Then the scheduler can keep every robot inside its home pair for
ever, and every robot stays isolated.

This is the report's Section 3: the home pairs keep the robots apart, so each of them always
sees the *isolated view* and its rule is the rule of the isolated view; the scheduler then
chooses the direction of every move it makes. -/
lemma trap_exists {n : ℕ} (hn : 2 ≤ n) (A : Algo Col) (c₀ : Cfg n Col) (lo : Fin 3 → ℤ)
    (h1 : ∀ i, (c₀ i).1 = (lo i : ZMod n) ∨ (c₀ i).1 = (hi lo i : ZMod n))
    (h2 : ∀ i j, i ≠ j → ∀ x ∈ ({lo i, hi lo i} : Finset ℤ),
        ∀ y ∈ ({lo j, hi lo j} : Finset ℤ), 2 ≤ (y - x).natAbs ∧ (y - x).natAbs ≤ n - 2) :
    ∃ e : Execution A c₀,
      (∀ t i, (e.conf t i).1 = (lo i : ZMod n) ∨ (e.conf t i).1 = (hi lo i : ZMod n)) ∧
      (∀ t i, Isolated (e.conf t) i) := by
  have hn0 : NeZero n := ⟨by omega⟩
  -- the home pairs are pairwise far, in the sense of the ring
  have hfar : ∀ i j, i ≠ j → ∀ x ∈ ({lo i, hi lo i} : Finset ℤ),
      ∀ y ∈ ({lo j, hi lo j} : Finset ℤ),
      (x : ZMod n) ≠ (y : ZMod n) ∧ (x : ZMod n) + 1 ≠ (y : ZMod n) ∧
        (x : ZMod n) - 1 ≠ (y : ZMod n) := by
    intro i j hij x hx y hy
    exact not_adjacent_of_diff (h2 i j hij x hx y hy)
  -- a configuration whose robots are in their home pairs is isolated
  have hiso : ∀ (c : Cfg n Col),
      (∀ i, (c i).1 = (lo i : ZMod n) ∨ (c i).1 = (hi lo i : ZMod n)) →
      ∀ i, Isolated c i := by
    intro c hmem i j hij
    have key : ∀ x ∈ ({lo i, hi lo i} : Finset ℤ), ∀ y ∈ ({lo j, hi lo j} : Finset ℤ),
        (x : ZMod n) ≠ (y : ZMod n) ∧ (x : ZMod n) + 1 ≠ (y : ZMod n) ∧
          (x : ZMod n) - 1 ≠ (y : ZMod n) := hfar i j (Ne.symm hij)
    rcases hmem i with hi1 | hi1 <;> rcases hmem j with hj1 | hj1
    · obtain ⟨h1, h2, h3⟩ := key (lo i) (by simp) (lo j) (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [hi1, hj1]; exact h1.symm
      · rw [hi1, hj1]; exact h2.symm
      · rw [hi1, hj1]; exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := key (lo i) (by simp) (hi lo j) (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [hi1, hj1]; exact h1.symm
      · rw [hi1, hj1]; exact h2.symm
      · rw [hi1, hj1]; exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := key (hi lo i) (by simp) (lo j) (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [hi1, hj1]; exact h1.symm
      · rw [hi1, hj1]; exact h2.symm
      · rw [hi1, hj1]; exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := key (hi lo i) (by simp) (hi lo j) (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [hi1, hj1]; exact h1.symm
      · rw [hi1, hj1]; exact h2.symm
      · rw [hi1, hj1]; exact h3.symm
  -- one round: a robot that asks for an undirected move goes to the other end of its pair
  have hstep : ∀ (c : Cfg n Col) (i : Fin 3), Isolated c i →
      ((c i).1 = (lo i : ZMod n) ∨ (c i).1 = (hi lo i : ZMod n)) →
      ((trapStep A lo c i).1 = (lo i : ZMod n) ∨ (trapStep A lo c i).1 = (hi lo i : ZMod n)) := by
    intro c i hiso hmem
    have hnbr : occ c ((c i).1 + 1) = 0 := by
      refine occ_empty fun j => ?_
      by_cases hji : j = i
      · subst hji
        exact ne_add_one hn _
      · exact (hiso j hji).2.1
    have hnbr2 : occ c ((c i).1 - 1) = 0 := by
      refine occ_empty fun j => ?_
      by_cases hji : j = i
      · subst hji
        exact ne_sub_one hn _
      · exact (hiso j hji).2.2
    rcases hA : A (c i).2 (view c i).own (view c i).nb with ⟨col, actn⟩
    have hact : (trapStep A lo c i).1 = target (c i).1 (occ c ((c i).1 + 1))
        (occ c ((c i).1 - 1)) (homeDir lo i c) actn := by
      simp only [trapStep, act]
      rw [hA]
    cases actn with
    | stay =>
      rw [hact, target]
      exact hmem
    | toward col =>
      rw [hact, target, hnbr, hnbr2]
      simp
      exact hmem
    | away col =>
      rw [hact, target, hnbr, hnbr2]
      simp
      exact hmem
    | either =>
      rw [hact, target]
      by_cases hx : (c i).1 = (lo i : ZMod n)
      · have hd : homeDir lo i c = 1 := by simp [homeDir, hx]
        rw [hd]
        refine Or.inr ?_
        rw [hx, hi_cast]
      · have hd : homeDir lo i c = -1 := by simp [homeDir, hx]
        have hpos : (c i).1 = (hi lo i : ZMod n) := by
          rcases hmem with h | h
          · exact absurd h hx
          · exact h
        rw [hd]
        refine Or.inl ?_
        rw [hpos, hi_cast]
        ring
  -- the joint induction
  have joint : ∀ t, (∀ i, (trapConf A lo c₀ t i).1 = (lo i : ZMod n) ∨
        (trapConf A lo c₀ t i).1 = (hi lo i : ZMod n))
      ∧ (∀ i, Isolated (trapConf A lo c₀ t) i) := by
    intro t
    induction t with
    | zero =>
      refine ⟨h1, hiso _ h1⟩
    | succ t ih =>
      obtain ⟨hmem, hisol⟩ := ih
      have hstep' : ∀ i, (trapConf A lo c₀ (t + 1) i).1 = (lo i : ZMod n) ∨
          (trapConf A lo c₀ (t + 1) i).1 = (hi lo i : ZMod n) := by
        intro i
        show (trapStep A lo (trapConf A lo c₀ t) i).1 = (lo i : ZMod n) ∨
          (trapStep A lo (trapConf A lo c₀ t) i).1 = (hi lo i : ZMod n)
        exact hstep _ i (hisol i) (hmem i)
      refine ⟨hstep', ?_⟩
      intro i
      exact hiso _ hstep' i
  exact ⟨trapExec A lo c₀, fun t => (joint t).1, fun t => (joint t).2⟩

/-! ## The three robots in cyclic order -/

/-- **Two home pairs at distance.** If the left ends of two pairs of consecutive nodes differ by
at least `3` and at most `n - 3`, then no node of one pair is equal or adjacent to a node of
the other pair. -/
lemma pair_far {n : ℕ} {x y : ℤ} (h1 : 3 ≤ y - x) (h2 : y - x ≤ n - 3)
    (A B : Finset ℤ) (hA : A = {x, x + 1}) (hB : B = {y, y + 1}) :
    ∀ u ∈ A, ∀ v ∈ B, 2 ≤ (v - u).natAbs ∧ (v - u).natAbs ≤ n - 2 := by
  intro u hu v hv
  rw [hA] at hu
  rw [hB] at hv
  have hmem : ∀ w ∈ ({x, x + 1} : Finset ℤ), x ≤ w ∧ w ≤ x + 1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> omega
  have hmem2 : ∀ w ∈ ({y, y + 1} : Finset ℤ), y ≤ w ∧ w ≤ y + 1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> omega
  have hlo : 2 ≤ v - u := by
    have hu1 : u ≤ x + 1 := (hmem u hu).2
    have hv1 : y ≤ v := (hmem2 v hv).1
    omega
  have hhi : v - u ≤ n - 2 := by
    have hu0 : x ≤ u := (hmem u hu).1
    have hv2 : v ≤ y + 1 := (hmem2 v hv).2
    omega
  have habs : ((v - u : ℤ)).natAbs = (v - u : ℤ) := Int.natAbs_of_nonneg (by omega)
  constructor
  · omega
  · omega

/-- The **home pair** of the robot with the cyclic index `j`: the two consecutive nodes it is
kept inside.  The robot extends to the right (towards the next robot in the cyclic order) when
`ext j = 1`, and to the left when `ext j = 0`. -/
def pair (L : Fin 3 → ℤ) (ext : Fin 3 → ℤ) (j : Fin 3) : Finset ℤ :=
  {L j - 1 + ext j, (L j - 1 + ext j) + 1}

/-- **The trap, in the cyclic form.** The three robots of the ring are `rob 0`, `rob 1`,
`rob 2` in the cyclic order, at the integer positions `L 0 < L 1 < L 2`; the gaps between
consecutive robots are `L 1 - L 0`, `L 2 - L 1` and `(n : ℤ) - (L 2 - L 0)` (the last one
being the gap that goes round the ring).  If the three *effective gaps* — the gaps diminished by
the way in which the robots extend — are at least `2`, then the scheduler can trap the robots
in six nodes, and the exploration fails. -/
lemma trap_cyclic {n : ℕ} (hn : 9 ≤ n) (A : Algo Col) (c₀ : Cfg n Col)
    (rob : Fin 3 → Fin 3) (hrob : Function.Bijective rob)
    (L : Fin 3 → ℤ) (ext : Fin 3 → ℤ) (lo : Fin 3 → ℤ)
    (hL : ∀ j, (L j : ZMod n) = (c₀ (rob j)).1)
    (hlo : ∀ j, lo (rob j) = L j - 1 + ext j)
    (hext : ∀ j, 0 ≤ ext j ∧ ext j ≤ 1)
    (hg0 : 2 ≤ (L 1 - L 0) - ext 0 - (1 - ext 1))
    (hg1 : 2 ≤ (L 2 - L 1) - ext 1 - (1 - ext 2))
    (hg2 : 2 ≤ ((n : ℤ) - (L 2 - L 0)) - ext 2 - (1 - ext 0)) :
    ∃ e : Execution A c₀, ¬ TerminatingExploration e := by
  have hn0 : NeZero n := ⟨by omega⟩
  -- the effective gaps
  let g : Fin 3 → ℤ := fun j =>
    if j = 0 then (L 1 - L 0) - ext 0 - (1 - ext 1)
    else if j = 1 then (L 2 - L 1) - ext 1 - (1 - ext 2)
    else ((n : ℤ) - (L 2 - L 0)) - ext 2 - (1 - ext 0)
  have hgsum : g 0 + g 1 + g 2 = (n : ℤ) - 3 := by
    simp [g]
    have h3 : (L 1 - L 0) + (L 2 - L 1) + ((n : ℤ) - (L 2 - L 0)) = (n : ℤ) := by omega
    omega
  have hg : ∀ j, 2 ≤ g j := by
    intro j
    fin_cases j <;> simp [g] <;> first | exact hg0 | exact hg1 | exact hg2
  have hdiff01 : (L 1 - 1 + ext 1) - (L 0 - 1 + ext 0) = g 0 + 1 := by
    simp [g]
    ring
  have hdiff12 : (L 2 - 1 + ext 2) - (L 1 - 1 + ext 1) = g 1 + 1 := by
    simp [g]
    ring
  have hdiff20 : (L 0 - 1 + ext 0) - (L 2 - 1 + ext 2) = -((n : ℤ) - g 2 - 1) := by
    simp [g]
    ring
  -- the three home pairs are pairwise far
  have h2cyc : ∀ j k, j ≠ k → ∀ u ∈ pair L ext j, ∀ v ∈ pair L ext k,
      2 ≤ (v - u).natAbs ∧ (v - u).natAbs ≤ n - 2 := by
    intro j k hjk u hu v hv
    have hg0'' : 2 ≤ g 0 := hg 0
    have hg1'' : 2 ≤ g 1 := hg 1
    have hg2'' : 2 ≤ g 2 := hg 2
    have hg0' : (3 : ℤ) ≤ g 0 + 1 := by omega
    have hg1' : (3 : ℤ) ≤ g 1 + 1 := by omega
    have hg2' : (3 : ℤ) ≤ (n : ℤ) - g 2 - 1 := by omega
    have hupp0 : g 0 + 1 ≤ (n : ℤ) - 3 := by omega
    have hupp1 : g 1 + 1 ≤ (n : ℤ) - 3 := by omega
    have hupp2 : (n : ℤ) - g 2 - 1 ≤ (n : ℤ) - 3 := by omega
    fin_cases j <;> fin_cases k
    · -- the pair (0, 0): impossible
      simp_all
    · -- the pair (0, 1)
      have hlow : 3 ≤ (L 1 - 1 + ext 1) - (L 0 - 1 + ext 0) := by omega
      have hupp : (L 1 - 1 + ext 1) - (L 0 - 1 + ext 0) ≤ n - 3 := by omega
      exact pair_far hlow hupp (pair L ext 0) (pair L ext 1) rfl rfl u hu v hv
    · -- the pair (0, 2)
      have hlow : 3 ≤ (L 2 - 1 + ext 2) - (L 0 - 1 + ext 0) := by omega
      have hupp : (L 2 - 1 + ext 2) - (L 0 - 1 + ext 0) ≤ n - 3 := by omega
      exact pair_far hlow hupp (pair L ext 0) (pair L ext 2) rfl rfl u hu v hv
    · -- the pair (1, 0)
      have hlow : 3 ≤ (L 1 - 1 + ext 1) - (L 0 - 1 + ext 0) := by omega
      have hupp : (L 1 - 1 + ext 1) - (L 0 - 1 + ext 0) ≤ n - 3 := by omega
      have hswap : 2 ≤ (u - v).natAbs ∧ (u - v).natAbs ≤ n - 2 :=
        pair_far hlow hupp (pair L ext 0) (pair L ext 1) rfl rfl v hv u hu
      have hnat : (v - u).natAbs = (u - v).natAbs := by
        rw [show v - u = -(u - v) by ring, Int.natAbs_neg]
      rwa [hnat]
    · -- the pair (1, 1): impossible
      simp_all
    · -- the pair (1, 2)
      have hlow : 3 ≤ (L 2 - 1 + ext 2) - (L 1 - 1 + ext 1) := by omega
      have hupp : (L 2 - 1 + ext 2) - (L 1 - 1 + ext 1) ≤ n - 3 := by omega
      exact pair_far hlow hupp (pair L ext 1) (pair L ext 2) rfl rfl u hu v hv
    · -- the pair (2, 0)
      have hlow : 3 ≤ (L 2 - 1 + ext 2) - (L 0 - 1 + ext 0) := by omega
      have hupp : (L 2 - 1 + ext 2) - (L 0 - 1 + ext 0) ≤ n - 3 := by omega
      have hswap : 2 ≤ (u - v).natAbs ∧ (u - v).natAbs ≤ n - 2 :=
        pair_far hlow hupp (pair L ext 0) (pair L ext 2) rfl rfl v hv u hu
      have hnat : (v - u).natAbs = (u - v).natAbs := by
        rw [show v - u = -(u - v) by ring, Int.natAbs_neg]
      rwa [hnat]
    · -- the pair (2, 1)
      have hlow : 3 ≤ (L 2 - 1 + ext 2) - (L 1 - 1 + ext 1) := by omega
      have hupp : (L 2 - 1 + ext 2) - (L 1 - 1 + ext 1) ≤ n - 3 := by omega
      have hswap : 2 ≤ (u - v).natAbs ∧ (u - v).natAbs ≤ n - 2 :=
        pair_far hlow hupp (pair L ext 1) (pair L ext 2) rfl rfl v hv u hu
      have hnat : (v - u).natAbs = (u - v).natAbs := by
        rw [show v - u = -(u - v) by ring, Int.natAbs_neg]
      rwa [hnat]
    · -- the pair (2, 2): impossible
      simp_all
  -- the trap
  have h1 : ∀ i, (c₀ i).1 = (lo i : ZMod n) ∨ (c₀ i).1 = (hi lo i : ZMod n) := by
    intro i
    obtain ⟨j, hj⟩ := hrob.2 i
    subst hj
    have hpos : (c₀ (rob j)).1 = (L j : ZMod n) := (hL j).symm
    have hlo' : lo (rob j) = L j - 1 + ext j := hlo j
    have he : ext j ≤ 1 := (hext j).2
    have he0 : 0 ≤ ext j := (hext j).1
    by_cases hz : ext j = 0
    · -- the robot extends to the left: its home pair is `{L j - 1, L j}`
      refine Or.inr ?_
      show (c₀ (rob j)).1 = ((lo (rob j) + 1 : ℤ) : ZMod n)
      have hkey : (L j : ZMod n) = ((lo (rob j) + 1 : ℤ) : ZMod n) := by
        rw [hlo', hz]
        push_cast
        ring
      exact hpos.trans hkey
    · -- the robot extends to the right: its home pair is `{L j, L j + 1}`
      have hz' : ext j = 1 := by omega
      refine Or.inl ?_
      show (c₀ (rob j)).1 = (lo (rob j) : ZMod n)
      have hkey : (L j : ZMod n) = (lo (rob j) : ZMod n) := by
        rw [hlo', hz']
        push_cast
        ring
      exact hpos.trans hkey
  have h2 : ∀ i j, i ≠ j → ∀ x ∈ ({lo i, hi lo i} : Finset ℤ),
      ∀ y ∈ ({lo j, hi lo j} : Finset ℤ), 2 ≤ (y - x).natAbs ∧ (y - x).natAbs ≤ n - 2 := by
    intro i j hij x hx y hy
    obtain ⟨j', hj'⟩ := hrob.2 i
    obtain ⟨k', hk'⟩ := hrob.2 j
    have hne : j' ≠ k' := by
      intro h
      exact hij (hj'.symm.trans (h ▸ hk'))
    have hmem : ({lo i, hi lo i} : Finset ℤ) = pair L ext j' := by
      have hlo' : lo i = L j' - 1 + ext j' := by rw [← hj', hlo j']
      simp [hi, pair, hlo']
    have hmem2 : ({lo j, hi lo j} : Finset ℤ) = pair L ext k' := by
      have hlo' : lo j = L k' - 1 + ext k' := by rw [← hk', hlo k']
      simp [hi, pair, hlo']
    rw [hmem] at hx
    rw [hmem2] at hy
    exact h2cyc j' k' hne x hx y hy
  obtain ⟨e, hmem, _⟩ := trap_exists (hn := by omega) A c₀ lo h1 h2
  -- the visited nodes are among the six home nodes
  let V : Finset (ZMod n) :=
    (Finset.univ : Finset (Fin 3)).biUnion fun i => {(lo i : ZMod n), (hi lo i : ZMod n)}
  have hVcard : V.card ≤ 6 := by
    calc V.card ≤ ∑ i : Fin 3, ({(lo i : ZMod n), (hi lo i : ZMod n)} : Finset (ZMod n)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum fun i _ => by
        have hne : (hi lo i : ZMod n) ≠ (lo i : ZMod n) := by
          intro hh
          rw [hi] at hh
          have hh' : (lo i : ZMod n) = (lo i : ZMod n) + ((1 : ℤ) : ZMod n) := by
            have hk : ((lo i + 1 : ℤ) : ZMod n) = (lo i : ZMod n) + ((1 : ℤ) : ZMod n) := by
              push_cast
              ring
            rw [← hk]
            exact hh.symm
          exact (ne_add_int_one (by omega) (lo i : ZMod n)) hh'
        exact card_two hne.symm
      _ = 6 := by simp
  obtain ⟨x, hx⟩ : ∃ x : ZMod n, x ∉ V := by
    by_contra hc
    push Not at hc
    have : (Finset.univ : Finset (ZMod n)).card ≤ V.card :=
      Finset.card_le_card fun x _ => hc x
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨e, ?_⟩
  intro hte
  obtain ⟨hv, ht⟩ := hte
  obtain ⟨t, i, hti⟩ := hv x
  have hmemV : (e.conf t i).1 ∈ V := by
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hmem t i with h | h
    · rw [h]
      simp [Finset.mem_insert, Finset.mem_singleton]
    · rw [h]
      simp [Finset.mem_insert, Finset.mem_singleton]
  exact hx (by rw [← hti]; exact hmemV)

/-! ## The main theorem of the necessity direction -/

/-- **The three robots in cyclic order.** Three distinct nodes of a ring have a cyclic order:
their representatives `0 ≤ … < n` increase along it.  This lemma produces that order, with
integer lifts of the three positions. -/
lemma exists_cyclic_order {n : ℕ} [NeZero n] (x : Fin 3 → ZMod n)
    (hne : ∀ i j, i ≠ j → (x i).val ≠ (x j).val) :
    ∃ (p q r : Fin 3) (a b c : ℤ),
      p ≠ q ∧ q ≠ r ∧ r ≠ p ∧
      (a : ZMod n) = x p ∧ (b : ZMod n) = x q ∧ (c : ZMod n) = x r ∧
      0 ≤ a ∧ a < b ∧ b < c ∧ c < (n : ℤ) := by
  have key : ∀ (p q r : Fin 3), p ≠ q → q ≠ r → r ≠ p →
      ((x p).val < (x q).val → (x q).val < (x r).val →
        ∃ (a b c : ℤ), (a : ZMod n) = x p ∧ (b : ZMod n) = x q ∧ (c : ZMod n) = x r ∧
          0 ≤ a ∧ a < b ∧ b < c ∧ c < (n : ℤ)) := by
    intro p q r hpq hqr hrp h1 h2
    refine ⟨((x p).val : ℤ), ((x q).val : ℤ), ((x r).val : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · omega
    · omega
    · omega
    · have := ZMod.val_lt (x r)
      omega
  rcases lt_trichotomy (x 0).val (x 1).val with h01 | h01 | h01
  · rcases lt_trichotomy (x 0).val (x 2).val with h02 | h02 | h02
    · rcases lt_trichotomy (x 1).val (x 2).val with h12 | h12 | h12
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 0 1 2 (by decide) (by decide) (by decide) h01 h12
        exact ⟨0, 1, 2, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
      · exact absurd h12 (hne 1 2 (by decide))
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 0 2 1 (by decide) (by decide) (by decide) h02 h12
        exact ⟨0, 2, 1, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
    · exact absurd h02 (hne 0 2 (by decide))
    · rcases lt_trichotomy (x 1).val (x 2).val with h12 | h12 | h12
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 1 2 0 (by decide) (by decide) (by decide) h12 h02
        exact ⟨1, 2, 0, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
      · exact absurd h12 (hne 1 2 (by decide))
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 2 0 1 (by decide) (by decide) (by decide) h02 h01
        exact ⟨2, 0, 1, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
  · exact absurd h01 (hne 0 1 (by decide))
  · rcases lt_trichotomy (x 1).val (x 2).val with h12 | h12 | h12
    · rcases lt_trichotomy (x 0).val (x 2).val with h02 | h02 | h02
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 1 0 2 (by decide) (by decide) (by decide) h01 h02
        exact ⟨1, 0, 2, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
      · exact absurd h02 (hne 0 2 (by decide))
      · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 1 2 0 (by decide) (by decide) (by decide) h12 h02
        exact ⟨1, 2, 0, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩
    · exact absurd h12 (hne 1 2 (by decide))
    · obtain ⟨a, b, c, ha, hb, hc, h0, h4, h5, h6⟩ := key 2 1 0 (by decide) (by decide) (by decide) h12 h01
      exact ⟨2, 1, 0, a, b, c, by decide, by decide, by decide, ha, hb, hc, h0, h4, h5, h6⟩

/-- **The main theorem of the necessity direction (the report's Lemma 3.2 and Corollary 3.3),
in the form proved here.** Let `n ≥ 9` and let three robots stand on the ring of `n` nodes at
the integer positions `L 0 < L 1 < L 2` (the residues of which are their nodes), in the cyclic
order `rob 0`, `rob 1`, `rob 2`.  Suppose that the three *effective gaps* — the gaps between
consecutive robots diminished by the way in which the robots extend — are at least `2`; this is
the report's home-pair condition, and it holds whenever no robot is *sandwiched*, that is:
whenever no robot has both of its two neighbours in the cyclic order at distance exactly `2`
(see `exists_home_dirs`).

Then, whatever the algorithm, the scheduler has an execution in which the three robots stay
inside six nodes of the ring; since the ring has at least nine nodes, some node is never
visited, and the execution is therefore **not** a terminating exploration. -/
theorem no_terminating_exploration {n : ℕ} (hn : 9 ≤ n) (A : Algo Col) (c₀ : Cfg n Col)
    (rob : Fin 3 → Fin 3) (hrob : Function.Bijective rob)
    (L : Fin 3 → ℤ) (ext : Fin 3 → ℤ) (lo : Fin 3 → ℤ)
    (hL : ∀ j, (L j : ZMod n) = (c₀ (rob j)).1)
    (hlo : ∀ j, lo (rob j) = L j - 1 + ext j)
    (hext : ∀ j, 0 ≤ ext j ∧ ext j ≤ 1)
    (hg0 : 2 ≤ (L 1 - L 0) - ext 0 - (1 - ext 1))
    (hg1 : 2 ≤ (L 2 - L 1) - ext 1 - (1 - ext 2))
    (hg2 : 2 ≤ ((n : ℤ) - (L 2 - L 0)) - ext 2 - (1 - ext 0)) :
    ∃ e : Execution A c₀, ¬ TerminatingExploration e :=
  trap_cyclic hn A c₀ rob hrob L ext lo hL hlo hext hg0 hg1 hg2

/-! ## The trap, from a configuration of the ring -/

/-- **The main theorem of the necessity direction (the report's Lemma 3.2 and Corollary 3.3).**
Let `n ≥ 9` and let three robots stand on the ring of `n` nodes, no two of them on the same
node and no two of them on neighbouring nodes, and suppose that no robot is *sandwiched*, that
is: no robot has both of its two neighbours in the cyclic order at distance exactly `2`.  Then,
whatever the algorithm, the scheduler has an execution in which the three robots stay inside
six nodes of the ring; since the ring has at least nine nodes, some node is never visited, and
the execution is therefore **not** a terminating exploration.

This is the report's Lemma 3.2 and its Corollary 3.3, in the case in which no robot is
sandwiched. -/
theorem not_solvable_separated {n : ℕ} (hn : 9 ≤ n) (A : Algo Col) (c₀ : Cfg n Col)
    (hsep : ∀ i j, i ≠ j → (c₀ i).1 ≠ (c₀ j).1 ∧ (c₀ i).1 + 1 ≠ (c₀ j).1 ∧
      (c₀ i).1 - 1 ≠ (c₀ j).1)
    (hsand : ¬ ∃ i j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (c₀ j).1 = (c₀ i).1 + 2 ∧
      (c₀ k).1 = (c₀ i).1 - 2) :
    ∃ e : Execution A c₀, ¬ TerminatingExploration e := by
  have hn0 : NeZero n := ⟨by omega⟩
  have hone : ((1 : ℤ) : ZMod n) = 1 := int_one_eq_one
  have hone2 : ((2 : ℤ) : ZMod n) = 2 := by push_cast; simp
  have hn0' : ((n : ℤ) : ZMod n) = 0 := by
    push_cast
    simp
  -- the cyclic order of the three robots
  have hne : ∀ i j, i ≠ j → (c₀ i).1.val ≠ (c₀ j).1.val := by
    intro i j hij
    exact fun h => (hsep i j hij).1 (ZMod.val_injective n h)
  obtain ⟨p, q, r, a, b, c, hpq, hqr, hrp, hpa, hqb, hrc, ha0, hab, hbc, hcn⟩ :=
    exists_cyclic_order (fun i => (c₀ i).1) hne
  -- the map that reads the robots in the cyclic order
  have hrob : Function.Bijective (fun j : Fin 3 => if j = 0 then p else if j = 1 then q else r) := by
    have hinj : Function.Injective
        (fun j : Fin 3 => if j = 0 then p else if j = 1 then q else r) := by
      intro j1 j2 he
      fin_cases j1 <;> fin_cases j2 <;> simp_all
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let rob : Fin 3 → Fin 3 := fun j => if j = 0 then p else if j = 1 then q else r
  -- the lifts of the three positions
  let L : Fin 3 → ℤ := fun j => if j = 0 then a else if j = 1 then b else c
  have hL0 : L 0 = a := by simp [L]
  have hL1 : L 1 = b := by simp [L]
  have hL2 : L 2 = c := by simp [L]
  have hLpos : 0 ≤ L 0 ∧ L 0 < L 1 ∧ L 1 < L 2 ∧ L 2 < (n : ℤ) := by
    simp only [hL0, hL1, hL2]
    omega
  have hLcast : ∀ j, (L j : ZMod n) = (c₀ (rob j)).1 := by
    intro j
    fin_cases j <;> simp [L, rob, hpa, hqb, hrc]
  -- the separation, in terms of the lifts
  have hsep01 : (L 0 : ZMod n) ≠ (L 1 : ZMod n) ∧ (L 0 : ZMod n) + 1 ≠ (L 1 : ZMod n) ∧
      (L 0 : ZMod n) - 1 ≠ (L 1 : ZMod n) := by
    rw [hLcast 0, hLcast 1]
    exact hsep (rob 0) (rob 1) (by simpa [rob] using hpq)
  have hsep12 : (L 1 : ZMod n) ≠ (L 2 : ZMod n) ∧ (L 1 : ZMod n) + 1 ≠ (L 2 : ZMod n) ∧
      (L 1 : ZMod n) - 1 ≠ (L 2 : ZMod n) := by
    rw [hLcast 1, hLcast 2]
    exact hsep (rob 1) (rob 2) (by simpa [rob] using hqr)
  have hsep20 : (L 2 : ZMod n) ≠ (L 0 : ZMod n) ∧ (L 2 : ZMod n) + 1 ≠ (L 0 : ZMod n) ∧
      (L 2 : ZMod n) - 1 ≠ (L 0 : ZMod n) := by
    rw [hLcast 2, hLcast 0]
    exact hsep (rob 2) (rob 0) (by simpa [rob] using hrp)
  -- the three gaps are at least two
  have hd0ge : 2 ≤ L 1 - L 0 := by
    by_contra h
    have hpos : 0 < L 1 - L 0 := Int.sub_pos.mpr (by omega)
    have h1 : L 1 - L 0 = 1 := by omega
    have h2 : L 1 = 1 + L 0 := by omega
    have hkey : (L 1 : ZMod n) = (L 0 : ZMod n) + 1 := by
      rw [h2, Int.cast_add, hone]
      ring
    exact hsep01.2.1 hkey.symm
  have hd1ge : 2 ≤ L 2 - L 1 := by
    by_contra h
    have hpos : 0 < L 2 - L 1 := Int.sub_pos.mpr (by omega)
    have h1 : L 2 - L 1 = 1 := by omega
    have h2 : L 2 = 1 + L 1 := by omega
    have hkey : (L 2 : ZMod n) = (L 1 : ZMod n) + 1 := by
      rw [h2, Int.cast_add, hone]
      ring
    exact hsep12.2.1 hkey.symm
  have hd2ge : 2 ≤ (n : ℤ) - (L 2 - L 0) := by
    by_contra h
    have hpos : 0 < (n : ℤ) - (L 2 - L 0) := by
      have h3 : L 2 - L 0 < (n : ℤ) := by omega
      omega
    have h1 : (n : ℤ) - (L 2 - L 0) = 1 := by omega
    have h4 : L 0 = L 2 + 1 - (n : ℤ) := by omega
    have hkey : (L 0 : ZMod n) = (L 2 : ZMod n) + 1 := by
      have h5 : (L 0 : ZMod n) = ((L 2 + 1 - (n : ℤ) : ℤ) : ZMod n) := by
        rw [h4]
      rw [h5, Int.cast_sub, Int.cast_add, hone, hn0']
      ring
    exact hsep20.2.1 hkey.symm
  -- no two gaps are `2`: no robot is sandwiched
  have hn02 : ¬ (L 1 - L 0 = 2 ∧ L 2 - L 1 = 2) := by
    rintro ⟨h0, h1⟩
    have h2 : L 2 = 2 + L 1 := by omega
    have h3 : L 1 = 2 + L 0 := by omega
    have hkey : (c₀ (rob 2)).1 = (c₀ (rob 1)).1 + 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h2
      rw [← hLcast 2, ← hLcast 1, h6, Int.cast_add, hone2]
      ring
    have hkey2 : (c₀ (rob 0)).1 = (c₀ (rob 1)).1 - 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h3
      rw [← hLcast 0, ← hLcast 1, h6, Int.cast_add, hone2]
      ring
    have hne1 : rob 2 ≠ rob 1 := by
      simpa [rob] using hqr.symm
    have hne2 : rob 0 ≠ rob 1 := by
      simpa [rob] using hpq
    have hne3 : rob 2 ≠ rob 0 := by
      simpa [rob] using hrp
    exact hsand ⟨rob 1, rob 2, rob 0, hne1, hne2, hne3, hkey, hkey2⟩
  have hn12 : ¬ (L 2 - L 1 = 2 ∧ (n : ℤ) - (L 2 - L 0) = 2) := by
    rintro ⟨h1, h2⟩
    have h3 : L 2 = 2 + L 1 := by omega
    have h4 : L 0 = L 2 + 2 - (n : ℤ) := by omega
    have hkey : (c₀ (rob 0)).1 = (c₀ (rob 2)).1 + 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h4
      rw [← hLcast 0, ← hLcast 2, h6, Int.cast_sub, Int.cast_add, hone2, hn0']
      ring
    have hkey2 : (c₀ (rob 1)).1 = (c₀ (rob 2)).1 - 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h3
      rw [← hLcast 1, ← hLcast 2, h6, Int.cast_add, hone2]
      ring
    have hne1 : rob 0 ≠ rob 2 := by
      simpa [rob] using hrp.symm
    have hne2 : rob 1 ≠ rob 2 := by
      simpa [rob] using hqr
    have hne3 : rob 0 ≠ rob 1 := by
      simpa [rob] using hpq
    exact hsand ⟨rob 2, rob 0, rob 1, hne1, hne2, hne3, hkey, hkey2⟩
  have hn20 : ¬ ((n : ℤ) - (L 2 - L 0) = 2 ∧ L 1 - L 0 = 2) := by
    rintro ⟨h2, h0⟩
    have h4 : L 0 = L 2 + 2 - (n : ℤ) := by omega
    have h3 : L 1 = 2 + L 0 := by omega
    have hkey : (c₀ (rob 1)).1 = (c₀ (rob 0)).1 + 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h3
      rw [← hLcast 1, ← hLcast 0, h6, Int.cast_add, hone2]
      ring
    have hkey2 : (c₀ (rob 2)).1 = (c₀ (rob 0)).1 - 2 := by
      have h6 := congrArg (fun z : ℤ => (z : ZMod n)) h4
      rw [← hLcast 2, ← hLcast 0, h6, Int.cast_sub, Int.cast_add, hone2, hn0']
      ring
    have hne1 : rob 1 ≠ rob 0 := by
      simpa [rob] using hpq.symm
    have hne2 : rob 2 ≠ rob 0 := by
      simpa [rob] using hrp
    have hne3 : rob 1 ≠ rob 2 := by
      simpa [rob] using hqr
    exact hsand ⟨rob 0, rob 1, rob 2, hne1, hne2, hne3, hkey, hkey2⟩
  -- the home pairs
  obtain ⟨ext0, ext1, ext2, hb0, hb1, hb2, hb3, hb4, hb5, hg0, hg1, hg2⟩ :=
    exists_home_dirs hd0ge hd1ge hd2ge (by omega) ⟨hn02, hn12, hn20⟩
  let ext : Fin 3 → ℤ := fun j => if j = 0 then ext0 else if j = 1 then ext1 else ext2
  let lo : Fin 3 → ℤ := fun i =>
    if i = p then L 0 - 1 + ext 0 else if i = q then L 1 - 1 + ext 1 else L 2 - 1 + ext 2
  have hext : ∀ j, 0 ≤ ext j ∧ ext j ≤ 1 := by
    intro j
    fin_cases j <;> simp [ext] <;> omega
  have hlo : ∀ j, lo (rob j) = L j - 1 + ext j := by
    intro j
    fin_cases j <;> simp [lo, rob, ext] <;> omega
  have hhg0 : 2 ≤ (L 1 - L 0) - ext 0 - (1 - ext 1) := by
    simp [ext]
    exact hg0
  have hhg1 : 2 ≤ (L 2 - L 1) - ext 1 - (1 - ext 2) := by
    simp [ext]
    exact hg1
  have hhg2 : 2 ≤ ((n : ℤ) - (L 2 - L 0)) - ext 2 - (1 - ext 0) := by
    simp [ext]
    exact hg2
  exact trap_cyclic hn A c₀ rob hrob L ext lo hLcast hlo hext hhg0 hhg1 hhg2

end MobilityMatters.Theorems.RingStarts

#print axioms MobilityMatters.Theorems.RingStarts.not_solvable_separated
#print axioms MobilityMatters.Theorems.RingStarts.no_terminating_exploration
