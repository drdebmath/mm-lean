module

public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Common.Async

@[expose] public section

/-!
# Exploration-odd under ASYNC: the model, the rule table, and the counterexample of the report

**Linkage to the survey (artifact audit, hub task 330).**  Class: a (partial) result in its own
model, no bridge, no user (only the root imports it).  Record: the open question
`oblivious-exploration/ring/open/content-358440dd8bf460b00e4ced01701fd9a9776b2336f8e86427421d730de76cd5ab` (`open_ring_oblivious_exploration_0`: can four
robots explore and stop on every odd ring under ASYNC? posed in [Lamani2010Ring]); the counterexample
refutes the algorithm Exploration-odd of [Lamani2010Ring] under ASYNC, it does not answer the
question for every algorithm, and it is not stated over the generated model.  Theorem 1 of the
report (the counterexample execution is fair, final, and visits only `1, …, 8`) is **not
formalised**: the file holds the model, the rule table, the six configurations (with the
one-move lemmas `c1_eq` … `c5_eq`) and two event streams.  `counterEvents` is the hand-checked
sequence: fifteen events, then *Look* events only, so it is not fair as it stands.  `fairEvents`
agrees with `counterEvents` before time `15` and then runs the round-robin `contEvent` (every
robot does *Look*, *Compute*, *Move* in turn).  The only theorem about either stream is
`counterFair`: `fairEvents` satisfies `Async.Fair`.  It is a statement about the event stream
alone; no theorem computes the states of the execution (`state`), so that the execution reaches
`C_5`, is final there and visits only `1, …, 8` is not proved.

This file is a **partial** formalisation of `proof/ring-odd-four-async.md` (*Four oblivious
robots on odd rings under ASYNC: terminating exploration*), namely of **Theorem 1** of that
report:

> **Theorem 1.** For every odd `n ≥ 13`, Exploration-odd (with either reading of line 23)
> does not solve terminating exploration under ASYNC.  There is a fair ASYNC execution, from a
> start without towers, that reaches a final configuration after visiting only the nodes
> `1, …, 8`.

The referee of the report (`proof/ring-odd-four-async-review.md`, §4) replayed the execution
by hand and with an independent simulator, for `n = 13, …, 25` and under both readings of
line 23 of Algorithm 6 of the paper.

## What this file contains

The items below are definitions unless a lemma is named; the Correspondence table gives the
status of each name.

* **The model** of the report (§1): an anonymous, unoriented ring of `n` nodes, four oblivious
  robots, the whole ring visible with global weak multiplicity detection, and the ASYNC
  semantics with instantaneous moves and **stale** moves.
* **The rule table** of *Exploration-odd* (Lamani, Potop-Butucaru and Tixeuil 2010, appendix A,
  Algorithms 5-8), transcribed from `search/ring-odd-async/paper.py` of the report with the
  interpretation choices of §3 of the report: `rule` is a function from a configuration and a
  node to a decision, and it is *the* rule of the paper (Phase 1 in a symmetric configuration,
  Phase 1 in an asymmetric configuration, Phase 2 for the A-tower-plan, and Phase 3 when there
  is a tower).  The flag `lit` switches between the two readings of line 23.
* **The six configurations** of the counterexample of the report, `C_0 = {1, 4, 5, 8}`,
  `C_1 = {1, 3, 5, 8}`, `C_2 = {1, 3, 6, 8}`, `C_3 = {2, 3, 6, 8}`, `C_4 = {2, 2, 6, 8}` and
  `C_5 = {2, 2, 7, 8}`, and the fact that each of them is obtained from the previous one by
  moving a single robot (`c1_eq` … `c5_eq`).
* **The ASYNC semantics**: it is the one of the **shared layer**,
  `MobilityMatters/Common/Async.lean`: an event is the *Look* of a robot (which takes a
  snapshot of the view), the end of its *Compute* (which changes its light and its internal
  state and makes it hold the action), or its *Move* (which executes the action the robot
  holds, even when it is stale); `Final` is the condition that no robot holds an action and
  every robot decides to stay; `Visited` and `Fair` are the usual conditions.  What this
  file adds is the **model** of the ring: the system `ringSystem` and the algorithm
  `ringAlgorithm` (the rule table).
* **The counterexample itself**: the sequence of events of the hand-checked execution
  (`counterEvents`, with the three stale moves of the report) and the sequence of
  configurations it goes through (`counterConf`).

## What this file does *not* prove (yet)

The verification of the counterexample itself is **not** finished: the lemmas that compute the
decision of the rule at each of the six configurations, the computation of the state of the
execution at each time, and Theorem 1 itself are still missing.  The pieces that are in place
are the model, the rule table, the configurations and the semantics; the missing part is the
*evaluation* of the rule at the six configurations and the step-by-step computation of the
execution.

## Correspondence

| the report `proof/ring-odd-four-async.md` | Lean | status |
|---|---|---|
| §1, the model: an unoriented ring, four oblivious robots, global weak multiplicity detection | `Config`, `occ`, `view` | defined |
| §1, the rule table of Algorithms 5-8 (`search/ring-odd-async/paper.py`) | `rule`, `phase1sym`, `phase1asym`, `phase2a`, `phase3` | defined |
| §1, ASYNC with instantaneous moves, stale moves, fairness | `ringSystem`, `ringAlgorithm`, `Event`, `AState`, `state`, `Fair` (the semantics is the shared layer's, `Common/Async.lean`) | defined |
| §1, terminating exploration | `Final`, `Visited` | defined |
| §4.2, the six configurations of the counterexample | `c0` … `c5`, `c1_eq` … `c5_eq` | `c0` … `c5` defined; `c1_eq` … `c5_eq` proved |
| §4.2, the events of the hand-checked execution | `counterEvents`, `counterConf`, `counterPend`, `counterExec` | definitions only (nothing is proved about them; `counterPend`, `counterExec` and `counterConf` are used by no theorem or other declaration) |
| §4.2, "after that every robot completes null cycles forever, so the execution is fair" | `contEvent`, `fairEvents`, `counterFair` | `contEvent`, `fairEvents` defined (`fairEvents` is `counterEvents` before time `15`, then the round-robin); `counterFair` proved: the event stream `fairEvents` is `Async.Fair` |
| §4.2, the start `C_0` has no tower | `c0_inj`, `c0_no_tower` | proved |
| (no counterpart in the report) | `rule_same_node` | proved; it is a rewrite along `c i = c j` and says nothing about the rule |
| §4.2, Theorem 1: the decision of the rule at each step | -- | **not formalised** |
| §4.2, Theorem 1: the state of the execution at each step | -- | **not formalised** |
| §4.2, Theorem 1: the execution ends in a final configuration and visits only `1, …, 8` | -- | **not formalised** (the fairness of the event stream is the row `counterFair` above) |
| §4.1, the SSYNC counterexample to the literal line 23 | -- | not formalised |
| §4.3, Lemmas 2 and 3 (persistence, the partner map) | -- | not formalised |
-/

namespace MobilityMatters.Theorems.RingOddFourAsync

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MobilityMatters.Graphs
open MobilityMatters.Common

variable {n : ℕ} [NeZero n]

/-! ## The model -/

/-- A configuration of the four robots: where each of them stands.  The robots are anonymous
and oblivious; they are labelled here only so that one can follow them along an execution. -/
abbrev Config (n : ℕ) := Fin 4 → Fin n

/-- The number of robots on the node `x`.  A robot's view is the whole ring with *global weak
multiplicity detection*, so this number is all that a robot knows about `x`. -/
def occ (c : Config n) (x : Fin n) : ℕ := (Finset.univ.filter fun i => c i = x).card

/-- The nodes that hold at least one robot.  It is the image of the four robots, so it has at
most four elements and everything about it is computable. -/
def siteFinset (c : Config n) : Finset (Fin n) := (Finset.univ : Finset (Fin 4)).image c

/-- The nodes that hold at least two robots (the towers). -/
def towers (c : Config n) : Finset (Fin n) := (siteFinset c).filter fun x => 2 ≤ occ c x

/-- The view of the robot standing at `x`: the number of robots on the node `k` steps clockwise
from `x`, for every `k`.  The view is the whole ring; the robot has no orientation, so it
cannot tell `k` from `-k`. -/
def view (c : Config n) (x : Fin n) : Fin n → ℕ := fun k => occ c (ringStep n x k.val)

/-- A node holds a robot exactly when it is one of the four positions. -/
lemma occ_ne_zero_iff {c : Config n} {x : Fin n} : occ c x ≠ 0 ↔ ∃ i : Fin 4, c i = x := by
  constructor
  · intro h
    by_cases hex : ∃ i : Fin 4, c i = x
    · exact hex
    · exfalso
      have hempty : (Finset.univ.filter fun j => c j = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun j hj hjx => hex ⟨j, hjx⟩)
      have hcard : (Finset.univ.filter fun j => c j = x).card = 0 := Finset.card_eq_zero.mpr hempty
      unfold occ at h
      omega
  · rintro ⟨i, hi⟩
    have hmem : i ∈ (Finset.univ.filter fun j => c j = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hcard : (Finset.univ.filter fun j => c j = x).card ≥ 1 :=
      Finset.card_pos.mpr (Exists.intro i hmem)
    unfold occ
    omega

/-- A node holds a robot exactly when it is one of the four positions. -/
lemma mem_siteFinset_iff {c : Config n} {x : Fin n} : x ∈ siteFinset c ↔ ∃ i : Fin 4, c i = x := by
  simp [siteFinset, Finset.mem_image]

/-- What a robot decides to do after looking. -/
inductive Dec where
  /-- stay where it is -/
  | stay
  /-- move to the clockwise neighbour -/
  | plus
  /-- move to the counterclockwise neighbour -/
  | minus
  deriving DecidableEq, Repr

/-- The node a robot reaches with a decision. -/
def target (n : ℕ) (x : Fin n) : Dec → Fin n
  | .stay => x
  | .plus => ringNext n x
  | .minus => ringPrev n x

/-! ### Holes: the gaps between the occupied nodes -/

/-- The set of lengths of the holes that start at `x` in the clockwise direction: `k` is in the
set when the node `k` steps clockwise from `x` holds a robot. -/
def holeSet (c : Config n) (x : Fin n) : Finset ℕ :=
  (Finset.range n).filter fun k => 0 < k ∧ occ c (ringStep n x k) ≠ 0

/-- The set of lengths of the holes that start at `x` in the counterclockwise direction. -/
def holeSetB (c : Config n) (x : Fin n) : Finset ℕ :=
  (Finset.range n).filter fun k => 0 < k ∧ occ c (ringStep n x (n - k)) ≠ 0

/-- The length of the hole that starts at `x` in the clockwise direction: the number of empty
nodes between `x` and the next occupied node.  It is `0` when `x` is the only occupied node. -/
def holeFwd (c : Config n) (x : Fin n) : ℕ :=
  if hs : (holeSet c x).Nonempty then (holeSet c x).min' hs else 0

/-- The length of the hole that starts at `x` in the counterclockwise direction. -/
def holeBwd (c : Config n) (x : Fin n) : ℕ :=
  if hs : (holeSetB c x).Nonempty then (holeSetB c x).min' hs else 0

/-- The next occupied node in the clockwise direction from `x`. -/
def nextFwd (c : Config n) (x : Fin n) : Fin n := ringStep n x (holeFwd c x)

/-- The next occupied node in the counterclockwise direction from `x`. -/
def prevFwd (c : Config n) (x : Fin n) : Fin n := ringStep n x (n - holeBwd c x)

/-- The length of the hole that starts at `x` in the clockwise direction is the least `k` in
`holeSet c x`. -/
lemma holeFwd_eq {c : Config n} {x : Fin n} {k : ℕ} (hk1 : k ∈ holeSet c x)
    (hk2 : ∀ j ∈ holeSet c x, k ≤ j) : holeFwd c x = k := by
  have hs : (holeSet c x).Nonempty := Exists.intro k hk1
  unfold holeFwd
  rw [dite_eq_left hs]
  have hmem : (holeSet c x).min' hs ∈ holeSet c x := Finset.min'_mem _ hs
  have hle : (holeSet c x).min' hs ≤ k := Finset.min'_le _ _ hk1
  have h3 := hk2 ((holeSet c x).min' hs) hmem
  omega

/-- The length of the hole that starts at `x` in the counterclockwise direction is the least
`k` in `holeSetB c x`. -/
lemma holeBwd_eq {c : Config n} {x : Fin n} {k : ℕ} (hk1 : k ∈ holeSetB c x)
    (hk2 : ∀ j ∈ holeSetB c x, k ≤ j) : holeBwd c x = k := by
  have hs : (holeSetB c x).Nonempty := Exists.intro k hk1
  unfold holeBwd
  rw [dite_eq_left hs]
  have hmem : (holeSetB c x).min' hs ∈ holeSetB c x := Finset.min'_mem _ hs
  have hle : (holeSetB c x).min' hs ≤ k := Finset.min'_le _ _ hk1
  have h3 := hk2 ((holeSetB c x).min' hs) hmem
  omega

/-- When the hole that starts at `x` in the clockwise direction is not empty, the next occupied
node is at the end of the hole. -/
lemma nextFwd_eq {c : Config n} {x : Fin n} {k : ℕ} (hk1 : k ∈ holeSet c x)
    (hk2 : ∀ j ∈ holeSet c x, k ≤ j) : nextFwd c x = ringStep n x k := by
  unfold nextFwd
  rw [holeFwd_eq hk1 hk2]

/-- When the hole that starts at `x` in the counterclockwise direction is not empty, the next
occupied node in that direction is at the end of the hole. -/
lemma prevFwd_eq {c : Config n} {x : Fin n} {k : ℕ} (hk1 : k ∈ holeSetB c x)
    (hk2 : ∀ j ∈ holeSetB c x, k ≤ j) : prevFwd c x = ringStep n x (n - k) := by
  unfold prevFwd
  rw [holeBwd_eq hk1 hk2]

/-- The number of a node given as a literal. -/
@[simp] lemma fin_val_mk {n : ℕ} {k : ℕ} {hk : k < n} : (⟨k, hk⟩ : Fin n).val = k := rfl

/-- The value of the node `k` steps clockwise from `x`, when there is no wrap around. -/
lemma ringStep_val {x : Fin n} {k : ℕ} (hk : x.val + k < n) : (ringStep n x k).val = x.val + k := by
  show (x.val + k) % n = x.val + k
  exact Nat.mod_eq_of_lt hk

/-- The value of the node `k` steps clockwise from the node `a`, given by its number. -/
lemma ringStep_val' {a k : ℕ} (ha : a < n) (hk : a + k < n) :
    (ringStep n ⟨a, ha⟩ k).val = a + k := by
  have h1 : (⟨a, ha⟩ : Fin n).val + k < n := by
    show a + k < n
    omega
  rw [ringStep_val h1]

/-! ### The cyclic structure of a configuration -/

/-- The occupied nodes of a configuration, in clockwise order, and the lengths of the holes
between them.  The first node is the smallest one; the structure is repeated in the
degenerate cases (fewer than four occupied nodes), which the rule never uses. -/
structure Cyc (c : Config n) where
  /-- the occupied nodes, in clockwise order, the first one being the smallest -/
  p : Fin 4 → Fin n
  /-- `g i` is the length of the hole between `p i` and `p (i+1)` -/
  g : Fin 4 → ℕ

/-- The smallest occupied node of a configuration (there is always one: the four robots are
somewhere). -/
def minSite (c : Config n) : Fin n :=
  (siteFinset c).min' (Exists.intro (c 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))

/-- The cyclic structure of a configuration. -/
def cyc (c : Config n) : Cyc c :=
  let m : Fin n := minSite c
  let p1 : Fin n := nextFwd c m
  let p2 : Fin n := nextFwd c p1
  let p3 : Fin n := nextFwd c p2
  { p := fun i => match i with
      | 0 => m
      | 1 => p1
      | 2 => p2
      | 3 => p3
    g := fun i => match i with
      | 0 => holeFwd c m
      | 1 => holeFwd c p1
      | 2 => holeFwd c p2
      | 3 => holeFwd c p3 }

/-- The index of the node `x` in the cyclic structure, when `x` is one of the four occupied
nodes. -/
def cycIndex {c : Config n} (cyc : Cyc c) (x : Fin n) : Option (Fin 4) :=
  if x = cyc.p 0 then some 0
  else if x = cyc.p 1 then some 1
  else if x = cyc.p 2 then some 2
  else if x = cyc.p 3 then some 3
  else none

/-- The successor of an index of the cyclic structure, cyclically. -/
def succ4 (i : Fin 4) : Fin 4 := ⟨(i.val + 1) % 4, by omega⟩

/-- The successor of the successor of an index, cyclically. -/
def succ42 (i : Fin 4) : Fin 4 := ⟨(i.val + 2) % 4, by omega⟩

/-- The successor of the successor of the successor of an index, cyclically. -/
def succ43 (i : Fin 4) : Fin 4 := ⟨(i.val + 3) % 4, by omega⟩

/-! ### Phase 1 in a symmetric configuration -/

/-- A configuration is symmetric when two opposite holes have the same length: then the four
robots form two twin pairs, and the two other holes (the *side holes*) separate them. -/
def isSym (cyc : Cyc c) : Prop := cyc.g 1 = cyc.g 3 ∨ cyc.g 0 = cyc.g 2

/-- The twin of the node `p i`: the length of the hole between them, and whether the twin is the
next node in clockwise order. -/
def twin (cyc : Cyc c) (i : Fin 4) : ℕ × Bool :=
  if cyc.g 1 = cyc.g 3 then
    match i with
    | 0 => (cyc.g 0, true)
    | 1 => (cyc.g 0, false)
    | 2 => (cyc.g 2, true)
    | 3 => (cyc.g 2, false)
  else
    match i with
    | 0 => (cyc.g 3, false)
    | 1 => (cyc.g 1, true)
    | 2 => (cyc.g 1, false)
    | 3 => (cyc.g 3, true)

/-- The three parameters of Phase 1 in a symmetric configuration: `E` is the length of the hole
of the even twin pair, `O` the length of the hole of the odd twin pair, and `c` the length of a
side hole. -/
def symParams (cyc : Cyc c) : ℕ × ℕ × ℕ :=
  if cyc.g 1 = cyc.g 3 then
    (if cyc.g 0 % 2 = 0 then cyc.g 0 else cyc.g 2, if cyc.g 0 % 2 = 0 then cyc.g 2 else cyc.g 0,
      cyc.g 1)
  else
    (if cyc.g 1 % 2 = 0 then cyc.g 1 else cyc.g 3, if cyc.g 1 % 2 = 0 then cyc.g 3 else cyc.g 1,
      cyc.g 0)

/-- What Phase 1 prescribes to the even pair and to the odd pair of a symmetric configuration:
`some true` means "move towards the twin", `some false` means "move away from the twin", and
`none` means "stay". -/
def symInstr (lit : Bool) (cyc : Cyc c) : Option Bool × Option Bool :=
  let (E, O, cc) := symParams cyc
  if h1 : E = 2 ∧ cc = 1 then (some true, none)
  else if h2 : E = O + 1 then
    if h3 : cc % 2 = 0 then (some (E > 2), none)
    else if h4 : cc ≠ 1 then (none, some false)
    else (some true, none)
  else
    ((if h5 : E > 2 then (if h6 : cc = 1 then some true else none)
      else (if h7 : lit then (if h8 : cc ≠ 1 then some false else none) else none)),
      (if h9 : cc ≠ 1 then some false else none))

/-- Phase 1 of Exploration-odd in a symmetric configuration. -/
def phase1sym (lit : Bool) (cyc : Cyc c) (i : Fin 4) : Dec :=
  let (hole, nextIsTwin) := twin cyc i
  let (instrA, instrB) := symInstr lit cyc
  let instr := if hole % 2 = 0 then instrA else instrB
  match instr with
  | none => .stay
  | some inward =>
    if inward then (if nextIsTwin then .plus else .minus) else (if nextIsTwin then .minus else .plus)

/-! ### Phase 1 in an asymmetric configuration -/

/-- The indices of the holes of minimal length. -/
def minHoles (cyc : Cyc c) : List (Fin 4) :=
  let d := min (cyc.g 0) (min (cyc.g 1) (min (cyc.g 2) (cyc.g 3)))
  [0, 1, 2, 3].filter fun j => cyc.g j = d

/-- Phase 1 of Exploration-odd in an asymmetric configuration. -/
def phase1asym (cyc : Cyc c) (i : Fin 4) : Dec :=
  let d := min (cyc.g 0) (min (cyc.g 1) (min (cyc.g 2) (cyc.g 3)))
  let block3 (b : Fin 4) : Dec :=
    -- the block of three is (p b, p (succ4 b), p (succ42 b)); the lone robot is p (succ43 b)
    if h : d > 1 then
      if i = b then .plus else if i = succ42 b then .minus else .stay
    else
      let x := cyc.g (succ42 b)
      let y := cyc.g (succ43 b)
      if h2 : min x y ≥ 3 then
        if i = succ43 b then (if x < y then .minus else .plus) else .stay
      else .stay
  match minHoles cyc with
  | [j] =>
    -- the block is (p j, p (succ4 j)); the two lone robots are p (succ42 j) and p (succ43 j)
    if cyc.g (succ4 j) < cyc.g (succ43 j) then
      if i = succ42 j then .minus else .stay
    else
      if i = succ43 j then .plus else .stay
  | [j, k] =>
    if k = succ4 j then block3 j
    else if j = succ4 k then block3 k
    else .stay
  | _ => .stay

/-! ### Phase 2: the A-tower-plan -/

/-- The index of the first robot of the block of three consecutive occupied nodes that has a
lone robot at distance two, if there is one. -/
def aPlanIdx (cyc : Cyc c) : Option (Fin 4) :=
  let test (b : Fin 4) : Bool :=
    decide (cyc.g b = 1 ∧ cyc.g (succ4 b) = 1 ∧
      (cyc.g (succ42 b) = 2 ∨ cyc.g (succ43 b) = 2))
  if h : test 0 then some 0
  else if h : test 1 then some 1
  else if h : test 2 then some 2
  else if h : test 3 then some 3
  else none

/-- Phase 2 of Exploration-odd in the A-tower-plan: the middle robot of the block of three
moves towards the end that has no robot at distance two beyond it. -/
def phase2a (cyc : Cyc c) (i : Fin 4) : Dec :=
  match aPlanIdx cyc with
  | none => .stay
  | some b =>
    if i = succ4 b then (if cyc.g (succ42 b) = 2 then .minus else .plus) else .stay

/-! ### Phase 3: the configuration has a tower -/

/-- The node of the tower, when there is one. -/
def towerNode (c : Config n) : Fin n :=
  if hs : (towers c).Nonempty then (towers c).min' hs else minSite c

/-- The direction in which the robot at `x` approaches the node `T` along a shortest path. -/
def towardT (n : ℕ) (T x : Fin n) : Dec :=
  if cycleDist n (ringNext n x) T < cycleDist n x T then .plus else .minus

/-- The direction in which the robot at `x` moves away from the node `T`. -/
def awayT (n : ℕ) (T x : Fin n) : Dec :=
  match towardT n T x with
  | .plus => .minus
  | _ => .plus

/-- The "guide" of a tower: the direction `g` in which the pattern "empty, robot, empty,
robot" stands at distance `1, 2, 3, 4` from the tower.  As in the transcription, the
counterclockwise guide has priority. -/
def guideSign (c : Config n) (T : Fin n) : Option (Fin n) :=
  let p1 : Prop := occ c (ringStep n T 1) = 0 ∧ occ c (ringStep n T 2) = 1 ∧
    occ c (ringStep n T 3) = 0 ∧ occ c (ringStep n T 4) = 1
  let p2 : Prop := occ c (ringStep n T (n - 1)) = 0 ∧ occ c (ringStep n T (n - 2)) = 1 ∧
    occ c (ringStep n T (n - 3)) = 0 ∧ occ c (ringStep n T (n - 4)) = 1
  if p2 then some ⟨n - 1, by have := NeZero.pos n; omega⟩ else if p1 then some 1 else none

/-- Phase 3 of Exploration-odd: the configuration has a tower.  The robots that are not
on the tower node are the *singles*. -/
def phase3 (c : Config n) (x : Fin n) : Dec :=
  if h : (siteFinset c).card = 3 then
    let T : Fin n := towerNode c
    if x = T then .stay
    else if ¬ (∃ i, c i = x ∧ c i ≠ T) then .stay
    else
      let d := cycleDist n T x
      if d = 1 then .stay
      else if ∃ i, c i ≠ T ∧ cycleDist n T (c i) = 1 then
        -- move towards the tower, through the hole we share
        if nextFwd c x = T then .plus else .minus
      else
        match guideSign c T with
        | some g =>
          if d ≠ 2 ∧ occ c (ringStep n x (if g = 1 then n - 1 else 1)) = 0 then
            (if g = 1 then .minus else .plus)
          else .stay
        | none =>
          if d = 2 then
            if occ c (ringNext n x) ≠ 0 ∨ occ c (ringPrev n x) ≠ 0 then towardT n T x
            else awayT n T x
          else if ¬ (∃ i, c i ≠ T ∧ cycleDist n T (c i) = 2) then
            if occ c (ringNext n x) = 0 ∧ occ c (ringPrev n x) = 0 ∧ d ≠ (n - 1) / 2 then
              awayT n T x
            else .stay
          else .stay
  else .stay

/-! ### The rule table -/

/-- **The rule table of Exploration-odd.**  `rule lit c x` is the decision of the algorithm for
a robot standing at the node `x` of the configuration `c`.  The flag `lit` is the reading of
line 23 of Algorithm 6: `false` is the reading the proofs of Lemmas 6 and 8 of the paper
describe (only the odd pair moves when the even pair's hole is `2`), and `true` is the
reading of the printed pseudo-code. -/
def rule (lit : Bool) (c : Config n) (x : Fin n) : Dec :=
  if htw : (towers c).Nonempty then phase3 c x
  else
    let cyc := cyc c
    if h1 : cyc.g 1 = cyc.g 3 then
      match cycIndex cyc x with
      | some i => phase1sym lit cyc i
      | none => .stay
    else if h2 : cyc.g 0 = cyc.g 2 then
      match cycIndex cyc x with
      | some i => phase1sym lit cyc i
      | none => .stay
    else if hplan : aPlanIdx cyc ≠ none then
      match cycIndex cyc x with
      | some i => phase2a cyc i
      | none => .stay
    else
      match cycIndex cyc x with
      | some i => phase1asym cyc i
      | none => .stay

/-! ### The hole between two robots -/

/-- **The hole between two consecutive robots.**  Suppose the robot `i` is at the node
`a` and the robot `j` at the node `b`, with `a` before `b` in the numbering, and that no other
robot stands strictly between them.  Then the hole that starts at `a` in the clockwise
direction has length `b - a`. -/
lemma holeFwd_of {c : Config n} {i j : Fin 4} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hi : c i = ⟨a, ha⟩) (hj : c j = ⟨b, hb⟩) (hij : i ≠ j) (hab : a < b)
    (hnone : ∀ k : Fin 4, ¬ (a < (c k).val ∧ (c k).val < b))
    (hlt : b - a < n) : holeFwd c ⟨a, ha⟩ = b - a := by
  refine holeFwd_eq (c := c) ?_ ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · have hval : (ringStep n ⟨a, ha⟩ (b - a)).val = b := by
        rw [ringStep_val' (by omega) (by omega), Nat.add_sub_cancel' (by omega)]
      have hnode : ringStep n ⟨a, ha⟩ (b - a) = ⟨b, hb⟩ := Fin.ext hval
      rw [hnode]
      exact ⟨by omega, occ_ne_zero_iff.mpr ⟨j, hj⟩⟩
  · intro m hm
    have hm1 : 0 < m := (Finset.mem_filter.mp hm).2.1
    have hm2 : occ c (ringStep n ⟨a, ha⟩ m) ≠ 0 := (Finset.mem_filter.mp hm).2.2
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ := occ_ne_zero_iff.mp hm2
    have hval : (ringStep n ⟨a, ha⟩ m).val = a + m := ringStep_val' (by omega) (by omega)
    have hkv : (c k).val = a + m := by
      have h1 := congrArg Fin.val hk
      rw [hval] at h1
      exact h1
    exact absurd ⟨by omega, by omega⟩ (hnone k)

/-- **The hole that wraps around the ring.**  Suppose the robot `i` is at `x` and the robot `j`
is at `y`, with `y` before `x` in the numbering, and that every other robot stands strictly
between `y` and `x`.  Then the hole that starts at `x` in the clockwise direction has length
`n - x + y`. -/
lemma holeFwd_wrap {c : Config n} {i j : Fin 4} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hi : c i = ⟨a, ha⟩) (hj : c j = ⟨b, hb⟩) (hij : i ≠ j) (hab : b < a)
    (hnone : ∀ k : Fin 4, b ≤ (c k).val ∧ (c k).val ≤ a)
    (hlt : n - a + b < n) : holeFwd c ⟨a, ha⟩ = n - a + b := by
  refine holeFwd_eq (c := c) ?_ ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · have hval : (ringStep n ⟨a, ha⟩ (n - a + b)).val = b := by
        show (a + (n - a + b)) % n = b
        rw [show a + (n - a + b) = n + b by omega, Nat.add_mod, Nat.mod_self,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
      have hnode : ringStep n ⟨a, ha⟩ (n - a + b) = ⟨b, hb⟩ := Fin.ext hval
      rw [hnode]
      exact ⟨by omega, occ_ne_zero_iff.mpr ⟨j, hj⟩⟩
  · intro m hm
    have hm1 : 0 < m := (Finset.mem_filter.mp hm).2.1
    have hm2 : occ c (ringStep n ⟨a, ha⟩ m) ≠ 0 := (Finset.mem_filter.mp hm).2.2
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ := occ_ne_zero_iff.mp hm2
    have hsum : a + m < n + b := by omega
    have hval : (ringStep n ⟨a, ha⟩ m).val = (a + m) % n := rfl
    by_cases hlt' : a + m < n
    · have hkv : (c k).val = a + m := by
        have h1 := congrArg Fin.val hk
        rw [hval, Nat.mod_eq_of_lt hlt'] at h1
        exact h1
      have hcontra := (hnone k).2
      rw [hkv] at hcontra
      omega
    · have hkv : (c k).val = a + m - n := by
        have h1 := congrArg Fin.val hk
        rw [hval] at h1
        rw [show a + m = (a + m - n) + n by omega, Nat.add_mod, Nat.mod_self,
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      have hcontra := (hnone k).1
      rw [hkv] at hcontra
      omega

/-! ### The occupancy of a configuration -/

/-- The number of robots on the node `x`, as a sum of four indicators. -/
lemma occ_eq_sum (c : Config n) (x : Fin n) :
    occ c x = (if c 0 = x then 1 else 0) + (if c 1 = x then 1 else 0) + (if c 2 = x then 1 else 0)
      + (if c 3 = x then 1 else 0) := by
  unfold occ
  rw [Finset.card_filter, Fin.sum_univ_four]

/-- A node holds no robot exactly when it is not one of the four positions. -/
lemma occ_eq_zero_iff {c : Config n} {x : Fin n} : occ c x = 0 ↔ x ∉ siteFinset c := by
  constructor
  · intro h hx
    obtain ⟨i, hi⟩ := mem_siteFinset_iff.mp hx
    exact (occ_ne_zero_iff.mpr ⟨i, hi⟩) h
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := occ_ne_zero_iff.mp hcon
    exact h (mem_siteFinset_iff.mpr ⟨i, hi⟩)

/-- A node holds exactly one robot when the four robots stand at four distinct nodes. -/
lemma occ_eq_one_of_inj {c : Config n} (hinj : Function.Injective c) {x : Fin n}
    (hx : x ∈ siteFinset c) : occ c x = 1 := by
  obtain ⟨i, hi⟩ := mem_siteFinset_iff.mp hx
  have hset : (Finset.univ.filter fun j => c j = x) = {i} := by
    ext j
    constructor
    · intro hj
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · exact Finset.mem_singleton.mpr hji
      · exfalso
        have hne : c j ≠ c i := fun h => hji (hinj h)
        exact hne (hj'.trans hi.symm)
    · intro hj
      have hji : j = i := Finset.mem_singleton.mp hj
      rw [hji]
      simp [hi]
  have : occ c x = (Finset.univ.filter fun j => c j = x).card := rfl
  rw [this, hset]
  simp

/-- The smallest occupied node of a configuration. -/
lemma minSite_eq {c : Config n} {x : Fin n} (hx : x ∈ siteFinset c)
    (hmin : ∀ y ∈ siteFinset c, x.val ≤ y.val) : minSite c = x := by
  have hmem : (siteFinset c).min' (Exists.intro x hx) ∈ siteFinset c :=
    Finset.min'_mem (siteFinset c) (Exists.intro x hx)
  have hle : (siteFinset c).min' (Exists.intro x hx) ≤ x := Finset.min'_le _ _ hx
  have hle2 : x.val ≤ ((siteFinset c).min' _).val := hmin _ hmem
  unfold minSite
  apply Fin.ext
  have h1 : ((siteFinset c).min' (Exists.intro x hx)).val ≤ x.val := hle
  omega

/-- Two nodes of the ring are equal exactly when they have the same number. -/
lemma fin_eq_val {x y : Fin n} : x = y ↔ x.val = y.val := Fin.ext_iff

/-! ### The hole between two robots, and the next occupied node -/

/-- **The hole between two consecutive robots, and the next occupied node.**  This is
`holeFwd_of`, together with the next occupied node. -/
lemma holeFwd_of' {c : Config n} {i j : Fin 4} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hi : c i = ⟨a, ha⟩) (hj : c j = ⟨b, hb⟩) (hij : i ≠ j) (hab : a < b)
    (hnone : ∀ k : Fin 4, ¬ (a < (c k).val ∧ (c k).val < b))
    (hlt : b - a < n) :
    holeFwd c ⟨a, ha⟩ = b - a ∧ nextFwd c ⟨a, ha⟩ = ringStep n ⟨a, ha⟩ (b - a) := by
  have h := holeFwd_of ha hb hi hj hij hab hnone hlt
  refine ⟨h, ?_⟩
  unfold nextFwd
  rw [h]

/-- **The hole that wraps around the ring, and the next occupied node.**  This is
`holeFwd_wrap`, together with the next occupied node. -/
lemma holeFwd_wrap' {c : Config n} {i j : Fin 4} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hi : c i = ⟨a, ha⟩) (hj : c j = ⟨b, hb⟩) (hij : i ≠ j) (hab : b < a)
    (hnone : ∀ k : Fin 4, b ≤ (c k).val ∧ (c k).val ≤ a)
    (hlt : n - a + b < n) :
    holeFwd c ⟨a, ha⟩ = n - a + b ∧ nextFwd c ⟨a, ha⟩ = ringStep n ⟨a, ha⟩ (n - a + b) := by
  have h := holeFwd_wrap ha hb hi hj hij hab hnone hlt
  refine ⟨h, ?_⟩
  unfold nextFwd
  rw [h]

/-- The node `m` steps clockwise from the node `a`, when there is no wrap around. -/
lemma ringStep_conc {a m b : ℕ} (ha : a < n) (hb : b < n) (ham : a + m = b) :
    ringStep n ⟨a, ha⟩ m = ⟨b, by omega⟩ := by
  apply Fin.ext
  rw [ringStep_val' ha (by omega)]
  exact ham

/-- The node `m` steps clockwise from the node `a`, when the walk wraps around the ring. -/
lemma ringStep_wrap {a b m : ℕ} (ha : a < n) (hb : b < n) (hm : a + m = n + b) :
    ringStep n ⟨a, ha⟩ m = ⟨b, by omega⟩ := by
  apply Fin.ext
  show (a + m) % n = b
  rw [hm, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- The distance between two nodes of the ring, given by their numbers. -/
lemma cycleDist_conc {a b : ℕ} (hab : a < b) (hbn : b < n) (h2 : 2 * (b - a) ≤ n) :
    cycleDist n ⟨(a : ℕ), by omega⟩ ⟨b, by omega⟩ = b - a := by
  have hle : a ≤ b := Nat.le_of_lt hab
  simp [cycleDist, nodeDiff, hle]
  omega

/-- The distance between two nodes of the ring, given by their numbers, in the other order. -/
lemma cycleDist_conc' {a b : ℕ} (hab : a < b) (hbn : b < n) (h2 : 2 * (b - a) ≤ n) :
    cycleDist n ⟨b, by omega⟩ ⟨(a : ℕ), by omega⟩ = b - a := by
  have hne : ¬ b ≤ a := by omega
  simp [cycleDist, nodeDiff, hne]
  omega

/-! ## The configurations of the counterexample -/

section
variable (hn : 13 ≤ n)

/-- The robots are named after the node they start on: robot `0` starts on node `1`, robot `1`
on node `4`, robot `2` on node `5` and robot `3` on node `8`.  This is the configuration
`C_0 = {1, 4, 5, 8}` of the report. -/
def c0 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(1 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(4 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(5 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

/-- The configuration `C_1 = {1, 3, 5, 8}` of the report: robot `1` has moved from node `4` to
node `3`. -/
def c1 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(1 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(3 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(5 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

/-- The configuration `C_2 = {1, 3, 6, 8}` of the report: robot `2` has moved from node `5` to
node `6`. -/
def c2 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(1 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(3 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(6 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

/-- The configuration `C_3 = {2, 3, 6, 8}` of the report: robot `0` has moved from node `1` to
node `2`. -/
def c3 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(2 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(3 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(6 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

/-- The configuration `C_4` of the report: a tower on node `2` (robots `0` and `1`), and single
robots on nodes `6` and `8`. -/
def c4 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(2 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(2 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(6 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

/-- The configuration `C_5` of the report: a tower on node `2`, and single robots on nodes `7`
and `8`. -/
def c5 : Config n := fun i => match i with
  | ⟨0, h⟩ => ⟨(2 : ℕ), by omega⟩
  | ⟨1, h⟩ => ⟨(2 : ℕ), by omega⟩
  | ⟨2, h⟩ => ⟨(7 : ℕ), by omega⟩
  | ⟨3, h⟩ => ⟨(8 : ℕ), by omega⟩

end

/-! ## The semantics of an asynchronous execution

The semantics of the asynchronous executions is the one of the **shared layer**,
`MobilityMatters/Common/Async.lean`: an execution is a sequence of **atomic
events** -- the *Look* of a robot, the end of its *Compute*, and its *Move* --
the state carries the configuration, the snapshot each robot holds, the action
each robot holds, and the configuration each robot saw at its last *Look*, and
the *Move* of a robot applies the action it holds, which may be **stale**.

What this file adds is the **model** of the ring: the system (the positions, the
view, the move) and the algorithm (the rule table of Exploration-odd). -/

/-- The **system** of the four robots on the ring.

* the position of a robot is a node of the ring;
* the robots have no light: they are oblivious;
* the **snapshot** is the configuration of the four robots together with the node
  of the robot itself: the ring is fully visible, with multiplicity detection
  (the rule table only reads the occupancy of the ring, which the configuration
  determines);
* the **action** is the decision of the rule table;
* the adversary has no choice. -/
def ringSystem (n : ℕ) [NeZero n] : System (Fin 4) where
  Pos := Fin n
  Light := Unit
  Snap := Config n × Fin n
  Act := Dec
  Adv := Unit
  look := fun _ c i => (fun j => (c j).1, (c i).1)
  move := fun _ c i d => target n (c i).1 d

/-- The configuration of the ring, as a configuration of the engine. -/
def toConfig (n : ℕ) [NeZero n] (c : Config n) : Configuration (ringSystem n) Unit :=
  fun i => ((c i, ()), ())

/-- The configuration of the ring, read from a configuration of the engine. -/
def ofConfig {n : ℕ} [NeZero n] (c : Configuration (ringSystem n) Unit) : Config n :=
  fun i => (c i).1.1

/-- The **algorithm** of the ring: the rule table of Exploration-odd, read on
the configuration of the four robots and on the node of the robot.  The flag
`lit` is the reading of line 23 of Algorithm 6 of the paper. -/
def ringAlgorithm (lit : Bool) (n : ℕ) [NeZero n] : Algorithm (ringSystem n) Unit where
  init := ()
  initLight := ()
  compute := fun _ (c, x) => ((), (), rule lit c x)

/-- The algorithm of the model. -/
abbrev Algo (n : ℕ) [NeZero n] : Type := Algorithm (ringSystem n) Unit

/-- The state of an asynchronous execution. -/
abbrev AState (n : ℕ) [NeZero n] : Type := Async.AState (ringSystem n) Unit

/-- An asynchronous execution: a starting configuration and an infinite sequence
of events. -/
abbrev AsyncExec (n : ℕ) [NeZero n] : Type := Async.AsyncExecution (ringSystem n) (ringAlgorithm false n)

/-- An event of an asynchronous execution. -/
abbrev Event (n : ℕ) : Type := Async.Event (Fin 4)

/-- The state of the execution after `t` events. -/
noncomputable abbrev state {n : ℕ} [NeZero n] (e : AsyncExec n) (t : ℕ) : AState n :=
  e.state t

/-- The state is final when no robot holds an action and every robot decides to
stay. -/
def Final {n : ℕ} [NeZero n] (lit : Bool) (s : AState n) : Prop :=
  (∀ i, s.act i = none) ∧ (∀ i, rule lit (ofConfig s.conf) ((ofConfig s.conf) i) = .stay)

/-- The node `x` is visited by the execution. -/
def Visited {n : ℕ} [NeZero n] (e : AsyncExec n) (x : Fin n) : Prop :=
  ∃ t i, (e.state t).conf i = ((x, ()), ())

/-- The execution is fair: every robot completes infinitely many cycles -- it
looks, computes and moves infinitely often.  (The shared layer also has the
weaker condition `Async.LooksOften`, "every robot looks infinitely often".) -/
def Fair {n : ℕ} [NeZero n] (e : AsyncExec n) : Prop := Async.Fair e.ev

/-- The configuration obtained by moving one robot of `c` to the node `x`. -/
lemma update_conf_eq {c c' : Config n} {i : Fin 4} {x : Fin n}
    (h : Function.update c i x = c') : c' i = x ∧ ∀ j, j ≠ i → c' j = c j := by
  rw [← h]
  constructor
  · simp [Function.update]
  · intro j hj
    simp [Function.update, hj]

/-! ## The counterexample -/

/-- The events of the counterexample.  The robots are named after the node they start on:
robot `0` starts on node `1`, robot `1` on node `4`, robot `2` on node `5` and robot `3` on
node `8`.  The three stale moves are the moves of robot `2` (at time `7`), robot `0` (at time
`10`) and robot `1` (at time `11`).

The events are those of the shared layer: the *Look* of a robot, the end of its *Compute*,
and its *Move*. -/
def counterEvents (n : ℕ) : ℕ → Event n
  | 0 => .look 1
  | 1 => .compute 1
  | 2 => .look 2
  | 3 => .compute 2
  | 4 => .move 1
  | 5 => .look 0
  | 6 => .compute 0
  | 7 => .move 2
  | 8 => .look 1
  | 9 => .compute 1
  | 10 => .move 0
  | 11 => .move 1
  | 12 => .look 3
  | 13 => .compute 3
  | 14 => .move 3
  | t + 15 => .look ⟨(t % 4 : ℕ), by omega⟩

/-- The event of the **fair continuation** at the time `t`: the round-robin of the four
robots, each of them performing the cycle *Look*, *Compute*, *Move*.  This is the
continuation of the report: "after that every robot completes null cycles forever, so the
execution is fair". -/
def contEvent {n : ℕ} [NeZero n] (t : ℕ) : Event n :=
  match t % 12 with
  | 0 => .look ⟨0, by omega⟩
  | 1 => .compute ⟨0, by omega⟩
  | 2 => .move ⟨0, by omega⟩
  | 3 => .look ⟨1, by omega⟩
  | 4 => .compute ⟨1, by omega⟩
  | 5 => .move ⟨1, by omega⟩
  | 6 => .look ⟨2, by omega⟩
  | 7 => .compute ⟨2, by omega⟩
  | 8 => .move ⟨2, by omega⟩
  | 9 => .look ⟨3, by omega⟩
  | 10 => .compute ⟨3, by omega⟩
  | _ => .move ⟨3, by omega⟩

/-- The events of the **fair** execution: the fifteen events of the counterexample, then the
round-robin continuation. -/
def fairEvents {n : ℕ} [NeZero n] (t : ℕ) : Event n :=
  if t < 15 then counterEvents n t else contEvent (t - 15)

/-- The continuation depends on the time only modulo twelve. -/
lemma contEvent_mod {n : ℕ} [NeZero n] (t r : ℕ) (hr : r < 12) (h : t % 12 = r) :
    contEvent (n := n) t = contEvent (n := n) r := by
  unfold contEvent
  rw [h, Nat.mod_eq_of_lt hr]

/-- In the fair execution, the robot `i` looks at the time `15 + 12·k + 3·i`. -/
lemma fairEvents_look {n : ℕ} [NeZero n] (i : Fin 4) (k : ℕ) :
    fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ)) = .look i := by
  have h1 : ¬ (15 + 12 * k + 3 * (i : ℕ) < 15) := by omega
  have h2 : 15 + 12 * k + 3 * (i : ℕ) - 15 = 12 * k + 3 * (i : ℕ) := by omega
  have h3 : contEvent (n := n) (12 * k + 3 * (i : ℕ)) = contEvent (n := n) (3 * (i : ℕ)) :=
    contEvent_mod (n := n) (12 * k + 3 * (i : ℕ)) (3 * (i : ℕ)) (by omega) (by omega)
  rw [show fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ)) = contEvent (n := n) (3 * (i : ℕ)) by
        simp only [fairEvents, if_neg h1]
        rw [h2, h3]]
  fin_cases i <;> rfl

/-- In the fair execution, the robot `i` computes at the time `15 + 12·k + 3·i + 1`. -/
lemma fairEvents_compute {n : ℕ} [NeZero n] (i : Fin 4) (k : ℕ) :
    fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ) + 1) = .compute i := by
  have h1 : ¬ (15 + 12 * k + 3 * (i : ℕ) + 1 < 15) := by omega
  have h2 : 15 + 12 * k + 3 * (i : ℕ) + 1 - 15 = 12 * k + 3 * (i : ℕ) + 1 := by omega
  have h3 : contEvent (n := n) (12 * k + 3 * (i : ℕ) + 1) = contEvent (n := n) (3 * (i : ℕ) + 1) :=
    contEvent_mod (n := n) (12 * k + 3 * (i : ℕ) + 1) (3 * (i : ℕ) + 1) (by omega) (by omega)
  rw [show fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ) + 1) = contEvent (n := n) (3 * (i : ℕ) + 1) by
        simp only [fairEvents, if_neg h1]
        rw [h2, h3]]
  fin_cases i <;> rfl

/-- In the fair execution, the robot `i` moves at the time `15 + 12·k + 3·i + 2`. -/
lemma fairEvents_move {n : ℕ} [NeZero n] (i : Fin 4) (k : ℕ) :
    fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ) + 2) = .move i := by
  have h1 : ¬ (15 + 12 * k + 3 * (i : ℕ) + 2 < 15) := by omega
  have h2 : 15 + 12 * k + 3 * (i : ℕ) + 2 - 15 = 12 * k + 3 * (i : ℕ) + 2 := by omega
  have h3 : contEvent (n := n) (12 * k + 3 * (i : ℕ) + 2) = contEvent (n := n) (3 * (i : ℕ) + 2) :=
    contEvent_mod (n := n) (12 * k + 3 * (i : ℕ) + 2) (3 * (i : ℕ) + 2) (by omega) (by omega)
  rw [show fairEvents (n := n) (15 + 12 * k + 3 * (i : ℕ) + 2) = contEvent (n := n) (3 * (i : ℕ) + 2) by
        simp only [fairEvents, if_neg h1]
        rw [h2, h3]]
  fin_cases i <;> rfl

/-- **The event stream `fairEvents` is fair.**  This is a statement about the stream alone, not
about `counterExec` (which uses `counterEvents`, a stream that is not fair) and not about the
states of any execution.  In `fairEvents` every robot looks, computes and moves
infinitely often: this is the fairness of the asynchronous model of the report (§1: "every
scheduler is fair: each robot is activated infinitely often"), and the report's remark at the
end of §4.2 ("after that every robot completes null cycles forever, so the execution is
fair"). -/
theorem counterFair {n : ℕ} [NeZero n] : Async.Fair (fairEvents (n := n)) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact ⟨15 + 12 * T + 3 * (i : ℕ), by omega, fairEvents_look i T⟩
  · intro T
    exact ⟨15 + 12 * T + 3 * (i : ℕ) + 1, by omega, fairEvents_compute i T⟩
  · intro T
    exact ⟨15 + 12 * T + 3 * (i : ℕ) + 2, by omega, fairEvents_move i T⟩

/-- The configuration of the counterexample at each time. -/
def counterConf {n : ℕ} (hn : 13 ≤ n) (t : ℕ) : Config n :=
  if 15 ≤ t then c5 hn
  else if 11 ≤ t then c4 hn
  else if 10 ≤ t then c3 hn
  else if 7 ≤ t then c2 hn
  else if 4 ≤ t then c1 hn
  else c0 hn

/-- The actions held by the robots of the counterexample at each time. -/
def counterPend : ℕ → Fin 4 → Option Dec
  | 0 => fun _ => none
  | 1 => fun i => if i = 1 then some .minus else none
  | 2 => fun i => if i = 1 then some .minus else none
  | 3 => fun i => if i = 1 then some .minus else if i = 2 then some .plus else none
  | 4 => fun i => if i = 2 then some .plus else none
  | 5 => fun i => if i = 2 then some .plus else none
  | 6 => fun i => if i = 0 then some .plus else if i = 2 then some .plus else none
  | 7 => fun i => if i = 0 then some .plus else none
  | 8 => fun i => if i = 0 then some .plus else none
  | 9 => fun i => if i = 0 then some .plus else if i = 1 then some .minus else none
  | 10 => fun i => if i = 1 then some .minus else none
  | 11 => fun _ => none
  | 12 => fun _ => none
  | 13 => fun i => if i = 3 then some .plus else none
  | 14 => fun _ => none
  | _ => fun _ => none

/-- The execution of the counterexample. -/
def counterExec {n : ℕ} [NeZero n] (hn : 13 ≤ n) : AsyncExec n :=
  ⟨toConfig n (c0 hn), counterEvents n, fun _ => ()⟩

/-- The node one step counterclockwise from the node `a`, for `1 ≤ a` (no wrap-around): it is
the node `a - 1`. -/
lemma ringPrev_of {n : ℕ} [NeZero n] {a : ℕ} (ha : a < n) (h1 : 1 ≤ a) :
    ringPrev n ⟨a, ha⟩ = ⟨(a - 1 : ℕ), by omega⟩ := by
  apply Fin.ext
  show (a + n - 1) % n = a - 1
  rw [show a + n - 1 = n + (a - 1) by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- The node one step clockwise from the node `a`. -/
lemma ringNext_of {n : ℕ} [NeZero n] {a : ℕ} (ha : a + 1 < n) :
    ringNext n ⟨(a : ℕ), by omega⟩ = ⟨(a + 1 : ℕ), by omega⟩ := by
  apply Fin.ext
  show (a + 1) % n = a + 1
  exact Nat.mod_eq_of_lt ha

/-- The configuration `C_1` is the configuration `C_0` with the robot on node `4` moved to
node `3`. -/
lemma c1_eq {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Function.update (c0 hn) 1 ⟨(3 : ℕ), by omega⟩ = c1 hn := by
  funext i
  fin_cases i <;> simp [c0, c1] <;> omega

/-- The configuration `C_2` is the configuration `C_1` with the robot on node `5` moved to
node `6`. -/
lemma c2_eq {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Function.update (c1 hn) 2 ⟨(6 : ℕ), by omega⟩ = c2 hn := by
  funext i
  fin_cases i <;> simp [c1, c2] <;> omega

/-- The configuration `C_3` is the configuration `C_2` with the robot on node `1` moved to
node `2`. -/
lemma c3_eq {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Function.update (c2 hn) 0 ⟨(2 : ℕ), by omega⟩ = c3 hn := by
  funext i
  fin_cases i <;> simp [c2, c3] <;> omega

/-- The configuration `C_4` is the configuration `C_3` with the robot on node `3` moved to
node `2`. -/
lemma c4_eq {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Function.update (c3 hn) 1 ⟨(2 : ℕ), by omega⟩ = c4 hn := by
  funext i
  fin_cases i <;> simp [c3, c4] <;> omega

/-- The configuration `C_5` is the configuration `C_4` with the robot on node `6` moved to
node `7`. -/
lemma c5_eq {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Function.update (c4 hn) 2 ⟨(7 : ℕ), by omega⟩ = c5 hn := by
  funext i
  fin_cases i <;> simp [c4, c5] <;> omega

/-! ## The counterexample: what is proved about it -/

/-- The four robots of the starting configuration `C_0 = {1, 4, 5, 8}` stand at four distinct
nodes. -/
theorem c0_inj {n : ℕ} [NeZero n] (hn : 13 ≤ n) : Function.Injective (c0 hn) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp [c0] at hv <;> omega

/-- The starting configuration of the counterexample has no tower: every robot stands alone. -/
theorem c0_no_tower {n : ℕ} [NeZero n] (hn : 13 ≤ n) (i : Fin 4) : occ (c0 hn) (c0 hn i) = 1 := by
  exact occ_eq_one_of_inj (c0_inj hn) (by rw [mem_siteFinset_iff]; exact ⟨i, rfl⟩)

/-- Two robots at the same node of the same configuration get the same decision.  This is a
rewrite along `c i = c j` (`rule` takes the configuration and the node, not the robot); it
proves nothing about the rule table. -/
theorem rule_same_node {n : ℕ} [NeZero n] (c : Config n) (i j : Fin 4) (h : c i = c j) :
    rule false c (c i) = rule false c (c j) := by
  rw [h]

end MobilityMatters.Theorems.RingOddFourAsync
