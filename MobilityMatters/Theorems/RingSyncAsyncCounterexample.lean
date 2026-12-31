module

public import MobilityMatters.Common.Async
public import MobilityMatters.Graphs.Topology

@[expose] public section

/-!
# The local simulation of Das et al. is unsound on a ring

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model, no
bridge, no user (only the root imports it).  Record: the open question
`exploration-luminous/ring-async-stop/open/content-8dbdb2df7308cf157daccfeddb20052224f1e76ac05c61a7468f1d5c98eacd62`
(`open_ring_async_stop_exploration_luminous_0`: does any task separate SSYNC from ASYNC for myopic
luminous robots on rings?).  Theorem 2 shows that one simulation technique fails; it is not a
separation and does not answer the question.

This file formalises **Theorem 2** of the report `proof/ring-ssync-async-separation.md`
(*SSYNC against ASYNC for myopic luminous robots on rings*), the *local* version of Das et
al.'s simulation `Sim` (Das, Flocchini, Prencipe, Santoro and Yamashita, TCS 2016) on an
anonymous, unoriented ring:

> **Theorem 2.** For `φ = 1` there is an SSYNC algorithm `P` for three robots, and an ASYNC
> execution of `LSim(P)`, whose simulated configuration after four steps (eight atomic Look,
> Compute-end and Move events) is not reachable by any SSYNC execution of `P`, on any ring with
> `n ≥ 5`.

The file follows the report step by step, one Lean lemma per proof step.

## The model

* **Ring and robots.** An anonymous, unoriented ring of `n` nodes, and `k = 3` identical,
  anonymous robots that do not know `n`.
* **Light.** Each robot has a light with one of `c` colours, visible to itself and to the
  others (LUMI, a full light).
* **View.** A robot sees the multiset of colours on every node within distance `φ` (so it
  sees towers), and its own colour. It cannot tell its forward view from its backward view.
* **Cycle.** Look, then Compute (the light changes at the end of Compute), then Move (one hop,
  atomic on a graph).
* **Schedulers.** FSYNC: all robots take one cycle per round. SSYNC: in each round a
  non-empty subset of the robots takes one full cycle, all of them on the same snapshot.
  ASYNC: Look, the end of Compute and Move are separate events at arbitrary times, so a
  robot can move on an outdated view.
* **Initial configuration and colours.** The algorithm designates them.
* **Exclusivity.** It is not assumed: towers are allowed.

**How the ring is represented.**  The nodes of the ring are the numbers `0, …, n - 1`; a robot
stands on the node whose number it remembers.  The two neighbours of the node `k` are the
nodes `(k + 1) % n` and `(k + n - 1) % n` (`nextNum`, `prevNum`).  The numbers of the nodes
are what the computations of the file manipulate, so that every evaluation of a rule is an
evaluation of `Nat` arithmetic.

**The restriction to the nodes `0`, `1` and `2`.**  The configurations of the report never
leave the three nodes `0`, `1` and `2` (`round_shape` proves it for `P`, and the execution of
the counterexample stays there by construction).  The file therefore works in the restriction
of the ring model to those configurations: in them the node before `0` (the node `n - 1`) and
the node `3` hold no robot.  The lemma `pNbrs_eq` states that the views the file computes
are the views of the ring.

## The proof, in outline

1. **The algorithm `P`** (the report, §4.2): colours `A`, `A'`, `B`, `C`; a robot acts only
   when it is alone on its node — `B` moves to the neighbour holding exactly `{C}`, `C` moves
   to the neighbour holding exactly `{B}`, `A` becomes `A'` when both its neighbours are
   empty. (`pDecide`, `pAction`, `pMove`, `pRound`.)
2. **The five shapes** of the report (§4.2, §5): the start `{A@0, B@1, C@2}`, the swap
   `{A@0, C@1, B@2}`, the two towers `{A@0, B@1, C@1}` and `{A@0, B@2, C@2}`, and
   `{A'@0, B@2, C@2}`. (`Shape`, `shapeConf`.)
3. **The SSYNC behaviour of `P`** (§4.2): the action of each robot in each of the five
   shapes, and the closure of the five shapes under an SSYNC round. Hence the reachable
   configurations of `P` are *among* those five; that each of the five is reachable is not
   formalised. (`action_*`, `round_shape`, `conf_shape`.)
4. **The local simulation `LSim`** (§4.2): the phases `T, M, S, F, W` of Das et al.'s
   protocol, the rules of the report, and the simulated colour carried alongside.
   (`Phase`, `lsimCompute`, `LState`.)
5. **The ASYNC execution** (§4.2): the nine atomic events of the report's four steps, the
   state they produce, and the fair continuation. (`counterEvents`, `lState`, `lState_9`,
   `counterFair`.)
6. **The contradiction**: the simulated configuration of the ASYNC execution is
   `{A'@0, C@1, B@2}`, which is not one of the five shapes. (`not_reachable_target`.)

## Correspondence

| the report `proof/ring-ssync-async-separation.md` | Lean | status |
|---|---|---|
| §1, the model | `Conf`, `pOcc`, `pNbrs`, `PSync`, `LState` | defined |
| §4.2, the algorithm `P` | `PCol`, `PAct`, `pDecide`, `pAction`, `pMove`, `pRound` | defined |
| §4.2, the start `{A@0, B@1, C@2}` | `pStart` | defined |
| §4.2, the five reachable configurations of `P` | `Shape`, `shapeConf`, `conf_shape`, `target_ne_shape` | `Shape`, `shapeConf` defined; `conf_shape`, `target_ne_shape` proved (the reachable configurations are *among* the five shapes; the converse — that each of the five is reachable — is not formalised) |
| §4.2, the rules of `LSim` | `Phase`, `lsimCompute` | defined |
| §4.2, the nine atomic events of the counterexample and the state they produce | `counterEvents`, `lState`, `lState_9` | `counterEvents`, `lState` defined; `lState_9` proved |
| §4.2, the fair ASYNC execution | `counterEvents`, `counterFair` | `counterFair` proved (`Async.Fair counterEvents`) |
| §4.2, Theorem 2 | `not_reachable_target`, `theorem2` | proved |
| §4.1, Lemma 1 (the sufficient criterion for SSYNC-linearisability) | — | not formalised (the report does not use it for Theorem 2) |
| §4.2, the two-phase repair `LSim2` | — | not formalised (the counterexample of the referee) |
| §4.4, Proposition 3 | — | not formalised |

## What is left out

* The order of the phases of a robot (*Look*, then *Compute*, then *Move*) is enforced by
  the semantics of the state (`LState.run`): a *Compute* of a robot that holds no snapshot
  and a *Move* of a robot that holds no destination do nothing.  The shared layer states
  the same condition for infinite sequences (`Async.Ordered`), through a `sInf` over the
  times of the events; the file does not state it again.
* The converse of `conf_shape` — that each of the five shapes is reachable under SSYNC — is
  not formalised; the report enumerates them in its §5, by hand.

## Gaps and errors found in the report

* The report counts the counterexample as *eight* atomic events, because the *Move* of the
  robot `e` does not change the configuration.  The semantics used here (the shared layer,
  `MobilityMatters/Common/Async.lean`) has a *Move* event for every robot that has computed,
  so the counterexample has **nine** events; the ninth is the no-op *Move* of `e`.  The
  configuration reached is the same.
* Nothing else was found: the enumeration of the SSYNC configurations and the four steps of
  the counterexample are correct as they stand.
-/

namespace MobilityMatters.Theorems.RingSyncAsyncCounterexample

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MobilityMatters.Common
open MobilityMatters.Common.Async

variable {n : ℕ}

/-! ## The ring -/

/-- The number of the node one step clockwise from the node `k`. -/
def nextNum (n : ℕ) (k : ℕ) : ℕ := (k + 1) % n

/-- The number of the node one step counterclockwise from the node `k`. -/
def prevNum (n : ℕ) (k : ℕ) : ℕ := (k + n - 1) % n

/-- The number of the node one step clockwise from the node `0`. -/
lemma nextNum_zero {n : ℕ} (hn : 5 ≤ n) : nextNum n 0 = 1 := by
  simp only [nextNum]
  exact Nat.mod_eq_of_lt (by omega)

/-- The number of the node one step clockwise from the node `1`. -/
lemma nextNum_one {n : ℕ} (hn : 5 ≤ n) : nextNum n 1 = 2 := by
  simp only [nextNum]
  exact Nat.mod_eq_of_lt (by omega)

/-- The number of the node one step clockwise from the node `2`. -/
lemma nextNum_two {n : ℕ} (hn : 5 ≤ n) : nextNum n 2 = 3 := by
  simp only [nextNum]
  exact Nat.mod_eq_of_lt (by omega)

/-- The number of the node one step counterclockwise from the node `0`: the node `n - 1`. -/
lemma prevNum_zero {n : ℕ} (hn : 5 ≤ n) : prevNum n 0 = n - 1 := by
  simp only [prevNum]
  have hlt : n - 1 < n :=
    Nat.sub_lt (n := n) (m := 1) (by omega : (0 : ℕ) < n) (by omega : (0 : ℕ) < 1)
  rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt hlt]

/-- The number of the node one step counterclockwise from the node `1`: the node `0`. -/
lemma prevNum_one {n : ℕ} (hn : 5 ≤ n) : prevNum n 1 = 0 := by
  simp only [prevNum]
  rw [show 1 + n - 1 = n by omega, Nat.mod_self]

/-- The number of the node one step counterclockwise from the node `2`: the node `1`. -/
lemma prevNum_two {n : ℕ} (hn : 5 ≤ n) : prevNum n 2 = 1 := by
  simp only [prevNum]
  rw [show 2 + n - 1 = n + 1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- The numbers of the two neighbours of the node `k`, in the restriction of the file to
the configurations whose robots stand on the nodes `0`, `1` and `2`.  The node before `0`
is the node `n - 1` and the node after `2` is the node `3`; both hold no robot in such a
configuration. -/
def nbrNum (n : ℕ) (k : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (1, n - 1)
  | 1 => (2, 0)
  | 2 => (3, 1)
  | _ => ((k + 1) % n, (k + n - 1) % n)

/-! ## The algorithm `P` of the report -/

/-- The colours of the algorithm `P`: `A`, `A'` (the colour of the robot that has changed),
`B` and `C`. -/
inductive PCol where
  /-- the colour of the robot `e` -/
  | A
  /-- the colour of the robot `e` after its change -/
  | A'
  /-- the colour of the robot `f` -/
  | B
  /-- the colour of the robot `g` -/
  | C
  deriving DecidableEq, Repr

/-- What `P` decides: stay where it is, move to the neighbour that holds exactly `C`, or
move to the neighbour that holds exactly `B`. -/
inductive PAct where
  /-- do not move -/
  | stay
  /-- move to the neighbour that holds exactly `C` -/
  | toC
  /-- move to the neighbour that holds exactly `B` -/
  | toB
  deriving DecidableEq, Repr

/-- A configuration of the three robots of `P`: the number of the node and the colour of
each of them.  The robots are `e` (index `0`), `f` (index `1`) and `g` (index `2`).  The
number of a node is one of `0, …, n - 1`; the configurations of the report stay in that
range. -/
abbrev Conf := Fin 3 → ℕ × PCol

/-- The robot `e`. -/
abbrev eR : Fin 3 := ⟨0, by decide⟩

/-- The robot `f`. -/
abbrev fR : Fin 3 := ⟨1, by decide⟩

/-- The robot `g`. -/
abbrev gR : Fin 3 := ⟨2, by decide⟩

/-- The set of the colours of the robots on the node whose number is `k`.  The three robots
have pairwise distinct colours, so the set of the colours determines the multiset of the
report. -/
def pOcc (c : Conf) (k : ℕ) : Finset PCol :=
  (if (c 0).1 = k then {(c 0).2} else ∅) ∪
  (if (c 1).1 = k then {(c 1).2} else ∅) ∪
  (if (c 2).1 = k then {(c 2).2} else ∅)

/-- The occupancies of the two neighbours of the node `k`, as the robot sees them (the
report's view: the multiset of the colours on the nodes within distance `φ = 1`, which the
robot cannot order).  The file works in the restriction to the configurations whose robots
stand on the nodes `0`, `1` and `2`, in which the node before `0` holds no robot. -/
def pNbrs (c : Conf) (k : ℕ) : Finset PCol × Finset PCol :=
  match k with
  | 0 => (pOcc c 1, ∅)
  | 1 => (pOcc c 2, pOcc c 0)
  | 2 => (pOcc c 3, pOcc c 1)
  | _ => (∅, ∅)

/-- **The view of the ring.**  When the three robots stand on the nodes `0`, `1` and `2` of
a ring of at least five nodes, the view the file computes is the view of the ring. -/
lemma pNbrs_eq {n : ℕ} (hn : 5 ≤ n) (c : Conf) (h : ∀ i, (c i).1 ≤ 2) (k : ℕ) (hk : k ≤ 2) :
    pNbrs c k = (pOcc c (nextNum n k), pOcc c (prevNum n k)) := by
  have hne : ∀ i, (c i).1 ≠ n - 1 := by
    intro i
    have hh := h i
    omega
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · simp [pNbrs, nextNum_zero hn, prevNum_zero hn, pOcc, hne 0, hne 1, hne 2]
    · simp [pNbrs, nextNum_one hn, prevNum_one hn]
    · simp [pNbrs, nextNum_two hn, prevNum_two hn]
  · omega

/-- **The decision of `P`** (the report, §4.2).  The robot has the colour `col`, the
occupancy `own` of its own node, and sees the occupancies `nbrs` of its two neighbours.  It
acts only when it is alone on its node.

* `B` with a neighbouring node holding exactly `{C}`: move to that node;
* `C` with a neighbouring node holding exactly `{B}`: move to that node;
* `A` with both neighbouring nodes empty: become `A'` and stay;
* otherwise nothing. -/
def pDecide (own : Finset PCol) (nbrs : Finset PCol × Finset PCol) (col : PCol) :
    PAct × PCol :=
  if own ≠ {col} then (.stay, col) else
    match col with
    | .B => if nbrs.1 = {PCol.C} ∨ nbrs.2 = {PCol.C} then (.toC, .B) else (.stay, .B)
    | .C => if nbrs.1 = {PCol.B} ∨ nbrs.2 = {PCol.B} then (.toB, .C) else (.stay, .C)
    | .A => if nbrs.1 = ∅ ∧ nbrs.2 = ∅ then (.stay, .A') else (.stay, .A)
    | .A' => (.stay, .A')

/-- The decision of `P` for the robot `i` of the configuration `c`. -/
def pAction (c : Conf) (i : Fin 3) : PAct × PCol :=
  pDecide (pOcc c (c i).1) (pNbrs c (c i).1) (c i).2

/-- The number of the node reached by a robot standing at `k` that performs the action `a`
in the configuration `c`. -/
def pMove (c : Conf) (n : ℕ) (k : ℕ) (a : PAct) : ℕ :=
  match a with
  | .stay => k
  | .toC => if pOcc c (nextNum n k) = {PCol.C} then nextNum n k else prevNum n k
  | .toB => if pOcc c (nextNum n k) = {PCol.B} then nextNum n k else prevNum n k

/-- **One SSYNC round of `P`**: the robots of `active` execute one atomic cycle on the
snapshot `c`; the others do nothing. -/
def pRound (c : Conf) (n : ℕ) (active : Finset (Fin 3)) : Conf :=
  fun i => if i ∈ active then
    let (a, col) := pAction c i
    (pMove c n (c i).1 a, col)
  else c i

/-- The starting configuration of the report: `e` is `A` at node `0`, `f` is `B` at node `1`
and `g` is `C` at node `2`. -/
def pStart : Conf := fun i => match i with
  | ⟨0, _⟩ => (0, .A)
  | ⟨1, _⟩ => (1, .B)
  | ⟨2, _⟩ => (2, .C)

/-- The configuration the report's counterexample reaches: `A'` at node `0`, `C` at node `1`
and `B` at node `2`. -/
def pTarget : Conf := fun i => match i with
  | ⟨0, _⟩ => (0, .A')
  | ⟨1, _⟩ => (2, .B)
  | ⟨2, _⟩ => (1, .C)

/-! ### The five shapes -/

/-- **The five shapes** of the report (§4.2, §5): the configurations that are reachable
under SSYNC.

* `start`: `{A@0, B@1, C@2}` — the start;
* `swapped`: `{A@0, C@1, B@2}` — the two robots that point at each other have swapped;
* `tower1`: `{A@0, B@1, C@1}` — a tower on node `1`;
* `tower2`: `{A@0, B@2, C@2}` — a tower on node `2`;
* `tower2a`: `{A'@0, B@2, C@2}` — the tower on node `2`, and `e` has become `A'`. -/
inductive Shape where
  /-- `{A@0, B@1, C@2}` -/
  | start
  /-- `{A@0, C@1, B@2}` -/
  | swapped
  /-- `{A@0, B@1, C@1}` -/
  | tower1
  /-- `{A@0, B@2, C@2}` -/
  | tower2
  /-- `{A'@0, B@2, C@2}` -/
  | tower2a
  deriving DecidableEq, Repr

/-- The configuration of a shape. -/
def shapeConf : Shape → Conf
  | .start => fun i => match i with
    | ⟨0, _⟩ => (0, .A)
    | ⟨1, _⟩ => (1, .B)
    | ⟨2, _⟩ => (2, .C)
  | .swapped => fun i => match i with
    | ⟨0, _⟩ => (0, .A)
    | ⟨1, _⟩ => (2, .B)
    | ⟨2, _⟩ => (1, .C)
  | .tower1 => fun i => match i with
    | ⟨0, _⟩ => (0, .A)
    | ⟨1, _⟩ => (1, .B)
    | ⟨2, _⟩ => (1, .C)
  | .tower2 => fun i => match i with
    | ⟨0, _⟩ => (0, .A)
    | ⟨1, _⟩ => (2, .B)
    | ⟨2, _⟩ => (2, .C)
  | .tower2a => fun i => match i with
    | ⟨0, _⟩ => (0, .A')
    | ⟨1, _⟩ => (2, .B)
    | ⟨2, _⟩ => (2, .C)

/-- In a shape, every robot stands on the node `0`, `1` or `2`. -/
lemma shapeConf_pos_le (s : Shape) (i : Fin 3) : (shapeConf s i).1 ≤ 2 := by
  cases s <;> fin_cases i <;> simp [shapeConf]

/-! ### The action of each robot in each shape -/

/-- **In the start `{A@0, B@1, C@2}` the robot `e` does nothing**: it sees `f` on the node
`1`, so its two neighbours are not both empty. -/
lemma action_start_e (hn : 5 ≤ n) : pAction (shapeConf .start) eR = (.stay, .A) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, eR]

/-- **In the start the robot `f` moves to the node `2`**, where it sees `g`. -/
lemma action_start_f (hn : 5 ≤ n) : pAction (shapeConf .start) fR = (.toC, .B) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, fR]

/-- **In the start the robot `g` moves to the node `1`**, where it sees `f`. -/
lemma action_start_g (hn : 5 ≤ n) : pAction (shapeConf .start) gR = (.toB, .C) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, gR]

/-- **In the swap `{A@0, C@1, B@2}` the robot `e` does nothing**: it sees `g` on the node
`1`. -/
lemma action_swapped_e (hn : 5 ≤ n) : pAction (shapeConf .swapped) eR = (.stay, .A) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, eR]

/-- **In the swap the robot `f` moves to the node `1`**, where it sees `g`. -/
lemma action_swapped_f (hn : 5 ≤ n) : pAction (shapeConf .swapped) fR = (.toC, .B) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, fR]

/-- **In the swap the robot `g` moves to the node `2`**, where it sees `f`. -/
lemma action_swapped_g (hn : 5 ≤ n) : pAction (shapeConf .swapped) gR = (.toB, .C) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, gR]

/-- **In the tower `{A@0, B@1, C@1}` the robot `e` does nothing**: it sees the tower on the
node `1`. -/
lemma action_tower1_e (hn : 5 ≤ n) : pAction (shapeConf .tower1) eR = (.stay, .A) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, eR]

/-- **In the tower `{A@0, B@1, C@1}` the robot `f` is not alone on its node**, so it does
nothing. -/
lemma action_tower1_f (hn : 5 ≤ n) : pAction (shapeConf .tower1) fR = (.stay, .B) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, fR]

/-- **In the tower `{A@0, B@1, C@1}` the robot `g` is not alone on its node**, so it does
nothing. -/
lemma action_tower1_g (hn : 5 ≤ n) : pAction (shapeConf .tower1) gR = (.stay, .C) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, gR]

/-- **In the tower `{A@0, B@2, C@2}` the robot `e` becomes `A'`**: both its neighbours are
empty. -/
lemma action_tower2_e (hn : 5 ≤ n) : pAction (shapeConf .tower2) eR = (.stay, .A') := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, eR]

/-- **In the tower `{A@0, B@2, C@2}` the robot `f` is not alone on its node**, so it does
nothing. -/
lemma action_tower2_f (hn : 5 ≤ n) : pAction (shapeConf .tower2) fR = (.stay, .B) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, fR]

/-- **In the tower `{A@0, B@2, C@2}` the robot `g` is not alone on its node**, so it does
nothing. -/
lemma action_tower2_g (hn : 5 ≤ n) : pAction (shapeConf .tower2) gR = (.stay, .C) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, gR]

/-- **In `{A'@0, B@2, C@2}` the robot `e` does nothing**: the colour `A'` has no rule. -/
lemma action_tower2a_e (hn : 5 ≤ n) : pAction (shapeConf .tower2a) eR = (.stay, .A') := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, eR]

/-- **In `{A'@0, B@2, C@2}` the robot `f` is not alone on its node**, so it does nothing. -/
lemma action_tower2a_f (hn : 5 ≤ n) : pAction (shapeConf .tower2a) fR = (.stay, .B) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, fR]

/-- **In `{A'@0, B@2, C@2}` the robot `g` is not alone on its node**, so it does nothing. -/
lemma action_tower2a_g (hn : 5 ≤ n) : pAction (shapeConf .tower2a) gR = (.stay, .C) := by
  simp [pAction, pDecide, pOcc, pNbrs, shapeConf, gR]

/-! ### The SSYNC behaviour of `P` -/

/-- A robot whose action is a stay keeps its position and its colour, whatever the set of
active robots is. -/
lemma pRound_stay (c : Conf) (n : ℕ) (active : Finset (Fin 3)) (i : Fin 3)
    (h : pAction c i = (.stay, (c i).2)) : pRound c n active i = c i := by
  simp only [pRound]
  split_ifs with h'
  · simp [h, pMove]
  · rfl

/-- **The closure of the five shapes.**  A round from one of the five shapes is one of the
five shapes: this is the enumeration of the report (§4.2, §5).

* from the start, the two robots that point at each other may swap, or one of them may
  join the other (a tower), or nothing may happen;
* from the swap, the same;
* from a tower, nothing happens, except that `e` may become `A'` when the tower is on the
  node `2`. -/
lemma round_shape (hn : 5 ≤ n) (s : Shape) (active : Finset (Fin 3)) :
    ∃ s' : Shape, pRound (shapeConf s) n active = shapeConf s' := by
  cases s with
  | start =>
    by_cases hf : fR ∈ active
    · by_cases hg : gR ∈ active
      · refine ⟨.swapped, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_start_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_start_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, hf]
        · simp only [pRound]; rw [action_start_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hg]
      · refine ⟨.tower2, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_start_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_start_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, hf]
        · simp only [pRound]; rw [action_start_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hg]
    · by_cases hg : gR ∈ active
      · refine ⟨.tower1, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_start_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_start_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, hf]
        · simp only [pRound]; rw [action_start_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hg]
      · refine ⟨.start, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_start_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_start_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, hf]
        · simp only [pRound]; rw [action_start_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hg]
  | swapped =>
    by_cases hf : fR ∈ active
    · by_cases hg : gR ∈ active
      · refine ⟨.start, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_swapped_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_swapped_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hf]
        · simp only [pRound]; rw [action_swapped_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, prevNum_one hn, hg]
      · refine ⟨.tower1, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_swapped_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_swapped_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hf]
        · simp only [pRound]; rw [action_swapped_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, prevNum_one hn, hg]
    · by_cases hg : gR ∈ active
      · refine ⟨.tower2, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_swapped_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_swapped_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hf]
        · simp only [pRound]; rw [action_swapped_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, prevNum_one hn, hg]
      · refine ⟨.swapped, ?_⟩
        funext i
        fin_cases i
        · simp only [pRound]; rw [action_swapped_e hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf]
        · simp only [pRound]; rw [action_swapped_f hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_two hn, prevNum_two hn, hf]
        · simp only [pRound]; rw [action_swapped_g hn]; split_ifs with h <;>
            simp_all [pMove, pOcc, shapeConf, nextNum_one hn, prevNum_one hn, hg]
  | tower1 =>
    refine ⟨.tower1, ?_⟩
    funext i
    fin_cases i
    · exact pRound_stay _ _ _ _ (action_tower1_e hn)
    · exact pRound_stay _ _ _ _ (action_tower1_f hn)
    · exact pRound_stay _ _ _ _ (action_tower1_g hn)
  | tower2 =>
    by_cases he : eR ∈ active
    · refine ⟨.tower2a, ?_⟩
      funext i
      fin_cases i
      · simp only [pRound]; rw [action_tower2_e hn]; split_ifs with h <;>
          simp_all [pMove, pOcc, shapeConf]
      · exact pRound_stay _ _ _ _ (action_tower2_f hn)
      · exact pRound_stay _ _ _ _ (action_tower2_g hn)
    · refine ⟨.tower2, ?_⟩
      funext i
      fin_cases i
      · simp only [pRound]; rw [action_tower2_e hn]; split_ifs with h <;>
          simp_all [pMove, pOcc, shapeConf]
      · exact pRound_stay _ _ _ _ (action_tower2_f hn)
      · exact pRound_stay _ _ _ _ (action_tower2_g hn)
  | tower2a =>
    refine ⟨.tower2a, ?_⟩
    funext i
    fin_cases i
    · exact pRound_stay _ _ _ _ (action_tower2a_e hn)
    · exact pRound_stay _ _ _ _ (action_tower2a_f hn)
    · exact pRound_stay _ _ _ _ (action_tower2a_g hn)

/-! ### The local simulation `LSim` -/

/-- The phases of the protocol of Das et al.: `T`, `M`, `S`, `F` and `W`. -/
inductive Phase where
  /-- the phase in which a robot executes the simulated algorithm -/
  | T
  /-- the phase in which a robot has executed the simulated algorithm -/
  | M
  /-- the phase in which a robot waits for its partner -/
  | S
  /-- the phase in which a robot has seen its partner -/
  | F
  /-- the phase in which a robot waits -/
  | W
  deriving DecidableEq, Repr

/-- The configuration of the world of `LSim`: the number of the node, the phase (the
light) and the simulated colour of each robot. -/
abbrev LConf := Fin 3 → ℕ × (Phase × PCol)

/-- The set of the simulated colours on the node whose number is `k`. -/
def lOcc (c : LConf) (k : ℕ) : Finset PCol :=
  (if (c 0).1 = k then {(c 0).2.2} else ∅) ∪
  (if (c 1).1 = k then {(c 1).2.2} else ∅) ∪
  (if (c 2).1 = k then {(c 2).2.2} else ∅)

/-- The set of the phases of the robots on the node whose number is `k`.  The rules of
`LSim` only ask whether a phase occurs, never how many times, so the set is enough. -/
def lPhases (c : LConf) (k : ℕ) : Finset Phase :=
  (if (c 0).1 = k then {(c 0).2.1} else ∅) ∪
  (if (c 1).1 = k then {(c 1).2.1} else ∅) ∪
  (if (c 2).1 = k then {(c 2).2.1} else ∅)

/-- What a robot of `LSim` sees at its *Look*: the occupancy of its own node, the
occupancies of its two neighbours, and the phases of the other robots it sees. -/
structure LView where
  /-- the occupancy of the node of the robot -/
  own : Finset PCol
  /-- the occupancies of the two neighbours of the robot -/
  nbrs : Finset PCol × Finset PCol
  /-- the set of the phases of the robots the robot sees -/
  phases : Finset Phase

/-- The view of the robot `i` in the configuration `c`, in the restriction of the file to
the configurations whose robots stand on the nodes `0`, `1` and `2`. -/
def lView (c : LConf) (i : Fin 3) : LView where
  own := lOcc c (c i).1
  nbrs := match (c i).1 with
    | 0 => (lOcc c 1, ∅)
    | 1 => (lOcc c 2, lOcc c 0)
    | 2 => (lOcc c 3, lOcc c 1)
    | _ => (∅, ∅)
  phases := match (c i).1 with
    | 0 => lPhases c 1
    | 1 => lPhases c 2 ∪ lPhases c 0
    | 2 => lPhases c 3 ∪ lPhases c 1
    | _ => ∅

/-- **The rules of `LSim`** (the report, §4.2), the literal local reading of the protocol
`Sim` of Das et al.:

* **T:** if every visible robot is in `{T, S}`, execute `P` and go to M; else, if some
  visible robot is in M, go to W.
* **M:** go to S if no visible robot is in T.
* **S:** go to F if every visible robot is in `{S, F}`.
* **F:** go to T if every visible robot is in `{F, T}`.
* **W:** go to T if no visible robot is in M.

The function returns the new phase, the new simulated colour, and the number of the node
the robot moves to.  The destination is computed at the end of the *Compute*, from the
view the robot took at its last *Look*, and it is applied at the *Move*: it may therefore
be **stale**. -/
def lsimCompute (c : LConf) (n : ℕ) (i : Fin 3) (v : LView) : Phase × PCol × ℕ :=
  let here := (c i).1
  let col := (c i).2.2
  let dest (a : PAct) : ℕ :=
    match a with
    | .stay => here
    | .toC => if v.nbrs.1 = {PCol.C} then (nbrNum n here).1 else (nbrNum n here).2
    | .toB => if v.nbrs.1 = {PCol.B} then (nbrNum n here).1 else (nbrNum n here).2
  match (c i).2.1 with
  | .T =>
    if v.phases ⊆ {Phase.T, Phase.S} then
      let out := pDecide v.own v.nbrs col
      (.M, out.2, dest out.1)
    else if Phase.M ∈ v.phases then (.W, col, here)
    else (.T, col, here)
  | .M =>
    if Phase.T ∈ v.phases then (.M, col, here) else (.S, col, here)
  | .S =>
    if v.phases ⊆ {Phase.S, Phase.F} then (.F, col, here) else (.S, col, here)
  | .F =>
    if v.phases ⊆ {Phase.F, Phase.T} then (.T, col, here) else (.F, col, here)
  | .W =>
    if Phase.M ∈ v.phases then (.W, col, here) else (.T, col, here)

/-- The state of an asynchronous execution of `LSim`: the configuration, the snapshot each
robot holds, and the destination each robot holds. -/
structure LState where
  /-- the configuration -/
  conf : LConf
  /-- the snapshot each robot holds (`none` when it holds none) -/
  snap : Fin 3 → Option LView
  /-- the destination each robot holds (`none` when it holds none) -/
  act : Fin 3 → Option ℕ

/-- The effect of an atomic event on the state.

* a *Look* takes the snapshot of the view;
* the end of a *Compute* changes the light (the phase) and the simulated colour of the
  robot and makes it hold the destination it computed;
* a *Move* applies the destination the robot holds, which may be **stale**.

A robot that holds no snapshot cannot compute, and a robot that holds no destination
cannot move: the events of a robot that are out of order do nothing.  This is the
semantics of the shared layer (`MobilityMatters/Common/Async.lean`), with the decisions
resolved at the *Compute* (the shared layer resolves them at the *Move*, from the
configuration the robot saw at its last *Look*; the two are the same, since the decision
is computed from the snapshot). -/
def LState.run (s : LState) (n : ℕ) (e : Async.Event (Fin 3)) : LState :=
  match e with
  | .idle => s
  | .look i =>
    { s with snap := fun j => if j = i then some (lView s.conf i) else s.snap j }
  | .compute i =>
    match s.snap i with
    | none => s
    | some v =>
      let out := lsimCompute s.conf n i v
      { s with
        conf := fun j => if j = i then ((s.conf i).1, (out.1, out.2.1)) else s.conf j
        act := fun j => if j = i then some out.2.2 else s.act j }
  | .move i =>
    match s.act i with
    | none => s
    | some d =>
      { s with
        conf := fun j => if j = i then (d, (s.conf i).2) else s.conf j
        act := fun j => if j = i then none else s.act j }

/-- The initial configuration of the counterexample: `e` is `A` at node `0`, `f` is `B` at
node `1` and `g` is `C` at node `2`, all of them in the light `T`. -/
def lStart : LConf := fun i => match i with
  | ⟨0, _⟩ => (0, (.T, .A))
  | ⟨1, _⟩ => (1, (.T, .B))
  | ⟨2, _⟩ => (2, (.T, .C))

/-- The initial state of the counterexample. -/
def lStartState : LState := ⟨lStart, fun _ => none, fun _ => none⟩

/-- The **cycle** of the fair continuation: the events of the three robots, each of them
in the order *Look*, *Compute*, *Move*. -/
def cycle : List (Async.Event (Fin 3)) :=
  [.look fR, .compute fR, .move fR, .look gR, .compute gR, .move gR,
    .look eR, .compute eR, .move eR]

/-- The event of the fair continuation at the time `t`. -/
def contEvent (t : ℕ) : Async.Event (Fin 3) :=
  match t % 9 with
  | 1 => .look fR
  | 2 => .compute fR
  | 3 => .move fR
  | 4 => .look gR
  | 5 => .compute gR
  | 6 => .move gR
  | 7 => .look eR
  | 8 => .compute eR
  | _ => .move eR

/-- **The events of the counterexample.**  The report's four steps give the first eight
events; the ninth is the *Move* of `e`, which does not change the configuration (the
report does not count it).  The rest is the fair continuation. -/
def counterEvents : ℕ → Async.Event (Fin 3)
  | 0 => .look fR
  | 1 => .look gR
  | 2 => .compute fR
  | 3 => .move fR
  | 4 => .look eR
  | 5 => .compute eR
  | 6 => .compute gR
  | 7 => .move gR
  | 8 => .move eR
  | t + 9 => contEvent t

/-- The state of the counterexample after the first `t` events. -/
def lState (n : ℕ) : ℕ → LState
  | 0 => lStartState
  | t + 1 => (lState n t).run n (counterEvents t)

/-- The **simulated configuration**: the positions and the simulated colours of the robots
— the configuration of the simulated algorithm `P`. -/
def lSimulated (c : LConf) : Conf := fun i => ((c i).1, (c i).2.2)

/-- The configuration the counterexample reaches: `e` is `A'` at node `0` (in the light
`M`), `f` is `B` at node `2` and `g` is `C` at node `1`. -/
def lFinal : LConf := fun i => match i with
  | ⟨0, _⟩ => (0, (.M, .A'))
  | ⟨1, _⟩ => (2, (.M, .B))
  | ⟨2, _⟩ => (1, (.M, .C))

/-! ### The counterexample -/

/-- **The state of the counterexample after its nine events.**  The configuration is the
one the report describes: `e` is `A'` at node `0`, `f` is `B` at node `2` and `g` is `C` at
node `1`. -/
lemma lState_9 (hn : 5 ≤ n) : (lState n 9).conf = lFinal := by
  simp [lState, LState.run, lsimCompute, lView, lOcc, lPhases, lStart, lStartState,
    counterEvents, lFinal, pDecide, nbrNum]
  funext j
  fin_cases j <;> decide

/-- The configuration after the report's second step: `f` has executed `P` and moved to
the node `2`; `g` is still on the node `2`, with its decision taken. -/
def lConf2 : LConf := fun i => match i with
  | ⟨0, _⟩ => (0, (.T, .A))
  | ⟨1, _⟩ => (2, (.M, .B))
  | ⟨2, _⟩ => (2, (.T, .C))

/-- The configuration after the report's third step: `e` has executed `P` and become
`A'`; `g` has not moved yet. -/
def lConf3 : LConf := fun i => match i with
  | ⟨0, _⟩ => (0, (.M, .A'))
  | ⟨1, _⟩ => (2, (.M, .B))
  | ⟨2, _⟩ => (2, (.T, .C))

/-- **After the first four events** (the report's first two steps) `f` has moved to the
node `2`. -/
lemma lState_4 (hn : 5 ≤ n) : (lState n 4).conf = lConf2 := by
  simp [lState, LState.run, lsimCompute, lView, lOcc, lPhases, lStart, lStartState,
    counterEvents, lConf2, pDecide, nbrNum]
  funext j
  fin_cases j <;> decide

/-- **After the first six events** (the report's first three steps) `e` has become `A'`. -/
lemma lState_6 (hn : 5 ≤ n) : (lState n 6).conf = lConf3 := by
  simp [lState, LState.run, lsimCompute, lView, lOcc, lPhases, lStart, lStartState,
    counterEvents, lConf3, pDecide, nbrNum]
  funext j
  fin_cases j <;> decide

/-- **The simulated configuration of the counterexample** is the configuration of the
report: `A'` at node `0`, `C` at node `1` and `B` at node `2`. -/
lemma lSimulated_9 (hn : 5 ≤ n) : lSimulated (lState n 9).conf = pTarget := by
  rw [lState_9 hn]
  funext j
  fin_cases j <;> decide

/-! ### The fairness of the execution -/

/-- The event of the counterexample at the time `9 * (t + 1) + r`, for `r ≤ 9`. -/
lemma counterEvents_at (t : ℕ) (r : ℕ) (hr : r ≤ 9) :
    counterEvents (9 * (t + 1) + r) = contEvent (9 * t + r) := by
  have h : 9 * (t + 1) + r = (9 * t + r) + 9 := by omega
  rw [h, counterEvents]

/-- In the continuation, the robot `f` looks at the time `9 * t + 1`. -/
lemma contEvent_f_look (t : ℕ) : contEvent (9 * t + 1) = .look fR := by
  simp only [contEvent]
  rw [show (9 * t + 1) % 9 = 1 by omega]
  rfl

/-- In the continuation, the robot `f` computes at the time `9 * t + 2`. -/
lemma contEvent_f_compute (t : ℕ) : contEvent (9 * t + 2) = .compute fR := by
  simp only [contEvent]
  rw [show (9 * t + 2) % 9 = 2 by omega]
  rfl

/-- In the continuation, the robot `f` moves at the time `9 * t + 3`. -/
lemma contEvent_f_move (t : ℕ) : contEvent (9 * t + 3) = .move fR := by
  simp only [contEvent]
  rw [show (9 * t + 3) % 9 = 3 by omega]
  rfl

/-- In the continuation, the robot `g` looks at the time `9 * t + 4`. -/
lemma contEvent_g_look (t : ℕ) : contEvent (9 * t + 4) = .look gR := by
  simp only [contEvent]
  rw [show (9 * t + 4) % 9 = 4 by omega]
  rfl

/-- In the continuation, the robot `g` computes at the time `9 * t + 5`. -/
lemma contEvent_g_compute (t : ℕ) : contEvent (9 * t + 5) = .compute gR := by
  simp only [contEvent]
  rw [show (9 * t + 5) % 9 = 5 by omega]
  rfl

/-- In the continuation, the robot `g` moves at the time `9 * t + 6`. -/
lemma contEvent_g_move (t : ℕ) : contEvent (9 * t + 6) = .move gR := by
  simp only [contEvent]
  rw [show (9 * t + 6) % 9 = 6 by omega]
  rfl

/-- In the continuation, the robot `e` looks at the time `9 * t + 7`. -/
lemma contEvent_e_look (t : ℕ) : contEvent (9 * t + 7) = .look eR := by
  simp only [contEvent]
  rw [show (9 * t + 7) % 9 = 7 by omega]
  rfl

/-- In the continuation, the robot `e` computes at the time `9 * t + 8`. -/
lemma contEvent_e_compute (t : ℕ) : contEvent (9 * t + 8) = .compute eR := by
  simp only [contEvent]
  rw [show (9 * t + 8) % 9 = 8 by omega]
  rfl

/-- In the continuation, the robot `e` moves at the time `9 * t + 9`. -/
lemma contEvent_e_move (t : ℕ) : contEvent (9 * t + 9) = .move eR := by
  simp only [contEvent]
  rw [show (9 * t + 9) % 9 = 0 by omega]
  rfl

/-- **The event stream `counterEvents` is fair**: every robot looks, computes and
moves infinitely often.  This is the fairness of the asynchronous model of the report. -/
theorem counterFair : Async.Fair counterEvents := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_⟩
    · intro T
      refine ⟨9 * (T + 1) + 7, by omega, ?_⟩
      rw [counterEvents_at T 7 (by omega)]
      exact contEvent_e_look T
    · intro T
      refine ⟨9 * (T + 1) + 8, by omega, ?_⟩
      rw [counterEvents_at T 8 (by omega)]
      exact contEvent_e_compute T
    · intro T
      refine ⟨9 * (T + 1) + 9, by omega, ?_⟩
      rw [counterEvents_at T 9 (by omega)]
      exact contEvent_e_move T
  · refine ⟨?_, ?_, ?_⟩
    · intro T
      refine ⟨9 * (T + 1) + 1, by omega, ?_⟩
      rw [counterEvents_at T 1 (by omega)]
      exact contEvent_f_look T
    · intro T
      refine ⟨9 * (T + 1) + 2, by omega, ?_⟩
      rw [counterEvents_at T 2 (by omega)]
      exact contEvent_f_compute T
    · intro T
      refine ⟨9 * (T + 1) + 3, by omega, ?_⟩
      rw [counterEvents_at T 3 (by omega)]
      exact contEvent_f_move T
  · refine ⟨?_, ?_, ?_⟩
    · intro T
      refine ⟨9 * (T + 1) + 4, by omega, ?_⟩
      rw [counterEvents_at T 4 (by omega)]
      exact contEvent_g_look T
    · intro T
      refine ⟨9 * (T + 1) + 5, by omega, ?_⟩
      rw [counterEvents_at T 5 (by omega)]
      exact contEvent_g_compute T
    · intro T
      refine ⟨9 * (T + 1) + 6, by omega, ?_⟩
      rw [counterEvents_at T 6 (by omega)]
      exact contEvent_g_move T

/-! ### The SSYNC executions of `P` -/

/-- A **semi-synchronous execution** of `P`: in each round a non-empty set of robots
executes one atomic cycle on the same snapshot. -/
structure PSync (n : ℕ) where
  /-- the configuration at the beginning of each round -/
  conf : ℕ → Conf
  /-- the robots activated in each round -/
  sched : ℕ → Finset (Fin 3)
  /-- each round activates at least one robot -/
  nonempty : ∀ t, (sched t).Nonempty
  /-- the configurations are produced by the rounds -/
  step : ∀ t, conf (t + 1) = pRound (conf t) n (sched t)

/-- The configuration `c` is **reachable** under SSYNC from the start. -/
def PReachable (n : ℕ) (c : Conf) : Prop :=
  ∃ e : PSync n, e.conf 0 = pStart ∧ ∃ t, e.conf t = c

/-- The iterate of the rounds of a schedule. -/
def iterRound (n : ℕ) (c : Conf) (sched : ℕ → Finset (Fin 3)) : ℕ → Conf
  | 0 => c
  | t + 1 => pRound (iterRound n c sched t) n (sched t)

/-- The SSYNC execution that follows the schedule. -/
def execOf (n : ℕ) (c : Conf) (sched : ℕ → Finset (Fin 3))
    (h : ∀ t, (sched t).Nonempty) : PSync n where
  conf := iterRound n c sched
  sched := sched
  nonempty := h
  step := by intro t; rfl

/-- **In an execution that starts at the start configuration, the configuration of every
round is one of the five shapes.**  This is the closure lemma of the report. -/
lemma conf_shape (hn : 5 ≤ n) (e : PSync n) (h0 : e.conf 0 = pStart) (t : ℕ) :
    ∃ s : Shape, e.conf t = shapeConf s := by
  induction t with
  | zero => exact ⟨.start, h0.trans (by rfl)⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := round_shape hn s (e.sched t)
    refine ⟨s', ?_⟩
    rw [e.step t, hs, hs']

/-- **The target configuration is not one of the five shapes.** -/
lemma target_ne_shape (s : Shape) : pTarget ≠ shapeConf s := by
  cases s with
  | start => intro h; have := congrFun h fR; simp [pTarget, shapeConf] at this
  | swapped => intro h; have := congrFun h eR; simp [pTarget, shapeConf] at this
  | tower1 => intro h; have := congrFun h fR; simp [pTarget, shapeConf] at this
  | tower2 => intro h; have := congrFun h gR; simp [pTarget, shapeConf] at this
  | tower2a => intro h; have := congrFun h gR; simp [pTarget, shapeConf] at this

/-- **Theorem 2 of the report, first part.**  The simulated configuration the counterexample
reaches is not reachable by any SSYNC execution of `P`. -/
theorem not_reachable_target (hn : 5 ≤ n) : ¬ PReachable n pTarget := by
  rintro ⟨e, h0, t, ht⟩
  obtain ⟨s, hs⟩ := conf_shape hn e h0 t
  rw [ht] at hs
  exact target_ne_shape s hs

/-- **Theorem 2 of the report.**  For `φ = 1` there is an SSYNC algorithm `P` for three
robots (`pRound`, the rule table of `pDecide`), and an ASYNC execution of `LSim(P)` (the
events `counterEvents`, the fair continuation included), whose simulated configuration
after the report's four steps is not reachable by any SSYNC execution of `P`, on any ring
with `n ≥ 5`. -/
theorem theorem2 (hn : 5 ≤ n) :
    lSimulated (lState n 9).conf = pTarget ∧ ¬ PReachable n pTarget :=
  ⟨lSimulated_9 hn, not_reachable_target hn⟩

end MobilityMatters.Theorems.RingSyncAsyncCounterexample
