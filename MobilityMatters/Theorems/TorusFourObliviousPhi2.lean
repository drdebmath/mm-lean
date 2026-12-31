module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Lean

@[expose] public section

set_option linter.unusedVariables false

/-!
# Four oblivious robots explore a torus with visibility two, without chirality

**Linkage to the survey (artifact audit, hub task 331).**  Class: a result in its own model,
superseded for the generated rows.  Its finite check on the `9 × 9` torus (`explore_9_9`) is
replaced, for the generated rows, by `Theorems/TorusQ4Every.lean` (every torus with sides `≥ 9`;
`Survey/ExplorationLuminous/GeneratedTorus.lean`, `result_phi2`, `result_chirality_phi2`,
`open_phi2_answered`).  It is still used by `Survey/ExplorationLuminous/Proofs/TorusLibrary.lean`
(the library model `torusLibraryModel`, not a generated model) and imported by
`Survey/ExplorationLuminous/Proofs.lean`.  Records: the open question
`exploration-luminous/torus-fsync-perpetual-phi2/open/content-bd3e8624036ebc2db32b6eb4956273a73e714483dedaf40ef4f57157ca31187f`
and the rows
`obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1` / `_chirality_phi2_1`.  Reachable (root
import).

This file formalises the report `proof/torus-four-oblivious-phi2.md` (*Four oblivious robots
explore a torus with phi = 2 without chirality*), whose result is:

> **Answer: yes.** Algorithm **Q4** below, with four oblivious robots and 12 rules, explores
> every `C × R` torus with `C, R >= 9` perpetually, in the model of Darwich et al. (FSYNC,
> `phi = 2`, opaque robots, no common chirality, self-inconsistent frames, exclusive). The
> conjecture is false. With Theorem 2 of the same paper (three oblivious robots cannot do it),
> **four robots is optimal** for oblivious robots with `phi = 2`, with or without chirality.

## The model

The model is Darwich, Ulucan, Bramas, Lamani, Durand and Lafourcade, *Perpetual torus
exploration by myopic luminous robots*, TCS 2023, Section 3, as restated in Section 1 of the
report.

* The torus has `C * R` nodes `(i, j)`, with `i < C` and `j < R`; two nodes are adjacent when
  they differ by one step in one coordinate, the coordinates being taken modulo the sides.
  This is `MobilityMatters.Graphs.Topology.torusGraph`.
* Four robots.  They carry no light and no memory: they are **oblivious** (`|Cl| = 1`).  A
  configuration is a *set* of four nodes: the robots are anonymous, and the move a robot may
  make depends on its position only, so the set of reachable configurations does not depend
  on the labelling of the robots.
* **Visibility `phi = 2`.** A robot sees the subgraph induced by the nodes at graph distance
  at most two: besides its own node, the four neighbours, the four nodes at distance two in
  a straight line, and the four diagonal nodes.  The view is the occupancy of these twelve
  nodes, and it is a twelve-bit number, the bit `i` being the slot `i` — the convention of the
  code `search/torus-phi2/common.py`, whose rules are numbered by their mask.
* **Opacity.** The robots are opaque: a node at distance two in a straight line is hidden
  when the node between it and the robot is occupied ("if three robots are aligned, the two
  at the ends do not see each other").  A diagonal node is never hidden.
* **No chirality, self-inconsistent robots.** In every round and for every robot, the
  scheduler applies an arbitrary element of the dihedral group `D4` to the view: the robot
  computes `d = T(f(V))` and moves `f^{-1}(d)`.  A robot whose view has a nontrivial symmetry
  may be moved, at the scheduler's choice, along any image of `d` under that symmetry (the
  "ambiguous move" of the report).
* **Exclusivity.** Two robots never occupy one node, and never swap along an edge.  An
  algorithm for which some choice of the scheduler produces a collision or a swap is
  incorrect.
* **Perpetual exploration (PTE).** In every execution, every node is occupied infinitely
  often.  On a finite torus with a finite set of reachable configurations this is equivalent
  to: for every node `v`, the graph of the reachable configurations that do not occupy `v` is
  acyclic.  The checkers of the report use this test; so does this file, in the equivalent
  form "for every state, the set of nodes that some infinite execution from that state
  eventually avoids is empty" (`pteCheck`, `avoidFixpoint`).

## The proof, in outline

1. The rule table of **Q4** is transcribed from the report (`ruleTable`) and checked against
   the code `search/torus-phi2/algA.preset` (`ruleTable_eq_codeTable`, `ruleTable_masks`).
2. **Lemma 1 (travel)** is proved: the three robots of the travelling triple
   `{(0,0),(0,2),(1,1)}` have, whatever frame the scheduler gives them, the single possible
   move "one step to the east", so the triple translates rigidly towards its tip
   (`travel_possibleMoves`).
3. The **machine check** of the whole algorithm is carried out by the kernel on the torus
   `9 x 9` (`check9_9_eq`, `explore_9_9`): no collision, no swap, no undefined view, and
   every node of the torus visited infinitely often in every execution.  The number of
   reachable configurations and of edges is checked against the independent checker of the
   referee (`reachable_states_9_9`, `reachable_edges_9_9`).  The perpetual exploration test
   is not vacuous: it fails on an artificial graph with a cycle that avoids a node
   (`pteCheck_not_vacuous`).
4. The **lemmas of the report** that are local statements on the plane (Lemma 2, the
   meetings and the macro automaton; Lemma 3, the window; Lemma 4, the full laps) and the
   **global argument** (the drift and the two sweeps) are *not* formalised here; see the
   correspondence table.

## The method of the machine check

The check is a finite computation, run by the **kernel** (`decide`, with
`set_option maxHeartbeats 20000000 in`): it enumerates the configurations reachable from
the start of the report, and checks that (i) no combination of the moves of the robots
produces a collision or a swap, (ii) every robot of every reachable configuration sees a
view of the rule table, and (iii) every node of the torus is visited infinitely often in
every execution.

The size checked is the torus `9 x 9`, the smallest torus the model of the report allows
(the sides must be at least `n * phi + 1 = 9`).  The report checks all the tori
`9 <= C, R <= 40` with two independent programs (its own and the referee's); this file
checks the `9 x 9` torus only, the check being done by the kernel and not by compiled code.
The numbers of reachable configurations (`288`) and of edges (`297`) that the check
produces are the ones the independent checker of the referee reports
(`search/torus-phi2/review/rcheck.c`) on the same torus.

## Correspondence

| the report `proof/torus-four-oblivious-phi2.md` | Lean declaration | status |
|---|---|---|
| §1, the torus `C x R` | `Node`, `offsetNode`, `Cfg` | proved |
| §1, the view at `phi = 2`, the twelve slots | `slots`, `slotDX`, `slotDY`, `View`, `viewAt` | proved |
| §1, opacity | `opacity` | proved |
| §1, no chirality: the scheduler picks a frame in `D4` per robot and per round | `Sym`, `allSyms`, `symApply`, `symInv`, `action`, `possibleMoves` | proved |
| §1, exclusivity | `hasSwap`, `exclusive`, `admissible`, `successors` | proved |
| §1, perpetual exploration, and its acyclicity test | `pteCheck`, `avoidFixpoint`, `avoidVal`, `predIdx` | proved |
| §4.1, the twelve rules of **Q4** | `ruleTable` | proved |
| §4.1, the transcription against the code `search/torus-phi2/algA.preset` | `ruleTable_eq_codeTable`, `ruleTable_masks` | proved |
| §4.1, the start: the triple `{(0,0),(0,2),(1,1)}` and the landmark `(-4,2)` | `startCfg` | proved |
| §4.1, **Lemma 1** (travel) | `travel_possibleMoves`, `tripleViews` | proved |
| §4.3, **Lemma 2** (meetings, macro automaton) | — | not formalised in this file; proved in `TorusQ4Every` (`meeting_run`; the macro automaton: `cycle`) |
| §4.3, **Lemma 3** (the window) | — | not formalised in this file; proved in `TorusQ4Every` (`half_cycle`) |
| §4.3, **Lemma 4** (full laps) | — | not formalised in this file; proved in `TorusQ4Every` (`full_cycle`) |
| §4.3, the theorem (PTE for all `C, R >= 9`) | `FourObliviousExplore`, `explore_9_9` | proved for `C = R = 9` here; the general case (every torus with `C, R >= 9`) is proved in `Theorems/TorusQ4Every.lean` (`q4_explores`, `q4_solves`; rows `phi2_1` / `chirality_phi2_1`) |
| §5, the machine check on the tori `9 <= C, R <= 40` | `check9_9_eq` | proved for `C = R = 9` (the report checks up to `40`) |
| §5, the numbers of the independent checker of the referee | `reachable_states_9_9`, `reachable_edges_9_9` | proved |
| §5, the machine check is not vacuous | `pteCheck_not_vacuous` | proved |
| §6, the caveat on the reading of opacity | — | **not** formalised |
-/

namespace MobilityMatters.Theorems.TorusFourObliviousPhi2

/-! ## The model -/

/-- The twelve slots of the `phi = 2` view of a robot, in the order of the code
`search/torus-phi2/common.py` (the list `SLOTS`): the four neighbours (east, north, west,
south), the four nodes at distance two in a straight line, and the four diagonal nodes.  The
first coordinate is the `x`-coordinate (east), the second the `y`-coordinate (north). -/
def slots : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (0, 2), (-2, 0), (0, -2),
    (1, 1), (-1, 1), (-1, -1), (1, -1)]

/-- The `x`-coordinate of the slot `i`. -/
def slotDX : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => -2
  | 7 => 0
  | 8 => 1
  | 9 => -1
  | 10 => -1
  | _ => 1

/-- The `y`-coordinate of the slot `i`. -/
def slotDY : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => 0
  | 5 => 2
  | 6 => 0
  | 7 => -2
  | 8 => 1
  | 9 => 1
  | 10 => -1
  | _ => -1

/-- The indices of the twelve slots. -/
def slotIdxs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The slot `i` of the list `slots` is the one with the offsets `slotDX i` and `slotDY i`. -/
theorem slots_get (i : Fin 12) : slots.getD i.val (0, 0) = (slotDX i.val, slotDY i.val) := by
  fin_cases i <;> decide

/-- The index of the slot with the offset `(dx, dy)`, when there is one. -/
def slotIndex (dx dy : Int) : Option Nat := slots.idxOf? (dx, dy)

/-- A **view**: the occupancy of the twelve slots of the `phi = 2` neighbourhood of a robot.
It is a twelve-bit number, the bit `i` being the slot `i`; this is the convention of the
code, whose rules are numbered by the mask of their view. -/
abbrev View := Nat

/-- The mask of the view in which the nodes at the given offsets are occupied.  (The slots
are distinct, so the mask is the sum of the powers of two of the slots.) -/
def maskOf (offsets : List (Int × Int)) : Nat :=
  offsets.foldl (fun m o =>
    match slotIndex o.1 o.2 with
    | none => m
    | some i => m + (Nat.shiftLeft 1 i)) 0

/-- A move of a robot: stay put, or step in one of the four directions. -/
inductive Move where
  /-- Stay put. -/
  | idle
  /-- One step to the east. -/
  | e
  /-- One step to the north. -/
  | n
  /-- One step to the west. -/
  | w
  /-- One step to the south. -/
  | s
  deriving DecidableEq, Repr

/-- The offset of a move. -/
def moveOffset : Move → Int × Int
  | .idle => (0, 0)
  | .e => (1, 0)
  | .n => (0, 1)
  | .w => (-1, 0)
  | .s => (0, -1)

/-- The move whose offset is `(dx, dy)`. -/
def moveOfOffset (dx dy : Int) : Move :=
  if dx = 1 && dy = 0 then .e
  else if dx = 0 && dy = 1 then .n
  else if dx = -1 && dy = 0 then .w
  else if dx = 0 && dy = -1 then .s
  else .idle

/-- A symmetry of the square: an element of the dihedral group `D4`.  The four rotations
come first (counterclockwise), then the four reflections (a reflection composed with a
rotation).  The scheduler picks one of them for every robot in every round (the model of the
report: no common chirality, self-inconsistent frames). -/
abbrev Sym := Fin 8

/-- The image of the offset `(dx, dy)` under the symmetry `sigma`. -/
def symApply (sigma : Sym) (dx dy : Int) : Int × Int :=
  match sigma.val with
  | 0 => (dx, dy)
  | 1 => (-dy, dx)
  | 2 => (-dx, -dy)
  | 3 => (dy, -dx)
  | 4 => (-dx, dy)
  | 5 => (-dy, -dx)
  | 6 => (dx, -dy)
  | _ => (dy, dx)

/-- The inverse of a symmetry: a reflection is its own inverse, and the inverse of the
rotation by `k` quarter turns is the rotation by `4 - k` quarter turns. -/
def symInv (sigma : Sym) : Sym :=
  match sigma.val with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | _ => sigma

/-- The eight symmetries of the square. -/
def allSyms : List Sym := List.finRange 8

/-- The permutation of the twelve slots induced by each of the eight symmetries: the slot `i`
is carried to the slot `slotPerms sigma i`.  These are the permutations of the code
`common.py` (`tview`); `slotPerms_correct` checks them against `symApply`. -/
def slotPerms : Array (Array Nat) :=
  #[#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    #[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8],
    #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
    #[3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10],
    #[2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10],
    #[3, 2, 1, 0, 7, 6, 5, 4, 10, 9, 8, 11],
    #[0, 3, 2, 1, 4, 7, 6, 5, 11, 10, 9, 8],
    #[1, 0, 3, 2, 5, 4, 7, 6, 8, 11, 10, 9]]

/-- The table `slotPerms` gives the permutation of the slots induced by each symmetry. -/
theorem slotPerms_correct :
    ∀ (sigma : Sym) (i : Fin 12),
      (slotPerms.getD sigma.val #[]).getD i.val 0 =
        (match symApply sigma (slotDX i.val) (slotDY i.val) with
        | (dx, dy) => (slotIndex dx dy).getD 0) := by
  intro sigma i
  fin_cases sigma <;> fin_cases i <;> decide

/-- The image of a move under a symmetry. -/
def moveAct (sigma : Sym) (m : Move) : Move :=
  let (dx, dy) := moveOffset m
  let (x, y) := symApply sigma dx dy
  moveOfOffset x y

/-- The action of a symmetry on a view: the occupancy of a slot is carried to the image of
the slot, as in the code (`common.py`, the function `tview`). -/
def viewAct (sigma : Sym) (v : View) : View :=
  let perm := slotPerms.getD sigma.val #[]
  slotIdxs.foldl (fun m i =>
    if Nat.testBit v i then m + (Nat.shiftLeft 1 (perm.getD i 0)) else m) 0

/-- The twelve rules of the algorithm **Q4**, transcribed from the table of Section 4.1 of
the report: the visible robots, as offsets in the frame of the rule, and the move in that
frame.  The rules are listed in the order of the code (by increasing mask). -/
def ruleTable : List (View × Move) :=
  [(maskOf [], .idle),                       -- alone
   (maskOf [(1, 0)], .w),                    -- a robot at the east neighbour
   (maskOf [(2, 0)], .e),                    -- a robot at the east distance two
   (maskOf [(1, 1)], .idle),                 -- a robot on the diagonal
   (maskOf [(1, 0), (1, 1)], .idle),         -- a robot at the east and one on the diagonal
   (maskOf [(-1, 0), (0, -1), (1, 1)], .e),  -- the ambiguous rule
   (maskOf [(2, 0), (1, 1)], .n),            -- a wing of the travelling triple
   (maskOf [(0, -1), (2, 0), (1, 1)], .e),    -- the other wing
   (maskOf [(2, 0), (0, 2), (1, 1)], .idle),
   (maskOf [(2, 0), (-2, 0), (1, 1)], .idle),
   (maskOf [(1, 1), (-1, 1)], .s),           -- the tip of the travelling triple
   (maskOf [(1, 1), (-1, 1), (-1, -1)], .idle)]

/-- The rule table of the code `search/torus-phi2/algA.preset`, the file the search wrote:
the number of the rule (which is the mask of its view) and the move. -/
def codeTable : List (View × Move) :=
  [(0, .idle), (1, .w), (16, .e), (256, .idle), (257, .idle), (268, .e), (272, .n),
    (280, .e), (304, .idle), (336, .idle), (768, .s), (1792, .idle)]

/-- **The transcription of the rule table is correct.**  The table of this file, read on the
views of the report (Section 4.1), is the table of the code `search/torus-phi2/algA.preset`:
the twelve rules have the masks and the moves of the code. -/
theorem ruleTable_eq_codeTable : ruleTable = codeTable := by decide

/-- The masks of the twelve rules, in the order of the code: the numbers of the rules in
`search/torus-phi2/algA_sol.txt`. -/
theorem ruleTable_masks : ruleTable.map Prod.fst =
    [0, 1, 16, 256, 257, 268, 272, 280, 304, 336, 768, 1792] := by decide

/-- The rule of the algorithm on a **canonical** view: the move, in the frame of the rule.
It is `none` when the view is not one of the twelve representatives of the table. -/
def ruleOn (v : View) : Option Move :=
  match ruleTable.find? fun r => r.1 == v with
  | some r => some r.2
  | none => none

/-- The action of the algorithm on the view `v` in the frame `sigma`: the robot computes
`T(sigma . v)` and moves `sigma^{-1}` of that move (Section 1 of the report). -/
def action (sigma : Sym) (v : View) : Option Move :=
  match ruleOn (viewAct sigma v) with
  | none => none
  | some m => some (moveAct (symInv sigma) m)

/-- The moves the scheduler can force on a robot with the view `v`: the images of the rule
under the eight frames.  A view with a symmetry gives two possible moves: the "ambiguous
move" of the report.  The list is empty when the orbit of `v` is not in the rule table, that
is, when the robot sees a view the algorithm does not know. -/
def possibleMoves (v : View) : List Move :=
  (allSyms.filterMap fun sigma => action sigma v).eraseDups

/-! ### The torus -/

/-- A node of the torus: the pair of its coordinates, `x < C` and `y < R`. -/
abbrev Node := Nat × Nat

/-- The step `d` modulo `m`; a number below `m`. -/
def stepMod (m : ℕ) (d : Int) : Nat :=
  match d with
  | 0 => 0
  | 1 => 1 % m
  | 2 => 2 % m
  | -1 => (m - 1) % m
  | -2 => (m - 2) % m
  | _ => 0

/-- The node at the offset `(dx, dy)` from the node `p` on the torus `C x R`. -/
def offsetNode (C R : ℕ) (p : Node) (dx dy : Int) : Node :=
  ((p.1 + stepMod C dx) % C, (p.2 + stepMod R dy) % R)

/-- The lexicographic comparison of two nodes. -/
def nodeLt (a b : Node) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Insert a node into a list of nodes in increasing order. -/
def insertNode (p : Node) : List Node → List Node
  | [] => [p]
  | q :: l => if nodeLt p q then p :: q :: l else q :: insertNode p l

/-- The nodes of a list, in increasing lexicographic order. -/
def sortNodes : List Node → List Node
  | [] => []
  | p :: l => insertNode p (sortNodes l)

/-- A configuration of the four robots: the four nodes they occupy, in increasing
lexicographic order.  The robots are anonymous — the algorithm is oblivious and has a single
colour — so a configuration is a *set* of four nodes; the checkers of the report represent
it by its sorted list of nodes. -/
structure Cfg where
  /-- the nodes occupied by the robots, in increasing lexicographic order -/
  nodes : List Node
  deriving DecidableEq

/-- Two configurations are equal when they occupy the same nodes. -/
instance : BEq Cfg where
  beq := fun x y => decide (x = y)

/-- The configuration of the robots at the nodes of the list `l`, in increasing order. -/
def Cfg.ofList (l : List Node) : Cfg := ⟨sortNodes l⟩

/-- The node the robot at `p` moves to when it makes the move `m` on the torus `C x R`. -/
def moveNode (C R : ℕ) (p : Node) (m : Move) : Node :=
  let (dx, dy) := moveOffset m
  offsetNode C R p dx dy

/-- Clear the bit `k` of the mask `m`. -/
def clearBit (m : Nat) (k : Nat) : Nat :=
  if Nat.testBit m k then m - (Nat.shiftLeft 1 k) else m

/-- The **opacity** of the paper: the node at distance two in a straight line is hidden when
the node between it and the robot is occupied ("if three robots are aligned, the two at the
ends do not see each other").  The diagonals are never hidden. -/
def opacity (m : Nat) : Nat :=
  let hide (mm : Nat) (straight neighbour : Nat) : Nat :=
    if Nat.testBit mm neighbour then clearBit mm straight else mm
  hide (hide (hide (hide m 4 0) 6 2) 5 1) 7 3

/-- The view of the robot at the node `p` of the configuration `c` on the torus `C x R`: the
occupancy of the twelve nodes at distance at most two, with the opacity of the paper. -/
def viewAt (C R : ℕ) (c : Cfg) (p : Node) : View :=
  let raw := slotIdxs.foldl (fun m i =>
    if decide (offsetNode C R p (slotDX i) (slotDY i) ∈ c.nodes)
    then m + (Nat.shiftLeft 1 i) else m) 0
  opacity raw

/-- The view of the robot at the node `p` on the **plane**, the configuration `c` being given
by its nodes in the plane: the occupancy of the twelve nodes at distance at most two, with
the opacity of the paper. -/
def planeView (c : List (Int × Int)) (p : Int × Int) : View :=
  let raw := slotIdxs.foldl (fun m i =>
    if decide ((p.1 + slotDX i, p.2 + slotDY i) ∈ c)
    then m + (Nat.shiftLeft 1 i) else m) 0
  opacity raw

/-- The moves the scheduler can force on the robot at the node `p` of the configuration `c`. -/
def robotMoves (C R : ℕ) (c : Cfg) (p : Node) : List Move :=
  possibleMoves (viewAt C R c p)

/-- The combinations of moves, one per robot. -/
def moveCombinations : List (List Move) → List (List Move)
  | [] => [[]]
  | l :: ls => l.flatMap fun m => (moveCombinations ls).map fun rest => m :: rest

/-- Do two robots exchange their nodes?  (Exclusivity: no swap along an edge.) -/
def hasSwap : List Node → List Node → Bool
  | [], _ => false
  | o :: os, n :: ns => (os.zip ns).any (fun p => p.1 == n && p.2 == o) || hasSwap os ns
  | _, _ => false

/-- The configurations the scheduler can produce in one round from the configuration `c`,
without the exclusivity check: the destination of each robot, for every combination of the
moves the scheduler may force on them. -/
def rawSuccessors (C R : ℕ) (c : Cfg) : List (List Node) :=
  let opts := c.nodes.map (robotMoves C R c)
  (moveCombinations opts).map fun combo =>
    c.nodes.zip combo |>.map fun p => moveNode C R p.1 p.2

/-- The admissible successors of the configuration `c`, among the raw successors `raws`: the
configurations the scheduler can produce in one round without a collision and without a
swap (exclusivity). -/
def admissible (c : Cfg) (raws : List (List Node)) : List Cfg :=
  (raws.filterMap fun dests =>
    if dests.Nodup && !hasSwap c.nodes dests then some (Cfg.ofList dests) else none).eraseDups

/-- The successors of the configuration `c` on the torus `C x R`: the configurations the
scheduler can produce in one round.  A combination of the moves of the four robots is
admissible when it produces neither a collision nor a swap (exclusivity). -/
def successors (C R : ℕ) (c : Cfg) : List Cfg := admissible c (rawSuccessors C R c)

/-- Is the configuration `c` **exclusive**?  No combination of the moves of the robots
produces a collision or a swap. -/
def exclusive (C R : ℕ) (c : Cfg) : Bool :=
  (rawSuccessors C R c).all fun dests => dests.Nodup && !hasSwap c.nodes dests

/-- Does every robot of the configuration `c` see a view the algorithm knows?  Equivalently,
the orbit of its view under `D4` is one of the twelve representatives of the rule table. -/
def viewsDefined (C R : ℕ) (c : Cfg) : Bool :=
  c.nodes.all fun p => !(robotMoves C R c p).isEmpty

/-! ### The start -/

/-- The start of the algorithm: the travelling triple `{(0,0),(0,2),(1,1)}` and the landmark
`(-4, 2)` (Section 4.1 of the report).  The landmark is four steps behind the tip, out of
sight of the triple. -/
def startCfg (C R : ℕ) : Cfg :=
  Cfg.ofList [(0, 0), (0, 2), (1, 1), ((C - 4) % C, 2 % R)]

/-- The start configuration of the algorithm, on the torus `C x R`: the triple and the
landmark, at the nodes of the report. -/
theorem startCfg_eq (C R : ℕ) : (startCfg C R).nodes =
    sortNodes [(0, 0), (0, 2), (1, 1), ((C - 4) % C, 2 % R)] := rfl

/-! ### Lemma 1: the travelling triple -/

/-- The travelling triple `> = {(0,0),(0,2),(1,1)}` of the report: the two wings at
`(0,0)` and `(0,2)` and the tip at `(1,1)`. -/
def triple : List (Int × Int) := [(0, 0), (0, 2), (1, 1)]

/-- The three views of the travelling triple on the plane: the view of the robot at `(0,0)`,
the one at `(0,2)` and the one at `(1,1)` (the tip). -/
def tripleViews : View × View × View :=
  (planeView triple (0, 0), planeView triple (0, 2), planeView triple (1, 1))

/-- The three views of the travelling triple are the masks `288` (the wing at `(0,0)`, which
sees the other wing at distance two and the tip on the diagonal), `2176` (the wing at
`(0,2)`) and `1536` (the tip, which sees the two wings on the diagonals). -/
theorem tripleViews_eq : tripleViews = (288, 2176, 1536) := by decide

/-- **Lemma 1 (travel) of the report.**  Each of the three robots of the travelling triple
has exactly one possible move, and it is the step to the east: whatever frame the scheduler
gives to the robot, the triple translates rigidly towards its tip, one node per round. -/
theorem travel_possibleMoves :
    possibleMoves tripleViews.1 = [.e] ∧
    possibleMoves tripleViews.2.1 = [.e] ∧
    possibleMoves tripleViews.2.2 = [.e] := by decide

/-! ### The reachable configurations -/

/-- The configurations reachable from `c0` on the torus `C x R`, by breadth-first search:
the configurations the scheduler can produce in finitely many rounds, each with the raw
successors (the destinations of the robots, before the exclusivity check) that lead to it. -/
def reachableRaw (C R : ℕ) (c0 : Cfg) : List (Cfg × List (List Node)) :=
  let rec go : Nat → List Cfg → List Cfg → List (Cfg × List (List Node)) → List (Cfg × List (List Node))
    | 0, _, _, acc => acc
    | fuel + 1, todo, seen, acc =>
      match todo with
      | [] => acc
      | c :: rest =>
        let raw := rawSuccessors C R c
        let fresh := (admissible c raw).filter fun s => !seen.contains s
        go fuel (rest ++ fresh) (seen ++ fresh) (acc ++ [(c, raw)])
  go 100000 [c0] [c0] []

/-- The configurations reachable from `c0` on the torus `C x R`. -/
def reachable (C R : ℕ) (c0 : Cfg) : List Cfg := (reachableRaw C R c0).map Prod.fst

/-- The successors of each of the states `states`, as indices in `states`. -/
def succIndices (states : List Cfg) (raws : List (List (List Node))) : List (List Nat) :=
  (states.zip raws).map fun p =>
    (admissible p.1 p.2).filterMap fun s => states.findIdx? fun u => u == s

/-- The number of edges of the graph of the reachable configurations. -/
def reachableEdges (succs : List (List Nat)) : Nat := (succs.map List.length).sum

/-! ## The perpetual exploration test -/

/-- The mask of the nodes occupied by the configuration `c` on the torus `C x R`: the bit
`x + C * y` is set when the node `(x, y)` is occupied.  (The nodes are distinct, so the mask
is the sum of the powers of two of the nodes.) -/
def occMask (C R : ℕ) (c : Cfg) : Nat :=
  c.nodes.foldl (fun m p => m + (Nat.shiftLeft 1 (p.1 + C * p.2))) 0

/-- The mask of all the nodes of the torus `C x R`. -/
def allMask (C R : ℕ) : Nat := Nat.sub (Nat.shiftLeft 1 (C * R)) 1

/-- The `n`-th element of a list, replaced by `v`. -/
def setNth : Nat → α → List α → List α
  | 0, v, _ :: l => v :: l
  | n + 1, v, x :: l => x :: setNth n v l
  | _, _, [] => []

/-- The successors of each state of the list `states`, as indices in `states`. -/
def succIdx (C R : ℕ) (states : List Cfg) : List (List Nat) :=
  states.map fun s =>
    (successors C R s).filterMap fun t => states.findIdx? fun u => u == t

/-- The value of the fixpoint at the state `s`, given the values at the successors: the
nodes that the state does not occupy and that none of its successors can avoid. -/
def avoidVal (notOcc : List Nat) (succs : List (List Nat)) (ys : List Nat) (s : Nat) : Nat :=
  match succs.getD s [] with
  | [] => notOcc.getD s 0
  | k :: ks => ks.foldl (fun acc j => Nat.land acc (ys.getD j 0))
      (Nat.land (notOcc.getD s 0) (ys.getD k 0))

/-- The predecessors of each state: the states whose value depends on it (a state depends on
the states it can go to). -/
def predIdx (succs : List (List Nat)) : List (List Nat) :=
  let n := succs.length
  let indexed := (List.range n).zip succs
  let rec go : Nat → List (List Nat)
    | 0 => []
    | t + 1 =>
      ((indexed.filter fun p => p.2.any fun k => k == t).map Prod.fst) :: go t
  (go n).reverse

/-- The greatest set of nodes that some infinite execution from a state eventually avoids:
the greatest fixpoint of the operator "the nodes no successor can avoid".  It is the empty
set at every state exactly when every node is visited infinitely often in every execution.

The fixpoint is computed by a chaotic iteration: the value of a state is recomputed when one
of the states it depends on has changed.  Since the operator is decreasing and the iteration
starts from the set of all the nodes, the limit is the greatest fixpoint. -/
def avoidFixpoint (full : Nat) (notOcc : List Nat) (succs : List (List Nat))
    (preds : List (List Nat)) : List Nat :=
  let rec go : Nat → List Nat → List Nat → List Nat
    | 0, ys, _ => ys
    | fuel + 1, ys, work =>
      match work with
      | [] => ys
      | s :: rest =>
        let new := avoidVal notOcc succs ys s
        if new == ys.getD s 0 then go fuel ys rest
        else
          let ys' := setNth s new ys
          go fuel ys' ((preds.getD s []) ++ rest)
  go 1000000 (List.replicate notOcc.length full) (List.range notOcc.length)

/-- **The perpetual exploration test.**  On the torus `C x R`, from the reachable
configurations `states` and the successors `succs` of each of them (as indices in `states`):
every node of the torus is visited infinitely often in every execution.  This is the test of
the report (Section 1): for every node `v`, the graph of the reachable configurations that
do not occupy `v` is acyclic.

The test also checks that the fixpoint has been reached: the value of every state is
stable. -/
def pteCheck (C R : ℕ) (states : List Cfg) (succs : List (List Nat)) : Bool :=
  let occ := states.map (occMask C R)
  let notOcc := occ.map fun m => allMask C R - m
  let preds := predIdx succs
  let ys := avoidFixpoint (allMask C R) notOcc succs preds
  let stable := (List.range occ.length).all fun s => avoidVal notOcc succs ys s == ys.getD s 0
  stable && ys.all fun m => m == 0

/-- The machine check of the torus `C x R`, from the reachable configurations `states`, the
raw successors `raws` of each of them and the successors `succs` (as indices in `states`):
the algorithm **Q4** explores the torus perpetually, no two robots ever collide or swap,
and no robot ever sees a view the algorithm does not know. -/
def checkStates (C R : ℕ) (states : List Cfg) (raws : List (List (List Node)))
    (succs : List (List Nat)) : Bool :=
  -- exclusivity: no combination of the moves produces a collision or a swap
  let excl := (states.zip raws).all fun p =>
    p.2.all fun dests => dests.Nodup && !hasSwap p.1.nodes dests
  -- every state has a successor: no robot ever sees a view the algorithm does not know
  -- (such a state would be a dead end, and the exploration test would fail)
  let alive := (succs.map List.length).all fun n => 0 < n
  excl && alive && pteCheck C R states succs

/-- The graph of the reachable configurations of the torus `C x R`: the reachable
configurations, the raw successors of each of them, and the successors of each of them (as
indices in the list of the configurations). -/
def graph (C R : ℕ) : List Cfg × List (List (List Node)) × List (List Nat) :=
  let acc := reachableRaw C R (startCfg C R)
  let states := acc.map Prod.fst
  let raws := acc.map Prod.snd
  (states, raws, succIndices states raws)

/-- The graph of the reachable configurations of the torus `9 x 9`. -/
def graph9_9 : List Cfg × List (List (List Node)) × List (List Nat) := graph 9 9

/-- The machine check of the torus `C x R`: the algorithm **Q4** explores it perpetually,
no two robots ever collide or swap, and no robot ever sees a view the algorithm does not
know. -/
def checkTorus (C R : ℕ) : Bool :=
  let g := graph C R
  checkStates C R g.1 g.2.1 g.2.2

/-- The machine check of the torus `9 x 9`, together with the number of reachable
configurations and of edges of the graph of the reachable configurations. -/
def check9_9 : Bool :=
  let g := graph9_9
  (checkStates 9 9 g.1 g.2.1 g.2.2) && (decide (g.1.length = 288)) &&
    (decide ((g.2.2.map List.length).sum = 297))

/-- **The general statement of the report.**  On every torus `C x R` with `C, R >= 9`, the
algorithm **Q4** — four oblivious robots, twelve rules, visibility two, no chirality — leaves
every node occupied infinitely often in every execution (the perpetual exploration of
Darwich et al., and the refutation of their conjecture that five robots are necessary).

The machine check of this file proves this for the torus `9 x 9` (`explore_9_9`); the
general case, the drift and sweep argument of the report (Section 4.3), is not formalised in
this file; it is proved in `Theorems/TorusQ4Every.lean` (`q4_explores`, `q4_solves`, for the
rows `phi2_1` and `chirality_phi2_1`). -/
def FourObliviousExplore (C R : ℕ) : Prop := checkTorus C R = true

/-- Two configurations of an artificial graph: the first one occupies the nodes `(0,0)`,
`(0,1)`, `(0,2)`, `(0,3)` of the torus, the second one the nodes `(1,0)`, ..., `(1,3)`. -/
def fakeStates : List Cfg :=
  [Cfg.ofList [(0, 0), (0, 1), (0, 2), (0, 3)], Cfg.ofList [(1, 0), (1, 1), (1, 2), (1, 3)]]

/-- The artificial graph of the two configurations: they are each other's successor, so the
graph has a cycle, and that cycle never occupies the node `(8, 0)` of the torus. -/
def fakeSuccs : List (List Nat) := [[1], [0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- **The perpetual exploration test is not vacuous.**  On the artificial graph of
`fakeStates`, which has a cycle avoiding the node `(8, 0)` of the torus, the test fails. -/
theorem pteCheck_not_vacuous : pteCheck 9 9 fakeStates fakeSuccs = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- **The machine check.**  On the torus `9 x 9`, the algorithm **Q4** of the report explores
the torus perpetually, for every choice of the scheduler; no two robots ever collide or
swap, and no robot ever sees a view that is not in the rule table.  There are `288`
reachable configurations and `297` edges, the numbers the independent checker of the
referee reports (`search/torus-phi2/review/rcheck.c`).

The check is carried out by the kernel (`decide`); the computation is the search over the
reachable configurations followed by the perpetual exploration test. -/
theorem check9_9_eq : check9_9 = true := by decide

/-- **The algorithm explores the torus `9 x 9` perpetually.**  Four oblivious robots with
visibility two explore a torus of sides `9` and `9` perpetually, without chirality: this is
the result of the report `proof/torus-four-oblivious-phi2.md` for the smallest torus its
model allows (the sides must be at least `n * phi + 1 = 9`). -/
theorem explore_9_9 : checkTorus 9 9 = true := by
  have h := check9_9_eq
  simp only [check9_9, Bool.and_eq_true] at h
  simpa only [checkTorus, graph9_9] using h.1.1

/-- The number of reachable configurations on the torus `9 x 9`: the same number as the
independent checker of the referee (`search/torus-phi2/review/rcheck.c`, which reports
`states=288` on the `9 x 9` torus). -/
theorem reachable_states_9_9 : (graph9_9).1.length = 288 := by
  have h := check9_9_eq
  simp only [check9_9, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

/-- The number of edges of the graph of the reachable configurations on the torus `9 x 9`:
the same number as the independent checker of the referee (`rcheck.c` reports `edges=297`). -/
theorem reachable_edges_9_9 : reachableEdges (graph9_9).2.2 = 297 := by
  have h := check9_9_eq
  simp only [check9_9, Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

end MobilityMatters.Theorems.TorusFourObliviousPhi2
