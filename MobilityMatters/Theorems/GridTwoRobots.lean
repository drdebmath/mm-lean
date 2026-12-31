module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColours

@[expose] public section

set_option linter.unusedVariables false

/-!
# Two robots cannot explore a grid terminally (FSYNC, `φ = 1`, no chirality): the local part

Linkage (audit task 328): class (d), superseded.  This file works in its own shape model on top
of `GridThreeRobotsTwoColours.lean`; the proof of the report's Theorem 1 that answers the row
`open_grid_fsync_stop_exploration_luminous_0` (record
`exploration-luminous/grid-fsync-stop/open/content-8c435d4577f0dd7bedda783a6ba979ab7df582ecb97dc8d0c2c9adac23235065`)
was later carried out in the general grid model (`Assemble/LuminousGrid.lean`) without this
file: Lemma 2 `GridTwoRobotsGlobal.pair_freeze`, Lemma 4 `GridTwoRobotsCentre.centre`,
Lemmas 5 and 6 `GridTwoRobotsStrip.stripNS`, Theorem 1 `GridTwoRobotsTheorem.twoRobotsFail`
and `GridTwoRobotsTheorem.open_question_answered`.  Its only user is the library-model file
`Survey/ExplorationLuminous/Proofs/GridLibrary.lean` (`forcedDirs_check`, recorded as an
ingredient of the vacuous library-model discharges).  Reachable (root import).

This file formalises **result (A)** of the report `proof/grid-two-robots.md`
(*Terminating grid exploration, FSYNC, phi = 1, no chirality: two robots are impossible;
three robots with two colours suffice*), Section 4.1, namely its Theorem 1:

> **Theorem 1.**
> - Let `A` be any algorithm for 2 robots with `k` colours (FSYNC, `phi = 1`, no chirality,
>   towers allowed). Let `N(k) = 10^5 k^4`.
> - On every `m x n` grid with `m, n >= N(k)`, from every initial configuration, `A` has an
>   execution in which some node is never visited.
> - Hence `A` solves neither terminating nor perpetual exploration.

The report proves Theorem 1 by a long adversary argument: the adversary is the scheduler's
choice of frame.  In this formalisation the argument is split into a **local part** (the
symmetry of the views, Lemma 1; the confinement of a lone robot, Lemma 3) and a **global part**
(the "freeze" of two separated robots, Lemma 2, which needs the two-robot dynamics over many
rounds; the "centre" Lemma 4 and the two strip lemmas, Lemmas 5 and 6, with the greedy window
and the final counting).

**This file formalises the model and the local part (Lemmas 1 and 3).**  The global part
(Lemmas 2, 4, 5, 6 and the counting, and hence the full Theorem 1) is **not** formalised in this
file; it is proved in the general grid model by the files named in the linkage paragraph above
(Lemma 2 as `GridTwoRobotsGlobal.pair_freeze`).

## The model

The model of Nagahama, Ooshita and Inoue (IJNC 12(1), 2022, Sections 2.1-2.3), as in
Section 1 of the report and reused from `MobilityMatters.Theorems.GridThreeRobotsTwoColours`:

* an anonymous `m x n` grid; a node is a pair `(row, column)`; rows are numbered from north
  and columns from west;
* two robots (`Fin 2`), each with a light of one of `k` colours and no other memory; several
  robots may share a node (a **tower**), and swaps along an edge are allowed;
* rounds are **FSYNC**: in every round every robot looks, computes and moves;
* the **view** (`φ = 1`) of a robot is its own colour, the content of its own node, and the
  contents of its four neighbours; a neighbour that does not exist is a **wall**;
* **no chirality**: the robot cannot tell which of the eight symmetries of the square is the
  true one.  The rule table is written on the **canonical view**, the least of the eight
  permuted copies of the neighbourhood, and the direction the rule chooses is a direction of
  the canonical frame.  The scheduler picks, for every robot and every round, the frame that
  realises the canonical view (`framesShape`); the world direction of the move is the one the
  scheduler's frame assigns to it;
* **terminating exploration** means that every node is visited, and eventually no robot moves
  nor changes colour.

The reuse of the three-robot file is at the level of the *shape* of a neighbourhood: with two
robots, a neighbour holds either nothing or the other robot, so the **shape** of a
neighbourhood (which neighbours are walls, which one holds the other robot) determines
everything the adversary needs; this is the referee's correction E1 of the report ("the
stabiliser depends only on the wall/empty/occupied pattern, since at most one neighbour is
occupied; so the check is valid for every `k`").  The colours enter only through the index of
the rule table.

## The proof, in outline

1. **The shapes.**  `Shape` is the colour-free content of a node; `canonShape` and
   `frameShape` are the canonical view of a shape and the frame realising it;
   `framesShape` is the set of frames the scheduler may choose, and `stabShape` the
   stabiliser of the canonical view.  `forcedDirs` are the world directions on which all the
   frames agree, and `orbitDirs` the set of world directions the scheduler can realise when
   the rule chooses a given canonical direction.

2. **Lemma 1 (the report's Lemma 1, local symmetry).**  The world directions a robot can be
   *forced* to take -- those on which all the frames of the scheduler agree -- are exactly
   those of the report's list.  The check is a finite one, over the 39 shapes that occur with
   two robots (`forcedDirs_check`), and it does not depend on the number of colours.  The six
   cases of the report (interior / side / corner, the other robot adjacent or not) are the
   corollaries `lemma1_interior_alone`, `lemma1_interior_adjacent`, `lemma1_side_alone`,
   `lemma1_side_adjacent`, `lemma1_corner_alone`, `lemma1_corner_adjacent`.

3. **Lemma 1' (the orbits).**  For a *lone* robot (one that sees no other robot), the set of
   world directions the scheduler can realise when the rule chooses a canonical direction `d`
   is: all four directions (no wall seen), the inward direction or the two directions along
   the wall (one wall seen), the two directions that are not walls (two walls seen).  Again a
   finite check (`orbit_check`).

4. **Lemma 3 (the trap).**  A `2 x 2` block of the grid is a trap for a lone robot: from
   every node of the block, every direction the scheduler can realise leads back into the
   block.  The shape part is the finite check `trap_check` (the trap condition `trapCond` and
   the check `orbitCheckOne`); the geometric part (`block_trap_cond`, `block_trap_check`) says
   that the walls of a node of a block are among the two outward directions of the block
   (`nodeWalls_subset_blockOut`), and that the trap condition then holds.

5. **The adversary's step.**  `adversary_frame_keeps_in_block` is the local step of the
   adversary: for a lone robot in a block, the scheduler can choose a frame that realises
   the canonical view and sends the robot to another node of the block.  (This is the content
   of the `trapCond` and `orbitCheckOne` of the previous step, packaged for the model of
   Section 3 below.)

6. **What is missing.**  The report's *global* part: the freeze of Lemma 2 (the two-robots
   case, where the two robots see each other), the centre of Lemma 4, the two strip lemmas
   Lemmas 5 and 6 with the greedy window, and the final counting that turns the confinement
   of the robots into an unvisited node.  The corresponding statement of Theorem 1 is
   therefore **not** proved here (it is proved elsewhere, see the linkage paragraph); the file
   proves the model and the local lemmas, and the local step of the adversary.

## Correspondence

| the report `proof/grid-two-robots.md` | Lean | status |
|---|---|---|
| §1, the model of Nagahama, Ooshita and Inoue (IJNC 2022, §2.1-2.3) | `Shape`, `Cont`, `View`, `Bot`, `Config`, `step`, `Execution` | proved |
| §1, the view at `φ = 1`, walls shown as "bottom" | `shapeAt`, `nodeWalls`, `Cont.wall` | proved |
| §1, no chirality: the scheduler picks the frame among the eight symmetries | `canonShape`, `frameShape`, `framesShape`, `stabShape` | proved |
| §1, towers allowed | `Config` (several robots may share a node) | proved |
| §1, terminating exploration | `Execution` (the scheduler chooses the frames) | proved |
| §4.1, **Lemma 1** (local symmetry): the deterministic directions of a robot | `forcedDirs`, `forcedDirs_check`, `lemma1_interior_alone`, `lemma1_interior_adjacent`, `lemma1_side_alone`, `lemma1_side_adjacent`, `lemma1_corner_alone`, `lemma1_corner_adjacent` | proved |
| §4.1, the "orbit" of the rule's direction under the stabiliser | `orbitDirs`, `orbit_check` | proved |
| §4.1, **Lemma 3** (a lone robot is confined) | `trapCond`, `trap_check`, `block_trap_cond`, `block_trap_check` | proved (a `2 x 2` block, as the referee suggests) |
| §4.1, the adversary's local step (the trap) | `orbitCheckOne_spec`, `adversary_frame_keeps_in_block` | proved |
| §4.1, **Lemma 2** (the freeze of two separated robots) | `GridTwoRobotsGlobal.pair_freeze` | not here; proved in the general grid model |
| §4.1, **Lemma 4** (the centre), **Lemma 5** (the band depth), **Lemma 6** (the greedy window) | `GridTwoRobotsCentre.centre`, `GridTwoRobotsStrip.stripNS` | not here; proved in the general grid model |
| §4.1, **Theorem 1** (two robots cannot explore) | `GridTwoRobotsTheorem.twoRobotsFail` | not here; proved in the general grid model |
| §4.1, the constants `L = 2 k^2`, `N(k) = 10^5 k^4` | -- | **not** formalised: the bounds of `GridTwoRobotsCentre` and `GridTwoRobotsFail` are existential |
-/

namespace MobilityMatters.Theorems.GridTwoRobots

open MobilityMatters.Theorems.GridThreeRobotsTwoColours

/-! ## The model -/

/-- The **shape** of a node, as a robot sees it, forgetting the colours: a **wall** (the node
does not exist), an **empty** node, or a node holding the **other** robot.  With two robots
this is all there is: a neighbour holds either nothing or the other robot, and the colours
enter only through the index of the rule table. -/
inductive Shape where
  /-- A wall: the neighbour does not exist. -/
  | wall
  /-- An empty node. -/
  | empty
  /-- A node holding the other robot. -/
  | other
  deriving DecidableEq, Repr

instance : Fintype Shape where
  elems := {Shape.wall, Shape.empty, Shape.other}
  complete := by intro c; cases c <;> simp

/-- The `Cell` of the three-robot model that a shape corresponds to.  The correspondence
preserves the order used by the canonicalisation (an empty cell is the least, a wall the
greatest), so the canonical view of a shape is the canonical view of the corresponding
neighbourhood of cells. -/
def Shape.toCell : Shape → Cell
  | .wall => .wall
  | .empty => .empty
  | .other => .w1

/-- The shape of a `Cell` of the three-robot model. -/
def Cell.toShape : Cell → Shape
  | .wall => .wall
  | .empty => .empty
  | _ => .other

/-- The permuted shape: `permS σ sh` puts the content of the world direction `σ i` at the
place `i`. -/
def permS (σ : Dir → Dir) (sh : Dir → Shape) : Dir → Shape := fun d => sh (σ d)

/-- Equality of two shapes, as a Boolean test. -/
def shapeEq (a b : Dir → Shape) : Bool := decide (∀ d, a d = b d)

/-- The **canonical view** of a shape: the least of its eight permuted copies.  This is the
`best` of `search/grid2/model.py`, computed with the canonicalisation of the three-robot
file. -/
def canonShape (sh : Dir → Shape) : Dir → Shape :=
  fun d => Cell.toShape (canon (fun d' => (sh d').toCell) d)

/-- The frame that realises the canonical view of a shape. -/
def frameShape (sh : Dir → Shape) : Dir → Dir := canonFrame (fun d' => (sh d').toCell)

/-- The **frames** the scheduler may choose for a robot with the shape `sh`: the symmetries of
the square that realise the canonical view.  These are the frames of `view_of` in
`search/grid2/model.py`. -/
def framesShape (sh : Dir → Shape) : List (Dir → Dir) :=
  syms.filter fun σ => shapeEq (permS σ sh) (canonShape sh)

/-- The **stabiliser** of the canonical view of a shape: the symmetries that fix it.  A
canonical direction is *forced* (the same world direction in every frame) exactly when the
stabiliser fixes it. -/
def stabShape (sh : Dir → Shape) : List (Dir → Dir) :=
  syms.filter fun σ => shapeEq (permS σ (canonShape sh)) (canonShape sh)

/-- The canonical directions that are **forced**: those fixed by the stabiliser, and whose
canonical neighbour is not a wall (a robot cannot step into a wall; it stays). -/
def fixedDirs (sh : Dir → Shape) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d =>
    (stabShape sh).all (fun σ => σ d = d) && (canonShape sh) d ≠ .wall

/-- The world directions a robot with the shape `sh` can be **forced** to take: the forced
canonical directions, read in the world through the canonical frame.  This is the set
`det_world_dirs` of `search/grid2/lemmas.py`. -/
def forcedDirs (sh : Dir → Shape) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun w =>
    (Finset.univ : Finset Dir).filter (fun d => d ∈ fixedDirs sh && frameShape sh d = w) |>.Nonempty

/-- The **orbit** of a canonical direction `d` for the shape `sh`: the world directions the
scheduler can realise when the rule chooses `d`.  This is the set the report calls "the orbit
of the rule's direction under the stabiliser of the view". -/
def orbitDirs (sh : Dir → Shape) (d : Dir) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun w => (framesShape sh).any fun σ => σ d = w

/-- The wall directions of a shape. -/
def shapeWalls (sh : Dir → Shape) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d => sh d = .wall

/-- The directions of the other robot. -/
def shapeOthers (sh : Dir → Shape) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d => sh d = .other

/-- The number of walls of a shape. -/
def nWalls (sh : Dir → Shape) : ℕ := (shapeWalls sh).card

/-- The number of neighbours holding the other robot. -/
def nOthers (sh : Dir → Shape) : ℕ := (shapeOthers sh).card

/-- `all` over a `Finset`, as a Boolean test. -/
def allFinset {α : Type} (s : Finset α) (p : α → Bool) : Bool :=
  decide ((s.filter fun a => p a = false).card = 0)

/-! ### The grid -/

/-- The **wall directions** of a node `p` of the `m x n` grid: the directions whose neighbour
does not exist. -/
def nodeWalls (m n : ℕ) (p : Nat × Nat) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d => (nbrPos m n p d).isNone

/-- The **shape** of the neighbourhood of a robot at `p`, the other robot being at `q`: the
neighbour in the direction `d` is a wall if it does not exist, holds the other robot if it is
`q`, and is empty otherwise.  (When `q = p` no neighbour holds the other robot: the two
robots are in a tower.) -/
def shapeAt (m n : ℕ) (p q : Nat × Nat) : Dir → Shape := fun d =>
  match nbrPos m n p d with
  | none => .wall
  | some q' => if q' = q then .other else .empty

/-- The directions from `p` to `q`, when `q` is a neighbour of `p`. -/
def adjDirs (m n : ℕ) (p q : Nat × Nat) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d => nbrPos m n p d = some q

/-- The `L1` distance between two nodes. -/
def distL1 (p q : Nat × Nat) : ℕ :=
  (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

/-- The neighbour of `p` in the direction `d`, when it exists. -/
lemma nbrPos_eq_some_iff (m n : ℕ) (p q : Nat × Nat) (d : Dir) (hp : p.1 < m ∧ p.2 < n) :
    nbrPos m n p d = some q ↔
      (d = 0 ∧ (p.1 - 1, p.2) = q ∧ p.1 ≠ 0) ∨
      (d = 1 ∧ (p.1, p.2 + 1) = q ∧ p.2 + 1 < n) ∨
      (d = 2 ∧ (p.1 + 1, p.2) = q ∧ p.1 + 1 < m) ∨
      (d = 3 ∧ (p.1, p.2 - 1) = q ∧ p.2 ≠ 0) := by
  fin_cases d
  · by_cases h : p.1 = 0
    · simp [nbrPos, h]
    · by_cases h2 : p.1 - 1 < m ∧ p.2 < n
      · simp [nbrPos, h, h2]
      · simp [nbrPos, h, h2]
        omega
  · by_cases h : p.2 + 1 ≥ n
    · simp [nbrPos, h]
      omega
    · by_cases h2 : p.2 + 1 < n ∧ p.1 < m
      · simp [nbrPos, h, h2]
      · simp [nbrPos, h, h2]
        omega
  · by_cases h : p.1 + 1 ≥ m
    · simp [nbrPos, h]
      omega
    · by_cases h2 : p.1 + 1 < m ∧ p.2 < n
      · simp [nbrPos, h, h2]
      · simp [nbrPos, h, h2]
        omega
  · by_cases h : p.2 = 0
    · simp [nbrPos, h]
    · by_cases h2 : p.2 - 1 < n ∧ p.1 < m
      · simp [nbrPos, h, h2]
      · simp [nbrPos, h, h2]
        omega

/-- Two different directions lead to two different neighbours. -/
lemma nbrPos_inj (m n : ℕ) (p : Nat × Nat) (d₁ d₂ : Dir) (x : Nat × Nat)
    (hp : p.1 < m ∧ p.2 < n)
    (h₁ : nbrPos m n p d₁ = some x) (h₂ : nbrPos m n p d₂ = some x) : d₁ = d₂ := by
  rw [nbrPos_eq_some_iff m n p x d₁ hp] at h₁
  rw [nbrPos_eq_some_iff m n p x d₂ hp] at h₂
  rcases h₁ with h1 | h1 | h1 | h1 <;> rcases h₂ with h2 | h2 | h2 | h2 <;>
    simp_all only [Prod.ext_iff] <;> omega

/-! ### The walls of a node -/

/-- The northern neighbour of `p` does not exist iff `p` is on the northern wall. -/
lemma wall_north_iff (m n : ℕ) (p : Nat × Nat) (hp : p.1 < m ∧ p.2 < n) :
    (nbrPos m n p 0).isNone ↔ p.1 = 0 := by
  by_cases h : p.1 = 0
  · simp [nbrPos, h]
  · simp [nbrPos, h]
    omega

/-- The eastern neighbour of `p` does not exist iff `p` is on the eastern wall. -/
lemma wall_east_iff (m n : ℕ) (p : Nat × Nat) (hp : p.1 < m ∧ p.2 < n) :
    (nbrPos m n p 1).isNone ↔ p.2 + 1 ≥ n := by
  by_cases h : p.2 + 1 ≥ n
  · simp [nbrPos, h]
  · simp [nbrPos, h]
    omega

/-- The southern neighbour of `p` does not exist iff `p` is on the southern wall. -/
lemma wall_south_iff (m n : ℕ) (p : Nat × Nat) (hp : p.1 < m ∧ p.2 < n) :
    (nbrPos m n p 2).isNone ↔ p.1 + 1 ≥ m := by
  by_cases h : p.1 + 1 ≥ m
  · simp [nbrPos, h]
  · simp [nbrPos, h]
    omega

/-- The western neighbour of `p` does not exist iff `p` is on the western wall. -/
lemma wall_west_iff (m n : ℕ) (p : Nat × Nat) (hp : p.1 < m ∧ p.2 < n) :
    (nbrPos m n p 3).isNone ↔ p.2 = 0 := by
  by_cases h : p.2 = 0
  · simp [nbrPos, h]
  · simp [nbrPos, h]
    omega

/-- The wall directions of a node are the directions whose neighbour does not exist. -/
lemma nodeWalls_eq (m n : ℕ) (p : Nat × Nat) (hp : p.1 < m ∧ p.2 < n) (d : Dir) :
    d ∈ nodeWalls m n p ↔ (nbrPos m n p d).isNone := by
  simp [nodeWalls]

/-- The node `p` is in the **interior** of the grid: none of its neighbours is a wall. -/
def isInterior (m n : ℕ) (p : Nat × Nat) : Prop := nodeWalls m n p = ∅

/-- The node `p` is on a **side** of the grid: exactly one of its neighbours is a wall. -/
def isSide (m n : ℕ) (p : Nat × Nat) : Prop := (nodeWalls m n p).card = 1

/-- The node `p` is at a **corner** of the grid: two of its neighbours are walls. -/
def isCorner (m n : ℕ) (p : Nat × Nat) : Prop := (nodeWalls m n p).card = 2

/-! ### The shape of a node -/

/-- The walls of the shape of a node are the walls of the node. -/
lemma shapeWalls_shapeAt (m n : ℕ) (p q : Nat × Nat) :
    shapeWalls (shapeAt m n p q) = nodeWalls m n p := by
  ext d
  simp only [shapeWalls, nodeWalls, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hn : nbrPos m n p d with
  | none => simp [shapeAt, hn]
  | some q' => by_cases hq : q' = q <;> simp [shapeAt, hn, hq]

/-- The neighbours holding the other robot are the neighbours of `p` that hold `q`. -/
lemma shapeOthers_shapeAt (m n : ℕ) (p q : Nat × Nat) :
    shapeOthers (shapeAt m n p q) = adjDirs m n p q := by
  ext d
  simp only [shapeOthers, adjDirs, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hn : nbrPos m n p d with
  | none => simp [shapeAt, hn]
  | some q' => by_cases hq : q' = q <;> simp [shapeAt, hn, hq]

/-! ### Lemma 1: the local symmetry of the views -/

/-- The direction of the other robot, when the robot sees it (that is, when the other robot is
adjacent to it). -/
def otherDirOf (sh : Dir → Shape) : Option Dir :=
  if h : (shapeOthers sh).card = 1 then
    some ((shapeOthers sh).min' (Finset.card_pos.mp (by omega)))
  else none

/-- The **expected** forced world directions of a robot with the shape `sh`: the
classification of the report's Lemma 1, written as a function of the shape.  A shape with no
wall is the interior of the grid, a shape with one wall is a side, a shape with two walls is a
corner; the "other" direction is the direction of the other robot, when it is adjacent. -/
def expectedForced (sh : Dir → Shape) : Finset Dir :=
  let W := shapeWalls sh
  if h0 : W.card = 0 then
    match otherDirOf sh with
    | none => ∅
    | some u => {u, opp u}
  else if h1 : W.card = 1 then
    let w := W.min' (Finset.card_pos.mp (by omega))
    match otherDirOf sh with
    | none => {opp w}
    | some u => if u = rot 1 w ∨ u = rot 3 w then (Finset.univ : Finset Dir) \ {w} else {opp w}
  else if h2 : W.card = 2 then
    match otherDirOf sh with
    | none => ∅
    | some _ => (Finset.univ : Finset Dir) \ W
  else ∅

/-- The minimum of a singleton is its element. -/
lemma min'_eq_of_eq_singleton {α : Type} [LinearOrder α] (s : Finset α) (H : s.Nonempty)
    (a : α) (ha : s = {a}) : s.min' H = a := by
  rw [Finset.min'_eq_iff, ha]
  simp

/-- **Lemma 1 (the report's Lemma 1), machine-checked.**  For every shape that occurs with two
robots (at most one neighbour holds the other robot, and at most two neighbours are walls), the
world directions a robot can be *forced* to take -- those on which all the frames of the
scheduler agree -- are those of the report's list:

* no wall seen, the other robot not adjacent: only "stay";
* no wall seen, the other robot adjacent in the direction `u`: "stay", `u` and `-u`;
* one wall seen, in the direction `w`, the other robot adjacent along the wall: every
  direction that is not a wall;
* one wall seen, in the direction `w`, otherwise: "stay" and `-w`;
* two walls seen, the other robot adjacent: every direction that is not a wall;
* two walls seen, otherwise: only "stay".

The check is a finite one, over the 39 shapes that occur; it does not depend on the number of
colours (the referee's correction E1: the stabiliser of a view depends only on the pattern of
its neighbours). -/
theorem forcedDirs_check : ∀ sh : Dir → Shape, (nOthers sh ≤ 1 ∧ nWalls sh ≤ 2) →
    forcedDirs sh = expectedForced sh := by
  set_option maxRecDepth 100000 in decide

/-- **Lemma 1, interior case, the other robot not adjacent.**  A robot in the interior of the
grid, whose other robot is not adjacent to it, can only be forced to stay: every move is
decided by the scheduler. -/
theorem lemma1_interior_alone (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (hint : nodeWalls m n p = ∅) (hnone : adjDirs m n p q = ∅) :
    forcedDirs (shapeAt m n p q) = ∅ := by
  have hw : shapeWalls (shapeAt m n p q) = nodeWalls m n p := shapeWalls_shapeAt m n p q
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho, hw, hnone, hint]
    simp
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw, ho, hint, hnone, min'_eq_of_eq_singleton]

/-- **Lemma 1, interior case, the other robot adjacent.**  A robot in the interior of the grid,
whose other robot is adjacent to it in the direction `u`, can be forced to stay, to move to
`u` or to move to `-u`; the two directions perpendicular to `u` are decided by the scheduler. -/
theorem lemma1_interior_adjacent (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (hint : nodeWalls m n p = ∅) (u : Dir) (hu : nbrPos m n p u = some q) :
    forcedDirs (shapeAt m n p q) = {u, opp u} := by
  have hw : shapeWalls (shapeAt m n p q) = nodeWalls m n p := shapeWalls_shapeAt m n p q
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have hsingle : adjDirs m n p q = {u} := by
    ext d
    simp only [adjDirs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      exact nbrPos_inj m n p d u q hp hd hu
    · intro hd
      subst hd
      exact hu
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho, hw, hsingle, hint]
    simp
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw, ho, hsingle, hint, min'_eq_of_eq_singleton]

/-- **Lemma 1, side case, the other robot not adjacent along the wall.**  A robot on a side of
the grid, whose other robot is not adjacent to it along the wall (that is: alone, in a tower,
or with the other robot on the node just inside), can be forced to stay or to step inwards; the
two directions along the wall are decided by the scheduler. -/
theorem lemma1_side_alone (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (w : Dir) (hw : nodeWalls m n p = {w}) (hnone : adjDirs m n p q = ∅) :
    forcedDirs (shapeAt m n p q) = {opp w} := by
  have hw' : shapeWalls (shapeAt m n p q) = {w} := by rw [shapeWalls_shapeAt]; exact hw
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have ho' : shapeOthers (shapeAt m n p q) = ∅ := by rw [ho]; exact hnone
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho', hw']
    simp
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw', ho', min'_eq_of_eq_singleton]

/-- **Lemma 1, side case, the other robot adjacent along the wall.**  A robot on a side of the
grid, whose other robot is adjacent to it along the wall, can be forced to move in any
direction that is not a wall: the view of such a robot is asymmetric, so the scheduler has no
choice, but the rule may choose any direction. -/
theorem lemma1_side_adjacent (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (w : Dir) (hw : nodeWalls m n p = {w}) (u : Dir) (hu : nbrPos m n p u = some q) :
    forcedDirs (shapeAt m n p q) =
      (if u = rot 1 w ∨ u = rot 3 w then (Finset.univ : Finset Dir) \ {w} else {opp w}) := by
  have hw' : shapeWalls (shapeAt m n p q) = {w} := by rw [shapeWalls_shapeAt]; exact hw
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have hsingle : adjDirs m n p q = {u} := by
    ext d
    simp only [adjDirs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      exact nbrPos_inj m n p d u q hp hd hu
    · intro hd
      subst hd
      exact hu
  have ho' : shapeOthers (shapeAt m n p q) = {u} := by rw [ho]; exact hsingle
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho', hw']
    simp
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw', ho', min'_eq_of_eq_singleton]

/-- **Lemma 1, corner case, the other robot not adjacent.**  A robot at a corner of the grid,
whose other robot is not adjacent to it, can only be forced to stay. -/
theorem lemma1_corner_alone (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (w₁ w₂ : Dir) (hwne : w₁ ≠ w₂) (hw : nodeWalls m n p = {w₁, w₂})
    (hnone : adjDirs m n p q = ∅) :
    forcedDirs (shapeAt m n p q) = ∅ := by
  have hw' : shapeWalls (shapeAt m n p q) = {w₁, w₂} := by rw [shapeWalls_shapeAt]; exact hw
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have ho' : shapeOthers (shapeAt m n p q) = ∅ := by rw [ho]; exact hnone
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho', hw']
    simp [hwne]
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw', ho', hwne, min'_eq_of_eq_singleton]

/-- **Lemma 1, corner case, the other robot adjacent.**  A robot at a corner of the grid, whose
other robot is adjacent to it, can be forced to move in either of the two directions that are
not walls. -/
theorem lemma1_corner_adjacent (m n : ℕ) (p q : Nat × Nat) (hp : p.1 < m ∧ p.2 < n)
    (w₁ w₂ : Dir) (hwne : w₁ ≠ w₂) (hw : nodeWalls m n p = {w₁, w₂})
    (u : Dir) (hu : nbrPos m n p u = some q) :
    forcedDirs (shapeAt m n p q) = (Finset.univ : Finset Dir) \ {w₁, w₂} := by
  have hw' : shapeWalls (shapeAt m n p q) = {w₁, w₂} := by rw [shapeWalls_shapeAt]; exact hw
  have ho : shapeOthers (shapeAt m n p q) = adjDirs m n p q := shapeOthers_shapeAt m n p q
  have hsingle : adjDirs m n p q = {u} := by
    ext d
    simp only [adjDirs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      exact nbrPos_inj m n p d u q hp hd hu
    · intro hd
      subst hd
      exact hu
  have ho' : shapeOthers (shapeAt m n p q) = {u} := by rw [ho]; exact hsingle
  have hreal : nOthers (shapeAt m n p q) ≤ 1 ∧ nWalls (shapeAt m n p q) ≤ 2 := by
    simp only [nOthers, nWalls]
    rw [ho', hw']
    simp [hwne]
  rw [forcedDirs_check _ hreal]
  simp [expectedForced, otherDirOf, hw', ho', hwne, min'_eq_of_eq_singleton]

/-! ### Lemma 1': the orbits of the rule's direction -/

/-- **Lemma 1' (the orbits of a lone robot), machine-checked.**  Let `sh` be the shape of a
robot that sees no other robot (the "lone" shapes).  If the rule chooses the canonical
direction `d`, whose canonical neighbour is not a wall, then the world directions the
scheduler can realise are:

* no wall seen: all four directions;
* one wall seen, in the direction `w`: either the inward direction `opp w`, or the two
  directions along the wall;
* two walls seen: the two directions that are not walls.

This is the statement the report uses in its "Consequences" section, and it is what makes a
`2 x 2` block a trap. -/
theorem orbit_check : ∀ sh : Dir → Shape, (nOthers sh = 0 ∧ nWalls sh ≤ 2) → ∀ d : Dir,
    (canonShape sh) d ≠ .wall →
    ((shapeWalls sh).card = 0 ∧ orbitDirs sh d = (Finset.univ : Finset Dir)) ∨
    ((shapeWalls sh).card = 1 ∧ ∃ w : Dir, shapeWalls sh = {w} ∧
      (orbitDirs sh d = {opp w} ∨ orbitDirs sh d = {rot 1 w, rot 3 w})) ∨
    ((shapeWalls sh).card = 2 ∧
      orbitDirs sh d = (Finset.univ : Finset Dir) \ shapeWalls sh) := by
  set_option maxRecDepth 100000 in decide

/-! ### Lemma 3: a `2 x 2` block is a trap -/

/-- The trap directions, as a `Finset`. -/
def trapDirs (T : Dir → Bool) : Finset Dir :=
  (Finset.univ : Finset Dir).filter fun d => T d = true

/-- The trap directions of the indicator of a set. -/
lemma trapDirs_of_decide (T : Finset Dir) : trapDirs (fun d => decide (d ∈ T)) = T := by
  ext d
  simp [trapDirs]

/-- The **trap condition** at a node with the wall set `W` and the trap directions `T`: every
direction the scheduler can realise leads into the trap.  A node that sees no wall may be sent
in any direction, so the trap must contain one; a node that sees one wall, in the direction
`w`, may be sent inwards or along the wall, so the trap must contain the inward direction and
one of the two directions along the wall; a node that sees two walls may be sent in the two
directions that are not walls, so the trap must contain one of them. -/
def trapCond (W T : Finset Dir) : Prop :=
  (W = ∅ ∧ T.Nonempty) ∨
    (W.card = 1 ∧ ∀ w ∈ W, opp w ∈ T ∧ (T ∩ ({rot 1 w, rot 3 w} : Finset Dir)).Nonempty) ∨
    (W.card = 2 ∧ ∃ d ∈ T, d ∉ W)

/-- The trap condition is decidable. -/
instance (W T : Finset Dir) : Decidable (trapCond W T) := by
  unfold trapCond
  infer_instance

/-- The check that the trap `T` works for the lone shape `sh`: every direction the scheduler
can realise leads into the trap. -/
def orbitCheckOne (T : Dir → Bool) (sh : Dir → Shape) : Bool :=
  allFinset (Finset.univ : Finset Dir) fun d =>
    (canonShape sh) d = .wall || decide (∃ w, T w = true ∧ w ∈ orbitDirs sh d)

/-- The check for all the shapes. -/
def trapCheckAll (T : Dir → Bool) : Bool :=
  allFinset (Finset.univ : Finset (Dir → Shape)) fun sh =>
    if decide (nOthers sh = 0) && decide (nWalls sh ≤ 2)
    then if trapCond (shapeWalls sh) (trapDirs T) then orbitCheckOne T sh else true
    else true

/-- **Lemma 3 (the trap), machine-checked.**  For every set of trap directions `T` and every
lone shape `sh` that satisfies the trap condition, every world direction the scheduler can
realise lies in the trap. -/
theorem trap_check : ∀ T : Dir → Bool, trapCheckAll T = true := by
  set_option maxRecDepth 100000 in decide

/-- `all` over a `Finset` is true: every element satisfies the predicate. -/
lemma allFinset_true {α : Type} (s : Finset α) (p : α → Bool) (h : allFinset s p = true)
    (a : α) (ha : a ∈ s) : p a = true := by
  unfold allFinset at h
  have hcard : (s.filter fun x => p x = false).card = 0 := of_decide_eq_true h
  have hempty : s.filter fun x => p x = false = ∅ := Finset.card_eq_zero.mp hcard
  by_cases hpa : p a = true
  · exact hpa
  · exfalso
    have hmem : a ∈ s.filter fun x => p x = false := by
      simp only [Finset.mem_filter]
      exact ⟨ha, by cases hpa2 : p a <;> simp_all⟩
    rw [hempty] at hmem
    simp at hmem

/-- The trap check, for one shape: the trap condition holds and every direction the scheduler
can realise lies in the trap. -/
lemma trap_check_one (T : Dir → Bool) (sh : Dir → Shape) (h : trapCheckAll T = true)
    (hreal : nOthers sh = 0 ∧ nWalls sh ≤ 2)
    (hc : trapCond (shapeWalls sh) (trapDirs T)) :
    orbitCheckOne T sh = true := by
  have h1 : (decide (nOthers sh = 0) && decide (nWalls sh ≤ 2)) = true := by
    simp [hreal.1, hreal.2]
  have hsh := allFinset_true (Finset.univ : Finset (Dir → Shape))
    (fun s => if decide (nOthers s = 0) && decide (nWalls s ≤ 2)
      then if trapCond (shapeWalls s) (trapDirs T) then orbitCheckOne T s else true
      else true) h sh (Finset.mem_univ _)
  rw [if_pos h1] at hsh
  rw [if_pos hc] at hsh
  exact hsh

/-! ### The neighbours of a node -/

/-- The northern neighbour of `p`, when it exists. -/
lemma nbrPos_north (m n : ℕ) (p : Nat × Nat) (h0 : 0 < p.1) (h1 : p.1 - 1 < m) (h2 : p.2 < n) :
    nbrPos m n p 0 = some (p.1 - 1, p.2) := by
  have h0' : p.1 ≠ 0 := by omega
  simp [nbrPos, h0', h1, h2]

/-- The eastern neighbour of `p`, when it exists. -/
lemma nbrPos_east (m n : ℕ) (p : Nat × Nat) (h1 : p.1 < m) (h2 : p.2 + 1 < n) :
    nbrPos m n p 1 = some (p.1, p.2 + 1) := by
  simp [nbrPos, h1, h2]

/-- The southern neighbour of `p`, when it exists. -/
lemma nbrPos_south (m n : ℕ) (p : Nat × Nat) (h1 : p.1 + 1 < m) (h2 : p.2 < n) :
    nbrPos m n p 2 = some (p.1 + 1, p.2) := by
  simp [nbrPos, h1, h2]

/-- The western neighbour of `p`, when it exists. -/
lemma nbrPos_west (m n : ℕ) (p : Nat × Nat) (h1 : p.1 < m) (h2 : 0 < p.2) (h3 : p.2 - 1 < n) :
    nbrPos m n p 3 = some (p.1, p.2 - 1) := by
  have h2' : p.2 ≠ 0 := by omega
  simp [nbrPos, h1, h2', h3]

/-! ### The `2 x 2` block -/

/-- The `2 x 2` block of the grid with top-left corner `(r, c)`. -/
def block (r c : ℕ) : Finset (Nat × Nat) :=
  {(r, c), (r + 1, c), (r, c + 1), (r + 1, c + 1)}

/-- The node `x` is one of the four nodes of the block with top-left corner `(r, c)`. -/
lemma mem_block_iff (r c : ℕ) (x : Nat × Nat) :
    x ∈ block r c ↔ x = (r, c) ∨ x = (r + 1, c) ∨ x = (r, c + 1) ∨ x = (r + 1, c + 1) := by
  rw [block]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_cons, or_false, true_and]

/-- The two directions in which the block `r c` extends at the node `x`: one vertical and one
horizontal.  They are the directions from `x` to the other nodes of the block. -/
def blockDirs (r c : ℕ) (x : Nat × Nat) : Finset Dir :=
  if x = (r, c) then {2, 1}
  else if x = (r + 1, c) then {0, 1}
  else if x = (r, c + 1) then {2, 3}
  else {0, 3}

/-- The two directions in which the block `r c` does **not** extend at the node `x`: the
outward directions, which are the only ones in which the node can see a wall. -/
def blockOut (r c : ℕ) (x : Nat × Nat) : Finset Dir :=
  if x = (r, c) then {0, 3}
  else if x = (r + 1, c) then {2, 3}
  else if x = (r, c + 1) then {0, 1}
  else {2, 1}

/-- The outward directions of the block are the opposites of the directions in which it
extends. -/
lemma blockOut_eq (r c : ℕ) (x : Nat × Nat) :
    blockOut r c x = {opp d | d ∈ blockDirs r c x} := by
  ext d
  by_cases h1 : x = (r, c)
  · subst h1
    fin_cases d <;> simp [blockOut, blockDirs, opp]
  by_cases h2 : x = (r + 1, c)
  · subst h2
    fin_cases d <;> simp [blockOut, blockDirs, opp]
  by_cases h3 : x = (r, c + 1)
  · subst h3
    fin_cases d <;> simp [blockOut, blockDirs, opp]
  fin_cases d <;> simp [blockOut, blockDirs, opp, h1, h2, h3]

/-- The block extends in exactly two directions. -/
lemma blockDirs_card (r c : ℕ) (x : Nat × Nat) : (blockDirs r c x).card = 2 := by
  by_cases h1 : x = (r, c)
  · subst h1
    simp [blockDirs]
  by_cases h2 : x = (r + 1, c)
  · subst h2
    simp [blockDirs]
  by_cases h3 : x = (r, c + 1)
  · subst h3
    simp [blockDirs]
  simp [blockDirs, h1, h2, h3]

/-- A direction is never its own opposite. -/
lemma opp_ne (d : Dir) : opp d ≠ d := by
  fin_cases d <;> decide

/-- The outward directions of a node of the block are the complement of the directions in
which it extends. -/
lemma blockOut_compl (r c : ℕ) (x : Nat × Nat) :
    (Finset.univ : Finset Dir) \ blockDirs r c x = blockOut r c x := by
  by_cases h1 : x = (r, c) <;> by_cases h2 : x = (r + 1, c) <;> by_cases h3 : x = (r, c + 1) <;>
    simp [blockDirs, blockOut, h1, h2, h3] <;> decide

/-- The neighbour of a node of the block in a direction in which the block extends exists, and
is another node of the block. -/
lemma nbr_of_mem_blockDirs (m n : ℕ) (r c : ℕ) (hr : r + 1 < m) (hc : c + 1 < n)
    (x : Nat × Nat) (hx : x ∈ block r c) (d : Dir) (hd : d ∈ blockDirs r c x) :
    ∃ q, nbrPos m n x d = some q ∧ q ∈ block r c := by
  rcases (mem_block_iff r c x).mp hx with hx | hx | hx | hx <;> subst hx
  · -- the node (r, c): the block extends south and east
    rw [blockDirs, if_pos rfl] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · subst hd
      refine ⟨(r + 1, c), nbrPos_south m n (r, c) hr (by omega), ?_⟩
      simp [block, Finset.mem_insert]
    · subst hd
      refine ⟨(r, c + 1), nbrPos_east m n (r, c) (by omega) hc, ?_⟩
      simp [block, Finset.mem_insert]
  · -- the node (r + 1, c): the block extends north and east
    rw [blockDirs, if_neg (by simp), if_pos rfl] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · subst hd
      refine ⟨(r, c), nbrPos_north m n (r + 1, c) (by omega) (by omega) (by omega), ?_⟩
      simp [block, Finset.mem_insert]
    · subst hd
      refine ⟨(r + 1, c + 1), nbrPos_east m n (r + 1, c) hr hc, ?_⟩
      simp [block, Finset.mem_insert]
  · -- the node (r, c + 1): the block extends south and west
    rw [blockDirs, if_neg (by simp), if_neg (by simp), if_pos rfl] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · subst hd
      refine ⟨(r + 1, c + 1), nbrPos_south m n (r, c + 1) hr hc, ?_⟩
      simp [block, Finset.mem_insert]
    · subst hd
      refine ⟨(r, c), nbrPos_west m n (r, c + 1) (by omega) (by omega) (by omega), ?_⟩
      simp [block, Finset.mem_insert]
  · -- the node (r + 1, c + 1): the block extends north and west
    rw [blockDirs, if_neg (by simp), if_neg (by simp), if_neg (by simp)] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · subst hd
      refine ⟨(r, c + 1), nbrPos_north m n (r + 1, c + 1) (by omega) (by omega) hc, ?_⟩
      simp [block, Finset.mem_insert]
    · subst hd
      refine ⟨(r + 1, c), nbrPos_west m n (r + 1, c + 1) hr (by omega) (by omega), ?_⟩
      simp [block, Finset.mem_insert]

/-- The walls of a node of a `2 x 2` block are among the outward directions of the block. -/
lemma nodeWalls_subset_blockOut (m n : ℕ) (r c : ℕ) (hr : r + 1 < m) (hc : c + 1 < n)
    (x : Nat × Nat) (hx : x ∈ block r c) :
    nodeWalls m n x ⊆ blockOut r c x := by
  have hpx : x.1 < m ∧ x.2 < n := by
    rcases (mem_block_iff r c x).mp hx with hx | hx | hx | hx <;> subst hx <;> omega
  intro d hd
  have hne : d ∉ blockDirs r c x := by
    intro hdd
    obtain ⟨q, hq, hqmem⟩ := nbr_of_mem_blockDirs m n r c hr hc x hx d hdd
    rw [nodeWalls_eq m n x hpx d] at hd
    rw [hq] at hd
    simp at hd
  rw [← blockOut_compl r c x]
  simp
  exact hne

/-! ### The trap condition at a node of a block -/

/-- The opposite of the opposite is the direction itself. -/
lemma opp_involutive (d : Dir) : opp (opp d) = d := by
  fin_cases d <;> decide

/-- The shape of a **lone** robot with the wall set `W`: the neighbours that are walls, and
empty nodes elsewhere. -/
def loneShape (W : Finset Dir) : Dir → Shape := fun d => if d ∈ W then .wall else .empty

/-- The trap directions of a node of a block are not outward directions. -/
lemma blockDirs_not_mem_blockOut (r c : ℕ) (x : Nat × Nat) (d : Dir)
    (hd : d ∈ blockDirs r c x) : d ∉ blockOut r c x := by
  by_cases h1 : x = (r, c) <;> by_cases h2 : x = (r + 1, c) <;> by_cases h3 : x = (r, c + 1) <;>
    fin_cases d <;> simp [blockOut, blockDirs, h1, h2, h3, opp] at hd ⊢

/-- Two distinct outward directions of a block are perpendicular. -/
lemma blockOut_perp (r c : ℕ) (x : Nat × Nat) (w c' : Dir)
    (hw : w ∈ blockOut r c x) (hc' : c' ∈ blockOut r c x) (hne : w ≠ c') :
    opp c' ∈ ({rot 1 w, rot 3 w} : Finset Dir) := by
  by_cases h1 : x = (r, c) <;> by_cases h2 : x = (r + 1, c) <;> by_cases h3 : x = (r, c + 1) <;>
    simp [blockOut, h1, h2, h3] at hw hc' <;>
    fin_cases w <;> fin_cases c' <;> simp [opp, rot] at * <;> omega

/-- If `w` is an outward direction of the block at `x`, then `opp w` is one of the directions
in which the block extends. -/
lemma opp_mem_blockDirs_of_mem_blockOut (r c : ℕ) (x : Nat × Nat) (w : Dir)
    (hw : w ∈ blockOut r c x) : opp w ∈ blockDirs r c x := by
  by_cases h1 : x = (r, c) <;> by_cases h2 : x = (r + 1, c) <;> by_cases h3 : x = (r, c + 1) <;>
    fin_cases w <;> simp [blockOut, blockDirs, h1, h2, h3, opp] at hw ⊢

/-- The outward directions of a node of a block: there are exactly two of them. -/
lemma blockOut_card (r c : ℕ) (x : Nat × Nat) : (blockOut r c x).card = 2 := by
  by_cases h1 : x = (r, c) <;> by_cases h2 : x = (r + 1, c) <;> by_cases h3 : x = (r, c + 1) <;>
    simp [blockOut, h1, h2, h3]

/-- **Lemma 3 (the trap), geometric part.**  At every node of a `2 x 2` block, the trap
condition holds: the trap directions of the node catch every direction the scheduler can
realise. -/
lemma block_trap_cond (m n : ℕ) (r c : ℕ) (hr : r + 1 < m) (hc : c + 1 < n)
    (x : Nat × Nat) (hx : x ∈ block r c) :
    trapCond (nodeWalls m n x) (blockDirs r c x) := by
  have hsub : nodeWalls m n x ⊆ blockOut r c x :=
    nodeWalls_subset_blockOut m n r c hr hc x hx
  have hO : (blockOut r c x).card = 2 := blockOut_card r c x
  by_cases h0 : nodeWalls m n x = ∅
  · left
    refine ⟨h0, ?_⟩
    exact Finset.card_pos.mp (by rw [blockDirs_card]; omega)
  by_cases h1 : (nodeWalls m n x).card = 1
  · right; left
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hwO : w ∈ blockOut r c x := hsub (by rw [hw]; simp)
    have hoppw : opp w ∈ blockDirs r c x := opp_mem_blockDirs_of_mem_blockOut r c x w hwO
    have hex : ∃ c' ∈ blockOut r c x, c' ≠ w := by
      by_contra hcon
      push_neg at hcon
      have heq : blockOut r c x = {w} := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
        constructor
        · intro hd
          exact hcon d hd
        · intro hd
          rw [hd]
          exact hwO
      rw [heq] at hO
      simp at hO
    obtain ⟨c', hc', hne⟩ := hex
    have hoppc' : opp c' ∈ blockDirs r c x := opp_mem_blockDirs_of_mem_blockOut r c x c' hc'
    have hperp : opp c' ∈ ({rot 1 w, rot 3 w} : Finset Dir) :=
      blockOut_perp r c x w c' hwO hc' hne.symm
    refine ⟨h1, ?_⟩
    intro v hv
    rw [hw] at hv
    simp only [Finset.mem_singleton, Finset.mem_insert] at hv
    subst hv
    exact ⟨hoppw, ⟨opp c', by rw [Finset.mem_inter]; exact ⟨hoppc', hperp⟩⟩⟩
  · right; right
    have hle : (nodeWalls m n x).card ≤ 2 := by
      have hle' := Finset.card_le_card hsub
      rw [hO] at hle'
      exact hle'
    have hcard0 : (nodeWalls m n x).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact h0
    have hcard2 : (nodeWalls m n x).card = 2 := by omega
    have hWO : nodeWalls m n x = blockOut r c x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hO]; exact hcard2.ge)
    have hne : (blockDirs r c x).Nonempty := Finset.card_pos.mp (by rw [blockDirs_card]; omega)
    obtain ⟨d, hd⟩ := hne
    have hnd : d ∉ nodeWalls m n x := by
      rw [hWO]
      exact blockDirs_not_mem_blockOut r c x d hd
    exact ⟨hcard2, ⟨d, hd, hnd⟩⟩

/-- **Lemma 3 (the trap).**  At every node of a `2 x 2` block, and for the lone robot that
stands there, the trap condition holds and every direction the scheduler can realise leads
back into the block. -/
lemma block_trap_check (m n : ℕ) (r c : ℕ) (hr : r + 1 < m) (hc : c + 1 < n)
    (x : Nat × Nat) (hx : x ∈ block r c) :
    trapCond (shapeWalls (loneShape (nodeWalls m n x))) (blockDirs r c x) ∧
      orbitCheckOne (fun d => decide (d ∈ blockDirs r c x))
        (loneShape (nodeWalls m n x)) = true := by
  have hwalls : shapeWalls (loneShape (nodeWalls m n x)) = nodeWalls m n x := by
    ext d
    simp [loneShape, shapeWalls, nodeWalls_eq m n x (by
      rcases (mem_block_iff r c x).mp hx with hx' | hx' | hx' | hx' <;> subst hx' <;> omega) d]
  have hcond : trapCond (nodeWalls m n x) (blockDirs r c x) :=
    block_trap_cond m n r c hr hc x hx
  have hshape : nOthers (loneShape (nodeWalls m n x)) = 0 ∧
      nWalls (loneShape (nodeWalls m n x)) ≤ 2 := by
    have hno : shapeOthers (loneShape (nodeWalls m n x)) = ∅ := by
      ext d
      simp only [shapeOthers, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd : d ∈ nodeWalls m n x
      · simp [loneShape, hd]
      · simp [loneShape, hd]
    refine ⟨by simp [nOthers, hno], ?_⟩
    simp only [nWalls, loneShape]
    rw [hwalls]
    have hle' := Finset.card_le_card (nodeWalls_subset_blockOut m n r c hr hc x hx)
    rw [blockOut_card r c x] at hle'
    exact hle'
  refine ⟨by rw [hwalls]; exact hcond, ?_⟩
  have hcond' : trapCond (shapeWalls (loneShape (nodeWalls m n x)))
      (trapDirs (fun d => decide (d ∈ blockDirs r c x))) := by
    rw [hwalls, trapDirs_of_decide]
    exact hcond
  exact trap_check_one (fun d => decide (d ∈ blockDirs r c x))
    (loneShape (nodeWalls m n x)) (trap_check _) hshape hcond'

/-! ## The algorithm -/

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The content of a node, as a robot of the two-robot model sees it: a wall, an empty node, or
a node holding the other robot, of some colour. -/
inductive Cont (K : Type) where
  /-- A wall: the node does not exist. -/
  | wall
  /-- An empty node. -/
  | empty
  /-- A node holding the other robot, of colour `c`. -/
  | bot (c : K)
  deriving DecidableEq, Repr

/-- The shape of a content. -/
def Cont.toShape {K : Type} : Cont K → Shape
  | .wall => .wall
  | .empty => .empty
  | .bot _ => .other

/-- The contents of the four neighbours of a robot, in the canonical frame: the shape of the
neighbourhood, with the colour of the other robot. -/
def canonNb (sh : Dir → Shape) (c : K) : Dir → Cont K := fun d => match sh d with
  | .wall => .wall
  | .empty => .empty
  | .other => .bot c

/-- The **view** of a robot: its own colour, the content of its own node, and the contents of
its four neighbours, in the canonical frame. -/
structure View (K : Type) where
  /-- The colour of the robot. -/
  own : K
  /-- The content of the node of the robot. -/
  self : Cont K
  /-- The contents of the four neighbours, in the canonical frame. -/
  nb : Dir → Cont K
  deriving DecidableEq

/-- A robot: a node and the colour of its light. -/
structure Bot (K : Type) where
  /-- The node of the robot. -/
  pos : Nat × Nat
  /-- The colour of the light of the robot. -/
  col : K
  deriving DecidableEq

/-- A configuration of the two robots on the `m x n` grid.  Several robots may share a node
(a tower). -/
abbrev Config (m n : ℕ) (K : Type) : Type := Fin 2 → Bot K

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := 1 - i

/-- The view of robot `i` in the configuration `c`: its own colour, the content of its node,
and the contents of its four neighbours, in the canonical frame. -/
def viewOf (m n : ℕ) (c : Config m n K) (i : Fin 2) : View K :=
  let p := (c i).pos
  let q := (c (other i)).pos
  { own := (c i).col
    self := if q = p then .bot (c (other i)).col else .empty
    nb := canonNb (shapeAt m n p q) (c (other i)).col }

/-- An **algorithm** for two robots: the rule table, indexed by the canonical view.  It returns
the new colour of the robot and the direction it moves, in the canonical frame; a view with no
rule means that the robot keeps its colour and stays. -/
abbrev Algo (K : Type) := View K → Option (K × Dir)

/-- The new robot: it takes the colour `col` and moves in the world direction `d`, if the
neighbour exists. -/
def moveBot (m n : ℕ) (b : Bot K) (col : K) (d : Option Dir) : Bot K :=
  match d with
  | none => { pos := b.pos, col := col }
  | some w => match nbrPos m n b.pos w with
    | some q => { pos := q, col := col }
    | none => { pos := b.pos, col := col }

/-- The new robot `i` after one round, the scheduler having given it the frame `σ`. -/
def stepBot (m n : ℕ) (A : Algo K) (σ : Dir → Dir) (c : Config m n K) (i : Fin 2) : Bot K :=
  match A (viewOf m n c i) with
  | none => { pos := (c i).pos, col := (c i).col }
  | some (col, d) => moveBot m n (c i) col (some (σ d))

/-- One FSYNC round: every robot looks, computes and moves.  The scheduler chooses, for every
robot, the frame that realises the canonical view of that robot. -/
def step (m n : ℕ) (A : Algo K) (σ : Fin 2 → (Dir → Dir)) (c : Config m n K) : Config m n K :=
  fun i => stepBot m n A (σ i) c i

/-- An **execution**: in every round and for every robot, the scheduler picks a frame that
realises the canonical view of that robot.  This is the only power the scheduler has, in the
model of Nagahama, Ooshita and Inoue. -/
structure Execution (m n : ℕ) (A : Algo K) (c₀ : Config m n K) where
  /-- The configuration after `t` rounds. -/
  conf : ℕ → Config m n K
  /-- The initial configuration. -/
  start : conf 0 = c₀
  /-- In every round, every robot gets an admissible frame. -/
  step : ∀ t i, ∃ σ : Dir → Dir,
    σ ∈ framesShape (shapeAt m n (conf t i).pos (conf t (other i)).pos) ∧
      conf (t + 1) i = stepBot m n A σ (conf t) i

/-! ## The adversary's step -/


/-! ## The adversary's step -/

/-- The content of the orbit check: for every canonical direction whose canonical neighbour is
not a wall, the scheduler can realise a direction of the trap. -/
lemma orbitCheckOne_spec (T : Dir → Bool) (sh : Dir → Shape) (h : orbitCheckOne T sh = true)
    (d : Dir) (hd : (canonShape sh) d ≠ .wall) :
    ∃ w, T w = true ∧ w ∈ orbitDirs sh d := by
  unfold orbitCheckOne at h
  have hall := allFinset_true (Finset.univ : Finset Dir)
    (fun e => (canonShape sh) e = .wall || decide (∃ w, T w = true ∧ w ∈ orbitDirs sh e))
    h d (Finset.mem_univ _)
  simp only [Bool.or_eq_true] at hall
  rcases hall with hall | hall
  · exact absurd (of_decide_eq_true hall) hd
  · obtain ⟨w, hw1, hw2⟩ := of_decide_eq_true hall
    exact ⟨w, of_decide_eq_true hw1, hw2⟩

/-- **The adversary's step (the trap).**  Let `sh` be the shape of a **lone** robot standing
at the node `x` of a `2 x 2` block, and let the rule choose the canonical direction `d`, whose
canonical neighbour is not a wall.  Then the scheduler can choose a frame that realises the
canonical view of the robot and sends it to another node of the block.

This is the step of the adversary of the report's Section 4.1 that the trap of Lemma 3 buys:
a lone robot that stands in a `2 x 2` block can be kept in that block for ever.  (When the
rule points at a wall, the robot cannot move at all, and the conclusion is trivial.) -/
theorem adversary_frame_keeps_in_block (m n : ℕ) (r c : ℕ) (hr : r + 1 < m) (hc : c + 1 < n)
    (x : Nat × Nat) (hx : x ∈ block r c) (sh : Dir → Shape)
    (hsh : sh = loneShape (nodeWalls m n x)) (d : Dir) (hd : (canonShape sh) d ≠ .wall) :
    ∃ σ : Dir → Dir, σ ∈ framesShape sh ∧
      ∀ q, nbrPos m n x (σ d) = some q → q ∈ block r c := by
  have hcheck : orbitCheckOne (fun e => decide (e ∈ blockDirs r c x))
      (loneShape (nodeWalls m n x)) = true := (block_trap_check m n r c hr hc x hx).2
  obtain ⟨w, hwT, hwO⟩ := orbitCheckOne_spec (fun e => decide (e ∈ blockDirs r c x))
    (loneShape (nodeWalls m n x)) hcheck d (by rw [← hsh]; exact hd)
  have hwT' : w ∈ blockDirs r c x := by
    have := of_decide_eq_true hwT
    simpa using this
  have hwO' : w ∈ orbitDirs sh d := by
    rw [hsh]
    exact hwO
  obtain ⟨hO', hσany⟩ := Finset.mem_filter.mp hwO'
  have hex : ∃ σ ∈ framesShape sh, σ d = w := by
    simp only [List.any_eq_true] at hσany
    obtain ⟨σ, hσ, hσd⟩ := hσany
    exact ⟨σ, hσ, of_decide_eq_true hσd⟩
  obtain ⟨σ, hσ, hσd⟩ := hex
  refine ⟨σ, hσ, ?_⟩
  intro q hq
  obtain ⟨q', hq', hqmem⟩ := nbr_of_mem_blockDirs m n r c hr hc x hx w hwT'
  have hqw : nbrPos m n x w = some q := by
    rw [← hσd]
    exact hq
  have : q' = q := Option.some.inj (hq'.symm.trans hqw)
  rw [← this]
  exact hqmem

end MobilityMatters.Theorems.GridTwoRobots
