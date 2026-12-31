module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option linter.unusedVariables false

/-!
# Three robots with two colours explore a grid terminally (FSYNC, `φ = 1`, no chirality)

Linkage (audit task 328): class (b), the base model and algorithm of the three-robot grid
files, in its own model (`Cell`, `step`, `stepAdv`; not the generated `model_grid_fsync_stop`).
Users: `GridThreeRobotsTwoColoursAll.lean` (the phase argument), `GridThreeRobotsStrips.lean`
(→ `GridThreeRobotsThreeColours.lean`, `GridThreeRobotsTwoColoursEvery.lean`, whose bridges to the
generated model are `Assemble/LuminousGrid.lean` and `Assemble/LuminousGridVariants.lean`; rows `obligation_Nagahama2022Grid_grid_fsync_stop_0` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#5c0ffddcf6147ffcc32501d250b67a986a8ee772903ce1df3c82e6dca6c5982f`), `_stop_1` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`), `_stop_chirality_1` (record `exploration-luminous/grid-fsync-stop-chirality/result/Nagahama2022Grid#93131907bb943607691e2982d70b212eba44153a008c5407e30fe100c55ff560`) and `_stop_phi2_0` (record `exploration-luminous/grid-fsync-stop-phi2/result/Nagahama2022Grid#b13ceb98e34b0971eba4005db70a7fbcf5da0c02c97835092e0d3c159b088ac8`)),
`GridThreeRobotsTwoColoursRange.lean`, `GridTwoRobots.lean`, and the library-model discharge
`Survey/ExplorationLuminous/Proofs/GridLibrary.lean` (`gridLibraryModel`; superseded by
`Survey/ExplorationLuminous/GeneratedGrid.lean` over the generated model).  The general claim
`ThreeRobotsTwoColoursExplore`, stated here, is proved for all `m ≥ 4`, `n ≥ 3` by
`GridThreeRobotsTwoColoursAll.explores_and_terminates_all`.  Reachable (root import).

This file formalises **result (B)** of the report `proof/grid-two-robots.md`
(*Terminating grid exploration, FSYNC, phi = 1, no chirality: two robots are impossible;
three robots with two colours suffice*), Section 4.2.

The report's result:

> **(B) Three robots with two colours suffice.** The algorithm has 2 colours and 23 enabled
> views (Section 4.2, where they are listed; code `search/grid2/alg32.py`).  It uses towers and
> starts from a fixed configuration at a corner.  It is deterministic: no move is ever decided
> by the scheduler.  Every `m x n` grid with `4 <= m <= 30` and `3 <= n <= 30` is explored and
> the robots terminate (756 grids, machine check).  [...]  A phase-by-phase argument extends
> this to all such grids.

## The model

The model of Nagahama, Ooshita and Inoue (IJNC 12(1), 2022, Sections 2.1-2.3), as in Section 1
of the report.

* The grid has `m` rows and `n` columns; a node is a pair `(row, column)` with `row < m` and
  `column < n`.  Rows are numbered from north and columns from west, for exposition only.
* Three robots (`Fin 3`) carry a light with **two colours**, `W` (white) and `K` (black), and
  no other memory.  Several robots may share a node (a **tower**), and the model allows
  swaps along an edge.
* Rounds are **FSYNC**: in every round every robot looks, computes and moves.
* The **view** (`φ = 1`) of a robot is its own colour, the multiset of colours on its own node,
  and the multisets of colours on its four neighbours.  A neighbour that does not exist is
  shown as a **wall**.  A node holds at most three robots, so a node has one of the eleven
  contents `Cell`.
* **No chirality.**  The robot cannot tell which of the eight symmetries of the square is the
  true one.  A **frame** is such a symmetry; the scheduler picks, for every robot and every
  round, the frame that realises the robot's view.  The rule table is written on the
  **canonical** view, the least of the eight permuted copies of the neighbourhood (as in
  `search/grid2/model.py`), and the direction the rule chooses is a direction of the canonical
  frame.  The world direction of that move is the one the scheduler's frame assigns to it.
* **Terminating exploration.**  Every node is visited, and eventually no robot moves nor
  changes colour.

## The algorithm

The rule table is transcribed from `search/grid2/alg32.py` (lines 13-21 hold the seven extra
views of the column-0 hand-over, lines 22-26 the dispatch) and from `search/grid2/main2.py`
(lines 16-62 hold the rules of the main phase).  `viewTable` lists, for the 37 canonical views
that occur in the executions (23 of them *enabled*, the other 14 no-ops), the action the
algorithm takes; `viewTable_correct` checks the transcription against it.  The machine check
also verifies that the execution uses no other view than these 37, so the execution of this
file is an execution of the code `search/grid2/alg32.py`.

Every rule of the main phase comes with the reason why it is **determined by the view** (a
`DirChoice`): the direction is always either the unique neighbour of some content, the
opposite of such a neighbour, or the opposite of the unique wall whose opposite neighbour is
an empty node.  This is what makes the move of the robot independent of the frame.

## What is proved here

* `choice_valid`: every choice of the rule table is determined by the view.
* `frames_agree`: **no move is ever decided by the scheduler**.  Every frame that realises
  the canonical view gives the same world direction.
* `stepAdv_eq_step`, `runAdv_eq_run`: the round of the game, and hence the whole execution,
  does not depend on the scheduler's frames.
* `grid_ok`, `explores_and_terminates`, `explores_and_terminates_for_every_scheduler`: from
  the fixed start, on every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`, the algorithm explores
  every node and the robots stop forever, *for every choice of the scheduler*.  The kernel
  checks this.
* `explores_terminates_and_ends_at_corner`: on those grids the robots also end in the final
  tower at the north-east corner, the end of the last phase of the report.
* `checkGrid_two_columns_false`: the machine check is not vacuous — it fails on the
  two-column grids, where the algorithm does not explore the grid.
* `canonicalScheduler_admissible`, `explores_and_terminates_canonical_scheduler`: the
  "every scheduler" statement is not vacuous either — the canonical scheduler of the
  simulation is one admissible choice of frames.
* `ThreeRobotsTwoColoursExplore`: the general claim (all `m ≥ 4`, `n ≥ 3`), stated but not
  proved here; the report's phase argument (Section 4.2) is the proof, formalised in
  `GridThreeRobotsTwoColoursAll.lean` (`explores_and_terminates_all`).

## Correspondence

| the report `proof/grid-two-robots.md` | Lean | status |
|---|---|---|
| §1, the model of Nagahama, Ooshita and Inoue (IJNC 2022, §2.1-2.3) | `Colour`, `Cell`, `View`, `Config`, `step` | proved |
| §1, the view at `φ = 1`, walls shown as "bottom" | `viewOf`, `neighbourhood`, `Cell.wall` | proved |
| §1, no chirality: the scheduler picks the frame among the eight symmetries | `syms`, `canon`, `canonFrame`, `stepAdv` | proved |
| §1, towers allowed | `contentAt`, `Cell.wk`, `Cell.w2k` | proved |
| §1, terminating exploration: every node visited, all robots stop for ever | `ThreeRobotsTwoColoursExplore` | proved here for `4 ≤ m ≤ 7`, `3 ≤ n ≤ 7`; for all grids in `GridThreeRobotsTwoColoursAll.lean` |
| §4.2, the rule table (code `search/grid2/alg32.py`) | `mainChoice`, `extraTable`, `choice`, `action` | proved |
| §4.2, the 23 enabled views of the 37 views that occur | `viewTable`, `viewTable_correct`, `viewTable_enabled` | proved |
| §4.2, "no move is ever decided by the scheduler" | `choice_valid`, `frames_agree`, `stepAdv_eq_step`, `runAdv_eq_run` | proved |
| §4.2, the start: `K` at `(0,0)`, `W` at `(2,0)`, `K` at `(3,0)` | `start` | proved |
| §4.2, the machine check of the grids | `checkAll_eq`, `grid_ok` | proved for `4 ≤ m ≤ 7`, `3 ≤ n ≤ 7` (the report checks up to `30 × 30`) |
| §4.2, the last phase leaves the three robots in the final tower at the north-east corner | `finalConfig`, `explores_terminates_and_ends_at_corner` | proved for `4 ≤ m ≤ 7`, `3 ≤ n ≤ 7` |
| §4.2, the **phase argument**: the marker on the north wall, the pair shuttling down and up the column, the tower shifting east, the column-0 hand-over | `ThreeRobotsTwoColoursExplore` (stated) | not here: proved in `GridThreeRobotsTwoColoursAll.lean` |
-/

namespace MobilityMatters.Theorems.GridThreeRobotsTwoColours

/-! ## The model -/

/-- The two colours of the algorithm: white (`W`) and black (`K`). -/
inductive Colour where
  | W
  | K
  deriving DecidableEq, Repr

instance : Fintype Colour where
  elems := {Colour.W, Colour.K}
  complete := by intro c; cases c <;> simp

/-- The content of a node, as a robot sees it: a **wall** (a node that does not exist), an
empty node, or a node holding white and black robots.  There are only three robots, so the
eleven constructors below are all the possibilities. -/
inductive Cell where
  /-- A wall: the neighbour does not exist. -/
  | wall
  /-- An empty node. -/
  | empty
  /-- One white robot. -/
  | w1
  /-- One black robot. -/
  | k1
  /-- Two white robots. -/
  | w2
  /-- Two black robots. -/
  | k2
  /-- One white and one black robot: a tower `{W, K}`. -/
  | wk
  /-- Three white robots. -/
  | w3
  /-- Three black robots. -/
  | k3
  /-- Two white and one black robot. -/
  | w2k
  /-- One white and two black robots. -/
  | wk2
  deriving DecidableEq, Repr

instance : Fintype Cell where
  elems := {Cell.wall, Cell.empty, Cell.w1, Cell.k1, Cell.w2, Cell.k2, Cell.wk,
    Cell.w3, Cell.k3, Cell.w2k, Cell.wk2}
  complete := by intro c; cases c <;> simp

/-- The number of robots on a node with this content. -/
def Cell.count : Cell → Nat
  | .wall => 0
  | .empty => 0
  | .w1 => 1
  | .k1 => 1
  | .w2 => 2
  | .k2 => 2
  | .wk => 2
  | .w3 => 3
  | .k3 => 3
  | .w2k => 3
  | .wk2 => 3

/-- The content of a node holding `w` white and `k` black robots, where `w + k ≤ 3`. -/
def Cell.ofCounts : (w k : Nat) → w + k ≤ 3 → Cell := fun w k _ =>
  if w = 0 then
    if k = 0 then .empty else if k = 1 then .k1 else if k = 2 then .k2 else .k3
  else if w = 1 then
    if k = 0 then .w1 else if k = 1 then .wk else .wk2
  else if w = 2 then
    if k = 0 then .w2 else .w2k
  else .w3

/-- The four directions of the square: north, east, south and west. -/
abbrev Dir := Fin 4

/-- The direction opposite to `d`. -/
def opp (d : Dir) : Dir := ⟨(d.val + 2) % 4, by omega⟩

/-- The rotation of the square by `k` steps. -/
def rot (k d : Dir) : Dir := ⟨(d.val + k.val) % 4, by omega⟩

/-- The reflection of the square that maps north to `k`. -/
def refl (k d : Dir) : Dir := ⟨(k.val + 4 - d.val) % 4, by omega⟩

/-- The eight symmetries of the square, as permutations of the four directions: the four
rotations and the four reflections.  This is the list `SYMS` of `search/grid2/model.py`. -/
def syms : List (Dir → Dir) :=
  [rot 0, rot 1, rot 2, rot 3, refl 0, refl 1, refl 2, refl 3]

/-- A **view**: what a robot sees in a round.  Its own colour, the content of its own node,
and the contents of its four neighbours, listed in the **canonical** frame: north, east,
south, west. -/
structure View where
  /-- The colour of the robot. -/
  own : Colour
  /-- The content of the node the robot is on. -/
  self : Cell
  /-- The contents of the four neighbours, in the canonical frame. -/
  nb : Dir → Cell

/-- The neighbourhood with north, east, south and west as given. -/
def nb4 (a b c d : Cell) : Dir → Cell :=
  Fin.cases a (fun i => Fin.cases b (fun j => Fin.cases c (fun _ => d) j) i)

/-- The equivalence between a view and the triple of its fields, for the `Fintype` instance. -/
def View.equiv : View ≃ (Colour × (Cell × (Dir → Cell))) where
  toFun v := (v.own, v.self, v.nb)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := by intro v; rfl
  right_inv := by intro p; rfl

instance : Fintype View :=
  Fintype.ofEquiv (Colour × (Cell × (Dir → Cell))) View.equiv.symm

instance : DecidableEq View := fun a b =>
  decidable_of_iff (View.equiv a = View.equiv b)
    (⟨fun h => View.equiv.injective h, fun h => congrArg View.equiv h⟩)

/-! ### The eight symmetries -/

/-- Every symmetry of the square is a bijection of the four directions. -/
theorem syms_bijective : ∀ σ ∈ syms, Function.Injective σ ∧ Function.Surjective σ := by
  have h : (syms.all fun σ => Function.Injective σ) = true := by decide
  have h2 : (syms.all fun σ => Function.Surjective σ) = true := by decide
  intro σ hσ
  have hall := List.all_eq_true.mp h
  have hall2 := List.all_eq_true.mp h2
  exact ⟨of_decide_eq_true (hall σ hσ), of_decide_eq_true (hall2 σ hσ)⟩

/-- Every symmetry of the square sends the opposite direction to the opposite direction. -/
theorem syms_opp : ∀ σ ∈ syms, ∀ i, σ (opp i) = opp (σ i) := by
  have h : (syms.all fun σ => (List.finRange 4).all fun i => σ (opp i) == opp (σ i)) = true := by
    decide
  intro σ hσ i
  have hall := List.all_eq_true.mp h
  have hall2 := List.all_eq_true.mp (hall σ hσ)
  exact of_decide_eq_true (hall2 i (by simp))

/-! ### The canonical view -/

/-- The key of a content of a node, used to order the contents as `search/grid2/model.py`
does: a wall is larger than any node (`NONE_KEY = (99,)`), and two nodes are compared by the
number of white robots and then of black ones. -/
def Cell.key : Cell → Nat × Nat
  | .wall => (99, 0)
  | .empty => (0, 0)
  | .w1 => (1, 0)
  | .k1 => (0, 1)
  | .w2 => (2, 0)
  | .k2 => (0, 2)
  | .wk => (1, 1)
  | .w3 => (3, 0)
  | .k3 => (0, 3)
  | .w2k => (2, 1)
  | .wk2 => (1, 2)

/-- The order on the contents of a node. -/
def cellLt (a b : Cell) : Bool :=
  decide (a.key.1 < b.key.1) || (decide (a.key.1 == b.key.1) && decide (a.key.2 < b.key.2))

/-- The lexicographic order on the contents of the four neighbours. -/
def nbLt (a b : Dir → Cell) : Bool :=
  if a 0 != b 0 then cellLt (a 0) (b 0)
  else if a 1 != b 1 then cellLt (a 1) (b 1)
  else if a 2 != b 2 then cellLt (a 2) (b 2)
  else cellLt (a 3) (b 3)

/-- Pointwise equality of two neighbourhoods. -/
def nbEq (a b : Dir → Cell) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3

/-- The permuted neighbourhood: `perm σ nb` puts the content of the world direction `σ i` at
the canonical place `i`. -/
def perm (σ : Dir → Dir) (nb : Dir → Cell) : Dir → Cell := fun i => nb (σ i)

/-- One step of the fold that computes the least permuted copy: the copy and the symmetry
that gives it. -/
def better (nb : Dir → Cell) (best : Dir → Cell) (sb : Dir → Dir) (σ : Dir → Dir) :
    (Dir → Cell) × (Dir → Dir) :=
  if nbLt (perm σ nb) best then (perm σ nb, σ) else (best, sb)

/-- The same, as a function of the accumulator of the fold. -/
def better' (nb : Dir → Cell) (p : (Dir → Cell) × (Dir → Dir)) (σ : Dir → Dir) :
    (Dir → Cell) × (Dir → Dir) := better nb p.1 p.2 σ

/-- The least of the permuted copies of the neighbourhood, together with the symmetry that
gives it. -/
def leastOf (nb : Dir → Cell) : List (Dir → Dir) → (Dir → Cell) × (Dir → Dir)
  | [] => (nb, fun i => i)
  | s :: rest => rest.foldl (better' nb) (perm s nb, s)

/-- The **canonical view** of a neighbourhood: the least of its eight permuted copies.  The
robot cannot tell which of the eight symmetries of the square is the true one, so the rule
table is written on canonical views; this is the `best` of `search/grid2/model.py`. -/
def canon (nb : Dir → Cell) : Dir → Cell := (leastOf nb syms).1

/-- The frame that realises the canonical view: the symmetry that gives the least copy. -/
def canonFrame (nb : Dir → Cell) : Dir → Dir := (leastOf nb syms).2

/-- The fold keeps the symmetry that gives the copy it keeps. -/
lemma better_frame (nb : Dir → Cell) (best : Dir → Cell) (sb : Dir → Dir) (σ : Dir → Dir)
    (h2 : nbEq (perm sb nb) best) :
    nbEq (perm (better nb best sb σ).2 nb) (better nb best sb σ).1 := by
  unfold better
  split
  · simp [nbEq]
  · exact h2

/-- The fold keeps the frame of the least copy. -/
lemma foldl_frame (nb : Dir → Cell) :
    ∀ (l : List (Dir → Dir)) (best : Dir → Cell) (sb : Dir → Dir),
      nbEq (perm sb nb) best →
      nbEq (perm (l.foldl (better' nb) (best, sb)).2 nb) (l.foldl (better' nb) (best, sb)).1 := by
  intro l
  induction l with
  | nil => intro best sb h; exact h
  | cons σ rest ih =>
    intro best sb h
    exact ih _ _ (better_frame nb best sb σ h)

/-- The fold keeps, among the symmetries, one that gives the copy it keeps. -/
lemma foldl_frame_mem (nb : Dir → Cell) :
    ∀ (l : List (Dir → Dir)), (∀ σ ∈ l, σ ∈ syms) →
      ∀ (p : (Dir → Cell) × (Dir → Dir)), p.2 ∈ syms →
      ((l.foldl (better' nb) p).2 ∈ syms) := by
  intro l
  induction l with
  | nil => intro _ p hp; exact hp
  | cons σ rest ih =>
    intro hs p hp
    have hp' : (better' nb p σ).2 ∈ syms := by
      unfold better' better
      split
      · exact hs σ (by simp)
      · exact hp
    exact ih (fun τ hτ => hs τ (by simp [hτ])) (better' nb p σ) hp'

/-- The least copy comes with a symmetry of the list that gives it. -/
lemma leastOf_spec (nb : Dir → Cell) (s : Dir → Dir) (rest : List (Dir → Dir))
    (hs : s ∈ syms) (hrest : ∀ σ ∈ rest, σ ∈ syms) :
    (leastOf nb (s :: rest)).2 ∈ syms ∧
      nbEq (perm (leastOf nb (s :: rest)).2 nb) (leastOf nb (s :: rest)).1 := by
  have hmem : (rest.foldl (better' nb) (perm s nb, s)).2 ∈ syms :=
    foldl_frame_mem nb rest hrest (perm s nb, s) (by exact hs)
  have hframe : nbEq (perm (rest.foldl (better' nb) (perm s nb, s)).2 nb)
      (rest.foldl (better' nb) (perm s nb, s)).1 :=
    foldl_frame nb rest (perm s nb) s (by simp [nbEq])
  simpa [leastOf] using And.intro hmem hframe

/-- The frame that realises the canonical view is one of the eight symmetries, and it gives
the canonical view. -/
lemma canonFrame_spec (nb : Dir → Cell) :
    canonFrame nb ∈ syms ∧ nbEq (perm (canonFrame nb) nb) (canon nb) := by
  have h := leastOf_spec nb (syms.headD (fun i => i)) syms.tail (by simp [syms]) (by simp [syms])
  simpa [canon, canonFrame, leastOf, syms] using h

/-! ### The rule table -/

/-- A move: stay put, or step in one of the four directions. -/
inductive Move where
  | stay
  | step (d : Dir)
  deriving DecidableEq, Repr

/-- The directions whose neighbour holds the content `c`. -/
def View.withContent (v : View) (c : Cell) : Finset Dir :=
  (Finset.univ : Finset (Fin 4)).filter fun i => v.nb i = c

/-- The number of neighbours holding exactly the content `c`. -/
def View.cnt (v : View) (c : Cell) : Nat := (v.withContent c).card

/-- Is the neighbour in the direction `i` occupied, that is, does it hold a robot? -/
def View.occ (v : View) (i : Dir) : Prop := 0 < (v.nb i).count

/-- The occupancy of a neighbour is decidable. -/
instance View.decidableOcc (v : View) (i : Dir) : Decidable (v.occ i) := by
  unfold View.occ
  cases h : v.nb i <;> simp only [Cell.count] <;> exact inferInstance

/-- The number of occupied neighbours. -/
def View.occCount (v : View) : Nat :=
  (if v.occ 0 then 1 else 0) + (if v.occ 1 then 1 else 0) +
    (if v.occ 2 then 1 else 0) + (if v.occ 3 then 1 else 0)

/-- The directions whose neighbour is a wall whose opposite neighbour is an empty node. -/
def View.splitDirs (v : View) : Finset Dir :=
  (Finset.univ : Finset (Fin 4)).filter fun i => v.nb i = .wall ∧ v.nb (opp i) = .empty

/-- The number of walls whose opposite neighbour is an empty node. -/
def View.splitCount (v : View) : Nat := (v.splitDirs).card

/-- Is the neighbour in the direction `i` a wall? -/
def View.isWall (v : View) (i : Dir) : Prop := v.nb i = .wall

/-- Does the robot see a wall? -/
def View.hasWall (v : View) : Prop :=
  v.nb 0 = .wall ∨ v.nb 1 = .wall ∨ v.nb 2 = .wall ∨ v.nb 3 = .wall

/-- The presence of a wall is decidable. -/
instance View.decidableHasWall (v : View) : Decidable (v.hasWall) := by
  unfold View.hasWall; infer_instance

/-- If the content `c` occurs once in the view, it occurs at the index `j` only. -/
lemma cnt_eq_one_iff (v : View) (c : Cell) (h : v.cnt c = 1) :
    ∀ i j, v.nb i = c → v.nb j = c → i = j := by
  intro i j hi hj
  have hi' : i ∈ v.withContent c := by simp [View.withContent, hi]
  have hj' : j ∈ v.withContent c := by simp [View.withContent, hj]
  by_contra hne
  have hsub : ({i, j} : Finset Dir) ⊆ v.withContent c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · exact hj'
  have hh : (v.withContent c).card = 1 := by rw [View.cnt] at h; exact h
  have hle : ({i, j} : Finset Dir).card ≤ (v.withContent c).card := Finset.card_le_card hsub
  have h2 : (2 : ℕ) ≤ ({i, j} : Finset Dir).card := by
    have := Finset.card_pair_eq_two_iff.mpr hne
    omega
  omega

/-- The unique neighbour holding the content `c`, if there is exactly one. -/
def View.uniq (v : View) (c : Cell) : Option Dir := by
  by_cases h : v.cnt c = 1
  · have hne : (v.withContent c).Nonempty := by
      obtain ⟨a, ha⟩ := (Finset.card_eq_one (s := v.withContent c)).mp (by rw [View.cnt] at h; exact h)
      exact ⟨a, by rw [ha]; simp⟩
    exact some ((v.withContent c).min' hne)
  · exact none

/-- The neighbour holding the content `c` when there is exactly one. -/
lemma uniq_spec (v : View) (c : Cell) (h : v.cnt c = 1) : v.nb ((v.uniq c).getD 0) = c := by
  have hm : ((v.uniq c).getD 0) ∈ v.withContent c := by
    simp only [View.uniq, dite_eq_left h]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

/-- The unique wall whose opposite neighbour is an empty node, if there is one. -/
def View.splitWall (v : View) : Option Dir := by
  by_cases h : v.splitCount = 1
  · have hne : (v.splitDirs).Nonempty := by
      obtain ⟨a, ha⟩ := (Finset.card_eq_one (s := v.splitDirs)).mp (by rw [View.splitCount] at h; exact h)
      exact ⟨a, by rw [ha]; simp⟩
    exact some ((v.splitDirs).min' hne)
  · exact none

/-- The wall found by `splitWall` is a wall whose opposite neighbour is an empty node. -/
lemma splitWall_spec (v : View) (h : v.splitCount = 1) :
    v.nb ((v.splitWall).getD 0) = .wall ∧ v.nb (opp ((v.splitWall).getD 0)) = .empty := by
  have hm : ((v.splitWall).getD 0) ∈ v.splitDirs := by
    simp only [View.splitWall, dite_eq_left h]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

/-- **A direction choice**, described in terms of the view: the direction the rule chooses
in the canonical frame, with the reason why it is determined by the view. -/
inductive DirChoice where
  /-- Stay put. -/
  | stay
  /-- The unique neighbour holding the content `c`. -/
  | towards (c : Cell)
  /-- The direction opposite to the unique neighbour holding the content `c`. -/
  | oppAt (c : Cell)
  /-- The direction opposite to the unique wall whose opposite neighbour is an empty node. -/
  | oppWall
  deriving DecidableEq, Repr

/-- The direction of the choice in the canonical frame, if the robot moves. -/
def DirChoice.dirIn (v : View) : DirChoice → Option Dir
  | .stay => none
  | .towards c => v.uniq c
  | .oppAt c => (v.uniq c).map opp
  | .oppWall => (v.splitWall).map opp

/-- The choice is **determined by the view**: the content `c` occurs at exactly one neighbour,
or there is exactly one wall whose opposite neighbour is an empty node.  This is the reason
why the move of the robot does not depend on the frame. -/
def DirChoice.Valid (v : View) : DirChoice → Prop
  | .stay => True
  | .towards c => v.cnt c = 1
  | .oppAt c => v.cnt c = 1
  | .oppWall => v.splitCount = 1

/-- The validity of a choice is decidable. -/
instance DirChoice.decidableValid (v : View) (ch : DirChoice) :
    Decidable (DirChoice.Valid v ch) := by
  cases ch <;> simp only [DirChoice.Valid] <;> infer_instance

/-- A choice of the rule table, with the certificate that it is determined by the view. -/
structure Choice (v : View) where
  /-- The new colour of the robot. -/
  col : Colour
  /-- The direction it moves in. -/
  ch : DirChoice
  /-- The certificate that the direction is determined by the view. -/
  valid : DirChoice.Valid v ch

/-- The rules of the main phase, transcribed from `search/grid2/main2.py` (lines 16-62). -/
def mainChoice (v : View) : Option (Choice v) :=
  if h : v.self = .wk then
    -- the tower {W, K}
    if h2 : v.occCount = 1 ∧ v.cnt .k1 = 1 then
      -- the arrival tower, next to the marker K: shift away from it
      if h3 : v.nb (opp ((v.uniq .k1).getD 0)) = .wall then
        some ⟨v.own, .stay, trivial⟩      -- the north-east corner: the tower is done
      else
        some ⟨v.own, .oppAt .k1, h2.2⟩
    else if h3 : v.occCount = 1 ∧ v.cnt .w1 = 1 then
      -- the tower after the shift, next to the marker W: split
      if h4 : v.own = .W then some ⟨.W, .stay, trivial⟩
      else if h5 : v.splitCount = 1 then
        some ⟨.K, .oppWall, h5⟩
      else none
    else none
  else if h6 : v.self.count = 3 then
    some ⟨v.own, .stay, trivial⟩                      -- the final 3-tower
  else if h7 : v.self.count ≠ 1 then
    none                                             -- not alone on the node
  else if h8 : v.own = .W then
    if h9 : v.occCount = 1 ∧ v.cnt .k1 = 1 then
      some ⟨.W, .towards .k1, h9.2⟩                       -- follow the leader
    else if h10 : v.occCount = 2 ∧ v.cnt .k1 = 1 ∧ v.cnt .w1 = 1 ∧ v.hasWall then
      some ⟨.W, .towards .k1, h10.2.1⟩                    -- descent start
    else if h11 : v.occCount = 1 ∧ v.cnt .wk = 1 ∧ v.hasWall then
      some ⟨.W, .stay, trivial⟩                      -- the marker W beside the tower
    else if h12 : v.occCount = 1 ∧ v.cnt .w1 = 1 ∧ v.hasWall then
      some ⟨.K, .stay, trivial⟩                      -- the marker turns K
    else if h13 : v.occCount = 0 then
      some ⟨.W, .stay, trivial⟩
    else none
  else
    if h14 : v.occCount = 1 ∧ v.cnt .w1 = 1 then
      -- the leader, with the follower behind it
      if h15 : v.nb (opp ((v.uniq .w1).getD 0)) = .wall then
        some ⟨.K, .towards .w1, h14.2⟩                    -- the pair swaps at the far wall
      else
        some ⟨.K, .oppAt .w1, h14.2⟩                 -- the leader travels
    else if h16 : v.occCount = 2 ∧ v.cnt .w1 = 1 ∧ v.cnt .k1 = 1 ∧ v.hasWall then
      -- the arrival at the north wall, beside the marker K
      if h17 : v.nb (opp ((v.uniq .w1).getD 0)) = .wall then some ⟨.K, .stay, trivial⟩ else none
    else if h18 : v.occCount = 1 ∧ v.cnt .wk = 1 ∧ v.hasWall then
      some ⟨.W, .towards .wk, h18.2.1⟩                    -- the marker steps onto the tower
    else if h19 : v.occCount = 1 ∧ v.cnt .k1 = 1 ∧ v.hasWall then
      some ⟨.K, .stay, trivial⟩                      -- the marker beside the arriving leader
    else if h20 : v.occCount = 0 then
      some ⟨.K, .stay, trivial⟩
    else none

/-- The seven extra views of the column-0 hand-over, transcribed from
`search/grid2/alg32.py` (lines 13-21).  A view is written
`(own colour, content of the own node, north, east, south, west)` in the canonical frame. -/
def extraTable : List (View × (Colour × DirChoice)) :=
  [((⟨.K, .k1, nb4 .empty .k1 .wall .w1⟩ : View), (.W, .towards .empty)),
   ((⟨.W, .w1, nb4 .empty .w1 .k1 .wall⟩ : View), (.K, .towards .k1)),
   ((⟨.W, .w1, nb4 .empty .empty .empty .w1⟩ : View), (.K, .stay)),
   ((⟨.K, .k1, nb4 .empty .k1 .k1 .wall⟩ : View), (.W, .towards .empty)),
   ((⟨.K, .k1, nb4 .empty .empty .empty .k1⟩ : View), (.W, .stay)),
   ((⟨.W, .w1, nb4 .empty .empty .empty .empty⟩ : View), (.W, .stay)),
   ((⟨.W, .w1, nb4 .empty .empty .empty .wall⟩ : View), (.K, .oppWall))]

/-- The rule table of the algorithm: the extra views of `alg32.py` first, then the rules of
the main phase (`search/grid2/alg32.py`, lines 22-26). -/
def choice (v : View) : Option (Colour × DirChoice) :=
  match extraTable.find? fun e => e.1 == v with
  | some e => some (e.2.1, e.2.2)
  | none => match mainChoice v with
    | some c => some (c.col, c.ch)
    | none => none

/-- The action of the algorithm on the view `v`: the new colour and the move.  A view with
no rule is a no-op: the robot keeps its colour and stays (`search/grid2/alg32.py`, line 26). -/
def action (v : View) : Colour × Move :=
  match choice v with
  | some (col, ch) => (col, match ch.dirIn v with | none => .stay | some d => .step d)
  | none => (v.own, .stay)

/-- The element found by `List.find?` is in the list and satisfies the predicate. -/
lemma find?_spec' {α : Type} (p : α → Bool) (l : List α) {a : α} (h : l.find? p = some a) :
    a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.find?_cons] at h
    split at h
    · rename_i hb
      have hba : b = a := Option.some.inj h
      subst hba
      exact ⟨List.Mem.head _, hb⟩
    · obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

/-- The element found by `List.find?` is in the list. -/
lemma mem_of_find?_eq_some {α : Type} (p : α → Bool) (l : List α) {a : α}
    (h : l.find? p = some a) : a ∈ l := (find?_spec' p l h).1

/-- Every extra view of the table is a valid choice: the direction is determined by the view. -/
theorem extraTable_valid : (extraTable.all fun e => decide (DirChoice.Valid e.1 e.2.2)) = true := by
  decide

/-- The choice of the algorithm is determined by the view. -/
theorem choice_valid (v : View) (col : Colour) (ch : DirChoice)
    (h : choice v = some (col, ch)) : DirChoice.Valid v ch := by
  unfold choice at h
  split at h
  · -- one of the seven extra views
    rename_i e he
    have hev : e.1 = v := of_decide_eq_true (find?_spec' _ _ he).2
    have hh : (e.2.1, e.2.2) = (col, ch) := Option.some.inj h
    have hch : e.2.2 = ch := congrArg Prod.snd hh
    have hmem : e ∈ extraTable := mem_of_find?_eq_some _ _ he
    have hall := List.all_eq_true.mp extraTable_valid
    rw [← hev, ← hch]
    exact of_decide_eq_true (hall e hmem)
  · -- the main phase
    rename_i hmain
    cases hm : mainChoice v with
    | none => simp [hm] at h
    | some c =>
      have hh : some (c.col, c.ch) = some (col, ch) := by simpa [hm] using h
      have hh2 : (c.col, c.ch) = (col, ch) := Option.some.inj hh
      have hch : c.ch = ch := congrArg Prod.snd hh2
      exact hch ▸ c.valid


/-- The table of the 37 canonical views that occur in the executions of
`search/grid2/alg32.py` (all grids with `4 ≤ m ≤ 30` and `3 ≤ n ≤ 30`), with the action the
algorithm takes on each; 23 of them are *enabled* (the robot moves or changes colour) and
14 are no-ops.  This is the transcription of the rule table that `viewTable_correct` checks. -/
def viewTable : List (View × (Colour × Move)) :=
  [((⟨.W, .w1, nb4 .empty .empty .empty .empty⟩ : View), (.W, .stay)),
  ((⟨.W, .w1, nb4 .empty .empty .empty .k1⟩ : View), (.W, .step 3)),
  ((⟨.W, .w1, nb4 .empty .empty .empty .w1⟩ : View), (.K, .stay)),
  ((⟨.W, .w1, nb4 .empty .empty .empty .wall⟩ : View), (.K, .step 1)),
  ((⟨.W, .w1, nb4 .empty .empty .k1 .wall⟩ : View), (.W, .step 2)),
  ((⟨.W, .w1, nb4 .empty .empty .w1 .wall⟩ : View), (.K, .stay)),
  ((⟨.W, .w1, nb4 .empty .empty .wk .wall⟩ : View), (.W, .stay)),
  ((⟨.W, .w1, nb4 .empty .k1 .empty .wall⟩ : View), (.W, .step 1)),
  ((⟨.W, .w1, nb4 .empty .k1 .w1 .wall⟩ : View), (.W, .step 1)),
  ((⟨.W, .w1, nb4 .empty .k1 .wall .wall⟩ : View), (.W, .step 1)),
  ((⟨.W, .w1, nb4 .empty .w1 .k1 .wall⟩ : View), (.K, .step 2)),
  ((⟨.W, .w1, nb4 .k1 .w1 .wall .wall⟩ : View), (.W, .step 0)),
  ((⟨.W, .wk, nb4 .empty .empty .k1 .wall⟩ : View), (.W, .step 0)),
  ((⟨.W, .wk, nb4 .empty .empty .w1 .wall⟩ : View), (.W, .stay)),
  ((⟨.W, .wk, nb4 .empty .k1 .wall .wall⟩ : View), (.W, .stay)),
  ((⟨.W, .wk, nb4 .empty .w1 .wall .wall⟩ : View), (.W, .stay)),
  ((⟨.W, .w2k, nb4 .empty .empty .wall .wall⟩ : View), (.W, .stay)),
  ((⟨.K, .k1, nb4 .empty .empty .empty .k1⟩ : View), (.W, .stay)),
  ((⟨.K, .k1, nb4 .empty .empty .empty .w1⟩ : View), (.K, .step 1)),
  ((⟨.K, .k1, nb4 .empty .empty .empty .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .k1, nb4 .empty .empty .k1 .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .k1, nb4 .empty .empty .w1 .wall⟩ : View), (.K, .step 0)),
  ((⟨.K, .k1, nb4 .empty .empty .wk .wall⟩ : View), (.W, .step 2)),
  ((⟨.K, .k1, nb4 .empty .empty .wall .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .k1, nb4 .empty .k1 .k1 .wall⟩ : View), (.W, .step 0)),
  ((⟨.K, .k1, nb4 .empty .k1 .wall .w1⟩ : View), (.W, .step 0)),
  ((⟨.K, .k1, nb4 .empty .k1 .wall .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .k1, nb4 .empty .w1 .empty .wall⟩ : View), (.K, .step 1)),
  ((⟨.K, .k1, nb4 .empty .w1 .k1 .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .k1, nb4 .empty .w1 .wall .wall⟩ : View), (.K, .step 1)),
  ((⟨.K, .k1, nb4 .empty .wk .wall .wall⟩ : View), (.W, .step 1)),
  ((⟨.K, .k1, nb4 .k1 .w1 .wall .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .wk, nb4 .empty .empty .k1 .wall⟩ : View), (.K, .step 0)),
  ((⟨.K, .wk, nb4 .empty .empty .w1 .wall⟩ : View), (.K, .step 1)),
  ((⟨.K, .wk, nb4 .empty .k1 .wall .wall⟩ : View), (.K, .stay)),
  ((⟨.K, .wk, nb4 .empty .w1 .wall .wall⟩ : View), (.K, .step 0)),
  ((⟨.K, .w2k, nb4 .empty .empty .wall .wall⟩ : View), (.K, .stay))]

/-- **The transcription of the rule table is correct.**  On each of the 37 views that occur in
the executions, the algorithm takes the action of the table of `search/grid2/alg32.py`. -/
theorem viewTable_correct :
    (viewTable.all fun e => decide (action e.1 = (e.2.1, e.2.2))) = true := by
  decide +kernel

/-- The table has the 37 views of the report; 23 of them are *enabled* (the robot moves
or changes colour) and 14 are no-ops, as the report says. -/
theorem viewTable_length : viewTable.length = 37 := by decide +kernel

/-- The number of enabled views of the table. -/
theorem viewTable_enabled :
    (viewTable.filter fun e => decide ((e.2.1, e.2.2) ≠ (e.1.own, Move.stay))).length = 23 := by
  decide +kernel

/-! ## The configuration -/

/-- A robot: the node it is on and the colour of its light. -/
structure Bot where
  /-- The node of the robot, as a pair (row, column). -/
  pos : Nat × Nat
  /-- The colour of the light of the robot. -/
  col : Colour
  deriving DecidableEq

/-- A configuration of the three robots on the grid. -/
abbrev Config (m n : ℕ) := Fin 3 → Bot

/-- The white robots on the node `p`. -/
def whites (c : Config m n) (p : Nat × Nat) : Finset (Fin 3) :=
  (Finset.univ : Finset (Fin 3)).filter fun i => (c i).pos = p ∧ (c i).col = .W

/-- The black robots on the node `p`. -/
def blacks (c : Config m n) (p : Nat × Nat) : Finset (Fin 3) :=
  (Finset.univ : Finset (Fin 3)).filter fun i => (c i).pos = p ∧ (c i).col = .K

/-- There are only three robots, so a node holds at most three of them. -/
lemma whites_blacks_le (c : Config m n) (p : Nat × Nat) :
    (whites c p).card + (blacks c p).card ≤ 3 := by
  have hdisj : Disjoint (whites c p) (blacks c p) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hk : (c i).col = .K := (Finset.mem_filter.mp hi2).2.2
    have hw : (c i).col = .W := (Finset.mem_filter.mp hi1).2.2
    rw [hk] at hw
    exact absurd hw (by simp)
  have hcard : (whites c p ∪ blacks c p).card = (whites c p).card + (blacks c p).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (whites c p ∪ blacks c p).card ≤ 3 := by
    have hsub : whites c p ∪ blacks c p ⊆ (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
    simpa using Finset.card_le_card hsub
  omega

/-- The content of the node `p`: the colours of the robots on it. -/
def contentAt (c : Config m n) (p : Nat × Nat) : Cell :=
  Cell.ofCounts (whites c p).card (blacks c p).card (whites_blacks_le c p)

/-- The neighbour of the node `p` in the world direction `d`, if it is on the grid. -/
def nbrPos (m n : ℕ) (p : Nat × Nat) (d : Dir) : Option (Nat × Nat) :=
  let q := if d.val == 0 then (if p.1 == 0 then none else some (p.1 - 1, p.2))
    else if d.val == 1 then some (p.1, p.2 + 1)
    else if d.val == 2 then some (p.1 + 1, p.2)
    else (if p.2 == 0 then none else some (p.1, p.2 - 1))
  match q with
  | some (r, c) => if r < m && c < n then some (r, c) else none
  | none => none

/-- The four neighbours of the node `p`, as seen from `p`: north, east, south, west.  A
neighbour that is not on the grid is a wall. -/
def neighbourhood (c : Config m n) (p : Nat × Nat) : Dir → Cell :=
  fun d => match nbrPos m n p d with
    | none => .wall
    | some q => contentAt c q

/-- The view of the robot `i`: its own colour, the content of its node, and the canonical
view of its neighbourhood. -/
def viewOf (c : Config m n) (i : Fin 3) : View :=
  let p := (c i).pos
  { own := (c i).col, self := contentAt c p, nb := canon (neighbourhood c p) }

/-- The direction of a move, if the robot moves. -/
def Move.dir : Move → Option Dir
  | .stay => none
  | .step d => some d

/-- The new robot: it moves in the world direction `d` (if any) and takes the colour `col`. -/
def moveBot (m n : ℕ) (b : Bot) (col : Colour) (d : Option Dir) : Bot :=
  match d with
  | none => { pos := b.pos, col := col }
  | some w =>
    match nbrPos m n b.pos w with
    | some q => { pos := q, col := col }
    | none => { pos := b.pos, col := col }

/-- The new robot of robot `i` in one round, the direction of the canonical frame being
read by `dirf`. -/
def newBot (m n : ℕ) (c : Config m n) (i : Fin 3) (dirf : Option Dir → Option Dir) : Bot :=
  let a := action (viewOf c i)
  match a.2 with
  | .stay => moveBot m n (c i) a.1 none
  | .step d => moveBot m n (c i) a.1 (dirf (some d))

/-- One FSYNC round: every robot looks, computes and moves.  The direction of the canonical
frame is read in the canonical frame of the neighbourhood, which is the frame the simulation
uses (the first symmetry realising the canonical view). -/
def step (m n : ℕ) (c : Config m n) : Config m n := fun i =>
  newBot m n c i fun d => d.map (canonFrame (neighbourhood c (c i).pos))

/-- One FSYNC round in which the scheduler chooses, for every robot, the **frame** it uses:
the frame tells which world direction each place of the canonical view stands for.  The
scheduler may only choose a frame that realises the canonical view of the robot. -/
def stepAdv (m n : ℕ) (σ : Fin 3 → (Dir → Dir)) (c : Config m n) : Config m n := fun i =>
  newBot m n c i fun d => d.map (σ i)

/-! ## The scheduler -/

/-- The canonical frame is a bijection of the four directions. -/
lemma canonFrame_bij (nb : Dir → Cell) : Function.Injective (canonFrame nb) ∧
    Function.Surjective (canonFrame nb) :=
  syms_bijective (canonFrame nb) (canonFrame_spec nb).1

/-- The canonical frame gives the canonical view. -/
lemma canonFrame_frame (nb : Dir → Cell) : ∀ i, (perm (canonFrame nb) nb) i = (canon nb) i := by
  intro i
  have h := (canonFrame_spec nb).2
  simp only [nbEq, Bool.and_eq_true] at h
  have h' : (perm (canonFrame nb) nb) i = (canon nb) i := by
    fin_cases i <;> simp_all [perm]
  exact h'

/-- If the content `c` occurs at exactly one index of the canonical view, it occurs at
exactly one index of the neighbourhood, at the index `canonFrame nb j`. -/
lemma content_unique_raw (nb : Dir → Cell) (cv : View) (hcv : cv.nb = canon nb) (c : Cell)
    (j : Dir) (h1 : cv.nb j = c) (h2 : cv.cnt c = 1) :
    ∀ w, nb w = c → w = canonFrame nb j := by
  intro w hw
  obtain ⟨i, hi⟩ := (canonFrame_bij nb).2 w
  have hfr : nb (canonFrame nb i) = cv.nb i := by
    have h := canonFrame_frame nb i
    simp only [perm] at h
    rw [← hcv] at h
    exact h
  have hci : cv.nb i = c := by
    rw [← hfr, hi]
    exact hw
  have huj : i = j := cnt_eq_one_iff cv c h2 i j hci h1
  rw [← hi]; exact huj ▸ rfl

/-- If there is exactly one wall of the canonical view whose opposite neighbour is an empty
node, there is exactly one such wall of the neighbourhood, at the index `canonFrame nb w`. -/
lemma wall_unique_raw (nb : Dir → Cell) (cv : View) (hcv : cv.nb = canon nb) (w : Dir)
    (h1 : cv.nb w = .wall) (h2 : cv.nb (opp w) = .empty)
    (h3 : ∀ w', cv.nb w' = .wall → cv.nb (opp w') = .empty → w' = w) :
    ∀ w'', nb w'' = .wall → nb (opp w'') = .empty → w'' = canonFrame nb w := by
  intro w'' hw1 hw2
  obtain ⟨i, hi⟩ := (canonFrame_bij nb).2 w''
  have hfr : ∀ j, nb (canonFrame nb j) = cv.nb j := by
    intro j
    have h := canonFrame_frame nb j
    simp only [perm] at h
    rw [← hcv] at h
    exact h
  have hwi : cv.nb i = .wall := by
    rw [← hfr, hi]
    exact hw1
  have hwo : cv.nb (opp i) = .empty := by
    have hopp : canonFrame nb (opp i) = opp (canonFrame nb i) :=
      syms_opp (canonFrame nb) (canonFrame_spec nb).1 i
    rw [← hfr, hopp, hi]
    exact hw2
  have hui : i = w := h3 i hwi hwo
  rw [← hi]; exact hui ▸ rfl

/-- **No move is ever decided by the scheduler.**  Let `nb` be the neighbourhood of a robot
and `v` its canonical view; suppose the rule chooses the direction `d` of the canonical frame
(with the reason why it is determined by the view).  Then every frame that realises the
canonical view gives the same world direction, namely the one of the canonical frame. -/
theorem frames_agree (nb : Dir → Cell) (v : View) (hvb : v.nb = canon nb) (col : Colour)
    (ch : DirChoice) (hv : DirChoice.Valid v ch) :
    ∀ σ, σ ∈ syms → (∀ i, (perm σ nb) i = (canon nb) i) →
      ∀ d, ch.dirIn v = some d → σ d = canonFrame nb d := by
  intro σ hσ hframe d hd
  have hσopp : ∀ i, σ (opp i) = opp (σ i) := fun i => syms_opp σ hσ i
  have h0opp : ∀ i, canonFrame nb (opp i) = opp (canonFrame nb i) :=
    fun i => syms_opp (canonFrame nb) (canonFrame_spec nb).1 i
  cases ch with
  | stay => simp [DirChoice.dirIn] at hd
  | towards c =>
    have hd' : d = (v.uniq c).getD 0 := by
      simp only [DirChoice.dirIn] at hd
      cases hu : v.uniq c with
      | none => simp [hu] at hd
      | some x =>
        rw [hu] at hd
        simp only [Option.some.injEq] at hd
        exact hd.symm
    have hj : v.nb ((v.uniq c).getD 0) = c := uniq_spec v c hv
    have hcj : (canon nb) ((v.uniq c).getD 0) = c := by rw [← hvb]; exact hj
    have hraw : ∀ w, nb w = c → w = canonFrame nb ((v.uniq c).getD 0) := by
      intro w hw
      exact content_unique_raw nb v hvb c ((v.uniq c).getD 0) hj hv w hw
    have hσj : σ ((v.uniq c).getD 0) = canonFrame nb ((v.uniq c).getD 0) := by
      have h1 : nb (σ ((v.uniq c).getD 0)) = c := by
        have := hframe ((v.uniq c).getD 0)
        simp only [perm] at this
        rw [hcj] at this
        exact this
      have h2 : nb (canonFrame nb ((v.uniq c).getD 0)) = c := by
        have := canonFrame_frame nb ((v.uniq c).getD 0)
        simp only [perm] at this
        rw [hcj] at this
        exact this
      exact (hraw _ h1).trans (hraw _ h2).symm
    rw [hd']
    exact hσj
  | oppAt c =>
    have hd' : d = opp ((v.uniq c).getD 0) := by
      simp only [DirChoice.dirIn] at hd
      cases hu : v.uniq c with
      | none => simp [hu] at hd
      | some x =>
        rw [hu] at hd
        simp at hd
        exact hd.symm
    have hj : v.nb ((v.uniq c).getD 0) = c := uniq_spec v c hv
    have hcj : (canon nb) ((v.uniq c).getD 0) = c := by rw [← hvb]; exact hj
    have hraw : ∀ w, nb w = c → w = canonFrame nb ((v.uniq c).getD 0) := by
      intro w hw
      exact content_unique_raw nb v hvb c ((v.uniq c).getD 0) hj hv w hw
    have hσj : σ ((v.uniq c).getD 0) = canonFrame nb ((v.uniq c).getD 0) := by
      have h1 : nb (σ ((v.uniq c).getD 0)) = c := by
        have := hframe ((v.uniq c).getD 0)
        simp only [perm] at this
        rw [hcj] at this
        exact this
      have h2 : nb (canonFrame nb ((v.uniq c).getD 0)) = c := by
        have := canonFrame_frame nb ((v.uniq c).getD 0)
        simp only [perm] at this
        rw [hcj] at this
        exact this
      exact (hraw _ h1).trans (hraw _ h2).symm
    rw [hd']
    rw [hσopp, hσj, h0opp]
  | oppWall =>
    have hd' : d = opp ((v.splitWall).getD 0) := by
      simp only [DirChoice.dirIn] at hd
      cases hu : v.splitWall with
      | none => simp [hu] at hd
      | some x =>
        rw [hu] at hd
        simp at hd
        exact hd.symm
    have hv' : v.splitCount = 1 := hv
    have hw := splitWall_spec v hv'
    have hsplit : (v.splitDirs).card = 1 := by
      rw [← View.splitCount]; exact hv'
    have hcard : ∃ a, v.splitDirs = {a} := Finset.card_eq_one.mp hsplit
    obtain ⟨a, ha⟩ := hcard
    have hwmem : ((v.splitWall).getD 0) ∈ v.splitDirs := by
      simp only [View.splitWall, dite_eq_left hv']
      exact Finset.min'_mem (v.splitDirs) _
    have hwmem' : ((v.splitWall).getD 0) = a := by
      rw [ha] at hwmem
      simpa only [Finset.mem_singleton] using hwmem
    have hw' : v.splitDirs = {((v.splitWall).getD 0)} := by
      rw [ha, hwmem']
    have huniq : ∀ w', v.nb w' = .wall → v.nb (opp w') = .empty →
        w' = (v.splitWall).getD 0 := by
      intro w' hw1 hw2
      have hwmem' : w' ∈ v.splitDirs := by
        simp only [View.splitDirs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw1, hw2⟩
      rw [hw'] at hwmem'
      simp only [Finset.mem_singleton] at hwmem'
      exact hwmem'
    have hcw : (canon nb) ((v.splitWall).getD 0) = .wall := by rw [← hvb]; exact hw.1
    have hraw : ∀ w'', nb w'' = .wall → nb (opp w'') = .empty →
        w'' = canonFrame nb ((v.splitWall).getD 0) := by
      intro w'' hw1 hw2
      exact wall_unique_raw nb v hvb ((v.splitWall).getD 0) hw.1 hw.2 huniq w'' hw1 hw2
    have hσw : σ ((v.splitWall).getD 0) = canonFrame nb ((v.splitWall).getD 0) := by
      have h1 : nb (σ ((v.splitWall).getD 0)) = .wall := by
        have := hframe ((v.splitWall).getD 0)
        simp only [perm] at this
        rw [hcw] at this
        exact this
      have h2 : nb (canonFrame nb ((v.splitWall).getD 0)) = .wall := by
        have := canonFrame_frame nb ((v.splitWall).getD 0)
        simp only [perm] at this
        rw [hcw] at this
        exact this
      have h1' : nb (opp (σ ((v.splitWall).getD 0))) = .empty := by
        rw [← hσopp ((v.splitWall).getD 0)]
        have := hframe (opp ((v.splitWall).getD 0))
        simp only [perm] at this
        have hcwo : (canon nb) (opp ((v.splitWall).getD 0)) = .empty := by
          rw [← hvb]; exact hw.2
        rw [hcwo] at this
        exact this
      have h2' : nb (opp (canonFrame nb ((v.splitWall).getD 0))) = .empty := by
        rw [← h0opp ((v.splitWall).getD 0)]
        have := canonFrame_frame nb (opp ((v.splitWall).getD 0))
        simp only [perm] at this
        have hcwo : (canon nb) (opp ((v.splitWall).getD 0)) = .empty := by
          rw [← hvb]; exact hw.2
        rw [hcwo] at this
        exact this
      exact (hraw _ h1 h1').trans (hraw _ h2 h2').symm
    rw [hd']
    rw [hσopp, hσw, h0opp]

/-! ## The scheduler does not matter -/

/-- **No move is ever decided by the scheduler.**  The round of the game does not depend on
the frames the scheduler picks: the frames that realise the canonical view of a robot all
give the same world direction (`frames_agree`). -/
theorem stepAdv_eq_step {m n : ℕ} (c : Config m n) (σ : Fin 3 → (Dir → Dir))
    (hσ : ∀ i, σ i ∈ syms)
    (hσ' : ∀ i j, (perm (σ i) (neighbourhood c (c i).pos)) j
      = (canon (neighbourhood c (c i).pos)) j) :
    stepAdv m n σ c = step m n c := by
  funext i
  unfold step stepAdv newBot
  generalize hac : action (viewOf c i) = a
  cases a with
  | mk col mv =>
    cases mv with
    | stay => simp
    | step d =>
      have ha : action (viewOf c i) = (col, .step d) := by rw [← hac]
      -- the rule table gives a choice
      have hex : ∃ ch, choice (viewOf c i) = some (col, ch) ∧ ch.dirIn (viewOf c i) = some d := by
        cases hc : choice (viewOf c i) with
        | none => simp [hc, action] at ha
        | some p =>
          obtain ⟨col', ch⟩ := p
          have h2 : action (viewOf c i) = (col', match ch.dirIn (viewOf c i) with
              | none => Move.stay | some d' => Move.step d') := by
            simp only [hc, action, Option.some.injEq, Option.some.inj]
          have h3 : (match ch.dirIn (viewOf c i) with
              | none => Move.stay | some d' => Move.step d') = Move.step d := by
            rw [ha] at h2
            exact (congrArg Prod.snd h2).symm
          have hcol : col' = col := by
            rw [ha] at h2
            exact (congrArg Prod.fst h2).symm
          refine ⟨ch, ?_, ?_⟩
          · rw [hcol]
          · cases hdir : ch.dirIn (viewOf c i) with
            | none => simp [hdir] at h3
            | some d' =>
              simp only [hdir, Move.step.injEq] at h3
              exact congrArg some h3
      obtain ⟨ch, hchoice, hdir'⟩ := hex
      have hvalid : DirChoice.Valid (viewOf c i) ch := choice_valid (viewOf c i) col ch hchoice
      have hagree : σ i d = canonFrame (neighbourhood c (c i).pos) d :=
        frames_agree (neighbourhood c (c i).pos) (viewOf c i) (by rfl) col ch hvalid (σ i)
          (hσ i) (hσ' i) d hdir'
      dsimp only
      rw [show Option.map (σ i) (some d) = some (σ i d) from rfl]
      rw [show Option.map (canonFrame (neighbourhood c (c i).pos)) (some d) =
        some (canonFrame (neighbourhood c (c i).pos) d) from rfl]
      rw [hagree]

/-! ## The run and the machine check -/

/-- The starting configuration of the algorithm: a black robot at the corner `(0,0)`, a
white robot at `(2,0)` and a black robot at `(3,0)`.  This is the start of
`search/grid2/alg32.py` (line 27); it needs `m ≥ 4`. -/
def start (m n : ℕ) : Config m n := fun i =>
  match i with
  | 0 => ⟨(0, 0), .K⟩
  | 1 => ⟨(2, 0), .W⟩
  | 2 => ⟨(3, 0), .K⟩

/-- The configuration of the robots after `t` rounds. -/
def run (m n : ℕ) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => step m n (run m n c₀ t)

/-- The views of the table `viewTable`, as a list. -/
def viewTableViews : List View := viewTable.map Prod.fst

/-- Equality of two views, as a Boolean test. -/
def View.beq (a b : View) : Bool :=
  (a.own == b.own) && (a.self == b.self) && nbEq a.nb b.nb

/-- Is the view `v` one of the views of `viewTable`? -/
def memView (v : View) : List View → Bool
  | [] => false
  | w :: ws => View.beq v w || memView v ws

/-- Do all the robots of the configuration `c` see a view of `viewTable`?  On each of these
views the rule table of this file takes the same action as the code `search/grid2/alg32.py`
(`viewTable_correct`), so a run that stays inside `viewTable` is a run of that code. -/
def viewsIn (c : Config m n) : Bool :=
  (List.finRange 3).all fun i => memView (viewOf c i) viewTableViews

/-- The run, together with the set of the nodes visited so far and the check that every view
seen so far is a view of `viewTable` (so that the run is a run of the code
`search/grid2/alg32.py`, and not only of the rule table of this file). -/
def runVisited (m n : ℕ) (c₀ : Config m n) : ℕ → Config m n × Finset (Nat × Nat) × Bool
  | 0 => (c₀, (Finset.univ : Finset (Fin 3)).image fun i => (c₀ i).pos, viewsIn c₀)
  | t + 1 =>
    let r := runVisited m n c₀ t
    let c := r.1
    let c' := step m n c
    (c', r.2.1 ∪ (Finset.univ : Finset (Fin 3)).image fun i => (c' i).pos,
      r.2.2 && viewsIn c')

/-- The first component of `runVisited` is the run. -/
lemma runVisited_run (m n : ℕ) (c₀ : Config m n) (t : ℕ) :
    (runVisited m n c₀ t).1 = run m n c₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runVisited]
    rw [ih]
    rfl

/-- The number of rounds the machine check lets the algorithm run: the pair shuttles down and
up each of the `n - 1` columns that the algorithm sweeps, so the algorithm needs about
`2 m (n - 1)` rounds; the code `search/grid2/alg32.py` stops after exactly `2 m n - 4` rounds
on every grid, so `2 m n` rounds are enough. -/
def rounds (m n : ℕ) : ℕ := 2 * m * n

/-- All the nodes of the grid `m x n`. -/
def allNodes (m n : ℕ) : Finset (Nat × Nat) := (Finset.range m).product (Finset.range n)

/-- The final configuration of the algorithm: the three robots are in the final tower at the
north-east corner of the grid.  This is the end of the last phase of the report
(Section 4.2: "the tower sees the east wall opposite the marker and stays; the marker steps
onto it, and the 3-tower is terminal"). -/
def finalConfig (m n : ℕ) : Config m n := fun i =>
  match i with
  | 0 => ⟨(0, n - 1), .K⟩
  | 1 => ⟨(0, n - 1), .W⟩
  | 2 => ⟨(0, n - 1), .W⟩

/-- The machine check of one grid, as a Boolean conjunction of four facts: the algorithm visits
every node of the grid; the robots have stopped for ever at the end of the run; the run uses
only the views of `viewTable` (on which this file and the code `search/grid2/alg32.py` agree);
and the robots end in the final tower at the north-east corner. -/
def checkGrid (m n : ℕ) : Bool :=
  let r := runVisited m n (start m n) (rounds m n)
  decide (r.2.1 = allNodes m n) &&
    (decide (step m n r.1 = r.1) && (r.2.2 && decide (r.1 = finalConfig m n)))

/-- What the machine check of one grid establishes. -/
theorem checkGrid_spec (m n : ℕ) (h : checkGrid m n = true) :
    ((runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n) ∧
    (step m n (runVisited m n (start m n) (rounds m n)).1
      = (runVisited m n (start m n) (rounds m n)).1) ∧
    ((runVisited m n (start m n) (rounds m n)).2.2 = true) ∧
    ((runVisited m n (start m n) (rounds m n)).1 = finalConfig m n) := by
  have h' : (decide ((runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n) = true) ∧
      (decide (step m n (runVisited m n (start m n) (rounds m n)).1 =
        (runVisited m n (start m n) (rounds m n)).1) = true) ∧
      ((runVisited m n (start m n) (rounds m n)).2.2 = true) ∧
      (decide ((runVisited m n (start m n) (rounds m n)).1 = finalConfig m n) = true) := by
    simp only [checkGrid, Bool.and_eq_true] at h
    exact h
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2.1, h'.2.2.1, of_decide_eq_true h'.2.2.2⟩

/-- The machine check of all the grids with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`. -/
def checkAll : Bool :=
  (List.range 8).all fun m => (List.range 8).all fun n =>
    if decide (4 ≤ m && m ≤ 7 && 3 ≤ n && n ≤ 7) then checkGrid m n else true

/-- **The algorithm explores every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7` and terminates.**
The kernel checks this; no move is ever decided by the scheduler, so a single execution
suffices (`stepAdv_eq_step`, `runAdv_eq_run`). -/
theorem checkAll_eq : checkAll = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- On every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7` the machine check succeeds. -/
theorem grid_ok (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7) (hn : 3 ≤ n) (hn' : n ≤ 7) :
    checkGrid m n = true := by
  have h := List.all_eq_true.mp checkAll_eq
  have h1 := List.all_eq_true.mp (h m (List.mem_range.mpr (by omega)))
  have h2 := h1 n (List.mem_range.mpr (by omega))
  have hcond : (decide (4 ≤ m && m ≤ 7 && 3 ≤ n && n ≤ 7)) = true := by
    have h : 4 ≤ m ∧ m ≤ 7 ∧ 3 ≤ n ∧ n ≤ 7 := by omega
    simp [h]
  simp only [ite_eq_left hcond] at h2
  exact h2

/-- The four facts of the machine check, on a grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`. -/
theorem grid_facts (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7) (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ((runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n) ∧
    (step m n (runVisited m n (start m n) (rounds m n)).1
      = (runVisited m n (start m n) (rounds m n)).1) ∧
    ((runVisited m n (start m n) (rounds m n)).2.2 = true) ∧
    ((runVisited m n (start m n) (rounds m n)).1 = finalConfig m n) :=
  checkGrid_spec m n (grid_ok m n hm hm' hn hn')

/-- **The machine check is not vacuous.**  On the two-column grids the algorithm stops after
a few rounds without exploring the grid — the caveat of the report (Section 6: the grids
`m x 2` are not covered) — so the machine check fails there. -/
theorem checkGrid_two_columns_false (m : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7) :
    checkGrid m 2 = false := by
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- **Result (B), in general.**  On every grid with `m ≥ 4` rows and `n ≥ 3` columns, the
algorithm of `search/grid2/alg32.py` — three robots, two colours, the fixed start at the
corner — explores every node of the grid and the robots stop for ever.

This is the general statement of result (B) of `proof/grid-two-robots.md` (Section 4.2).  The
report proves it by the **phase argument**: the marker robot stays on the north wall just
west of the column being swept, the pair (leader and follower) shuttles down and up that
column, the tower shifts east after each column, and the last column leaves the three
robots in the final tower at the north-east corner; the column-0 hand-over (five rounds,
the seven extra views of `alg32.py`) brings the pair from column 0 to column 1.  The
machine check `grid_ok` covers the grids with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`; the phase
argument is not formalised here. -/
def ThreeRobotsTwoColoursExplore (m n : ℕ) : Prop :=
  ∃ T, (run m n (start m n) (T + 1) = run m n (start m n) T) ∧
    (allNodes m n ⊆ (runVisited m n (start m n) T).2.1)

/-- **Result (B), in general, with the end of the last phase.**  As
`ThreeRobotsTwoColoursExplore`, and moreover the robots end in the final tower at the
north-east corner of the grid, which is the last step of the phase argument of the report
(Section 4.2). -/
def ThreeRobotsTwoColoursEndAtCorner (m n : ℕ) : Prop :=
  ∃ T, (run m n (start m n) (T + 1) = run m n (start m n) T) ∧
    (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) ∧
    (run m n (start m n) T = finalConfig m n)

/-- On every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`, the algorithm explores every node of
the grid and the robots stop for ever. -/
theorem explores_and_terminates (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7) (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ThreeRobotsTwoColoursExplore m n := by
  obtain ⟨hvis, hstep, _, _⟩ := grid_facts m n hm hm' hn hn'
  refine ⟨rounds m n, ?_, ?_⟩
  · -- the robots have stopped for ever
    have hstep' : step m n (run m n (start m n) (rounds m n)) = run m n (start m n) (rounds m n) := by
      rw [runVisited_run] at hstep
      exact hstep
    rw [show run m n (start m n) (rounds m n + 1) =
      step m n (run m n (start m n) (rounds m n)) from rfl]
    exact hstep'
  · -- every node has been visited
    have hvis' : (runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n := hvis
    rw [hvis']

/-- On every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`, the algorithm explores every node of the
grid, the robots stop for ever, and they end in the final tower at the north-east corner. -/
theorem explores_terminates_and_ends_at_corner (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7)
    (hn : 3 ≤ n) (hn' : n ≤ 7) : ThreeRobotsTwoColoursEndAtCorner m n := by
  obtain ⟨hvis, hstep, _, hfin⟩ := grid_facts m n hm hm' hn hn'
  refine ⟨rounds m n, ?_, ?_, ?_⟩
  · -- the robots have stopped for ever
    have hstep' : step m n (run m n (start m n) (rounds m n)) = run m n (start m n) (rounds m n) := by
      rw [runVisited_run] at hstep
      exact hstep
    rw [show run m n (start m n) (rounds m n + 1) =
      step m n (run m n (start m n) (rounds m n)) from rfl]
    exact hstep'
  · -- every node has been visited
    have hvis' : (runVisited m n (start m n) (rounds m n)).2.1 = allNodes m n := hvis
    rw [hvis']
  · -- the robots are in the final tower at the north-east corner
    have hfin' : run m n (start m n) (rounds m n) = finalConfig m n := by
      rw [runVisited_run] at hfin
      exact hfin
    exact hfin'

/-! ## The scheduler does not matter, round after round -/

/-- An execution in which the scheduler chooses, in every round, a frame for every robot:
`σ t i` is the frame the scheduler gives to robot `i` in round `t`. -/
def runAdv (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => stepAdv m n (σ t) (runAdv m n σ c₀ t)

/-- **For every choice of the scheduler, the execution is the same.**  The scheduler may pick,
in every round and for every robot, any frame that realises the canonical view of that robot;
the resulting execution is the execution of `run`, because no move of the algorithm is ever
decided by the scheduler (`frames_agree`).  This is what licenses a single machine check of
the algorithm: it settles the executions of *all* the schedulers at once. -/
theorem runAdv_eq_run (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n)
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run m n c₀ t) (run m n c₀ t i).pos)) j
        = (canon (neighbourhood (run m n c₀ t) (run m n c₀ t i).pos)) j) :
    ∀ t, runAdv m n σ c₀ t = run m n c₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : ∀ i, σ t i ∈ syms ∧
        ∀ j, (perm (σ t i) (neighbourhood (runAdv m n σ c₀ t) (runAdv m n σ c₀ t i).pos)) j
          = (canon (neighbourhood (runAdv m n σ c₀ t) (runAdv m n σ c₀ t i).pos)) j := by
      intro i
      rw [ih]
      exact h t i
    have hstep : stepAdv m n (σ t) (runAdv m n σ c₀ t) = step m n (runAdv m n σ c₀ t) :=
      stepAdv_eq_step (runAdv m n σ c₀ t) (σ t) (fun i => (h' i).1) (fun i j => (h' i).2 j)
    show stepAdv m n (σ t) (runAdv m n σ c₀ t) = run m n c₀ (t + 1)
    rw [hstep, ih]
    rfl

/-- **Result (B), for every scheduler.**  On every grid with `4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`,
the algorithm explores every node of the grid and the robots stop for ever, *whatever the
scheduler does*: the scheduler only chooses the frames that realise the canonical views of
the robots, and the execution does not depend on those choices. -/
theorem explores_and_terminates_for_every_scheduler (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7)
    (hn : 3 ≤ n) (hn' : n ≤ 7) (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j) :
    ∃ T, (runAdv m n σ (start m n) (T + 1) = runAdv m n σ (start m n) T) ∧
      (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) := by
  obtain ⟨T, hstop, hvis⟩ := explores_and_terminates m n hm hm' hn hn'
  refine ⟨T, ?_, hvis⟩
  rw [runAdv_eq_run m n σ (start m n) h, runAdv_eq_run m n σ (start m n) h]
  exact hstop

/-- The **canonical scheduler**: in every round, every robot is given the frame that realises
the canonical view of its neighbourhood.  This is the choice the simulation of
`search/grid2/model.py` makes (the first symmetry realising the canonical view), and it shows
that the hypothesis of `explores_and_terminates_for_every_scheduler` is satisfiable. -/
def canonicalScheduler (m n : ℕ) : ℕ → Fin 3 → (Dir → Dir) :=
  fun t i => canonFrame (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)

/-- The canonical scheduler is admissible: its frames are symmetries of the square and they
realise the canonical view of every robot, in every round. -/
theorem canonicalScheduler_admissible (m n : ℕ) :
    ∀ t i, canonicalScheduler m n t i ∈ syms ∧
      ∀ j, (perm (canonicalScheduler m n t i)
          (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j := by
  intro t i
  refine ⟨(canonFrame_spec _).1, ?_⟩
  intro j
  exact canonFrame_frame _ j

/-- **Result (B), for the canonical scheduler.**  On every grid with `4 ≤ m ≤ 7` and
`3 ≤ n ≤ 7`, the algorithm explores every node of the grid and the robots stop for ever;
this is the concrete scheduler of the simulation, and it is one instance of
`explores_and_terminates_for_every_scheduler`. -/
theorem explores_and_terminates_canonical_scheduler (m n : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 7)
    (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ∃ T, (runAdv m n (canonicalScheduler m n) (start m n) (T + 1)
        = runAdv m n (canonicalScheduler m n) (start m n) T) ∧
      (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) :=
  explores_and_terminates_for_every_scheduler m n hm hm' hn hn' (canonicalScheduler m n)
    (canonicalScheduler_admissible m n)

end MobilityMatters.Theorems.GridThreeRobotsTwoColours
