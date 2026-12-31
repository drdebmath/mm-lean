module

public import MobilityMatters.Survey.ObliviousExploration.GridFull

@[expose] public section

/-!
# Three oblivious robots cannot explore the `(2,2)`-grid, with the full view

Theorem 2 of [Devismes2012Grid] (which takes it from the ring of four nodes of
[Devismes2013Probabilistic]):
no deterministic protocol with three oblivious robots explores the `(2,2)`-grid and stops.  It is
proved here **in the generated model** `Models.model_grid` (full view, strong multiplicity,
frames chosen by the adversary among the eight symmetries of the grid, the `async` scheduler of
the variant read as fair atomic rounds): every algorithm with three robots fails on the
`(2,2)`-grid from the tower-free start `{(0,0), (0,1), (1,1)}` (`twoByTwo_fails`).

**The argument.**  A robot's view on the `(2,2)`-grid is, up to the symmetries of the grid, one of
seven *classes* (a tower of three; a tower and a neighbour, seen from the tower or from the
neighbour; three robots and a hole, seen from a robot next to the hole or from the robot
opposite it; a tower and the opposite node, seen from either).  The adversary gives every robot
a frame in which it sees the **canonical** view of its class (`ckey`, `crep`), so the robot does
what the algorithm does on that one view: stay, or step to one of the two neighbours of its node
(`normAct`, three choices).  An algorithm therefore acts like one of `3^7` behaviours (`β`).
For each, an explicit **lasso** (a prefix of rounds and a cycle of rounds, each round an active
set and a frame per robot; `Lasso`) is an execution of the algorithm that is fair and either
never visits some node or never stops.  The lassos are checked by the kernel (`check`, `decide`),
and a case tree on the behaviour with 39 leaves covers all `3^7` behaviours.  The soundness of the
check (`sound`) turns a checked lasso into an actual fair execution of the generated model in
which the goal fails.

This is the record-falsifying fact of rows 21 and 23 of `verify/survey/oblivious-exploration.md`:
"three robots explore any grid with at least three nodes" is false at the `(2,2)`-grid.
-/

namespace MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.ObliviousGridFull
open MobilityMatters.Survey.ObliviousExploration.GeneratedGrid

/-! ## The nodes and the eight frames of the `(2,2)`-grid -/

/-- The node of index `u = 2r + c`. -/
def nd (u : Fin 4) : Fin 2 × Fin 2 := (⟨u.val / 2, by omega⟩, ⟨u.val % 2, by omega⟩)

/-- The index `2r + c` of a node. -/
def ix (x : Fin 2 × Fin 2) : Fin 4 := ⟨2 * x.1.val + x.2.val, by omega⟩

/-- `ix` undoes `nd`: the index of the node decoded from `u` is `u` itself. -/
theorem ix_nd : ∀ u, ix (nd u) = u := by decide
/-- `nd` undoes `ix`: the node encoded from the index of `x` is `x` itself. -/
theorem nd_ix : ∀ x, nd (ix x) = x := by decide

/-- The eight symmetries of the `(2,2)`-grid, as permutations of the node indices `2r + c`
(global to local). -/
def frTbl : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 0, 3, 2], ![1, 3, 0, 2], ![2, 0, 3, 1], ![2, 3, 0, 1], ![3, 1, 2, 0], ![3, 2, 1, 0]]
/-- Their inverses (local to global). -/
def frInv : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 0, 3, 2], ![2, 0, 3, 1], ![1, 3, 0, 2], ![2, 3, 0, 1], ![3, 1, 2, 0], ![3, 2, 1, 0]]
/-- The key of the canonical view of each of the seven classes: the occupancy of the four
nodes in the local frame and the local node of the robot. -/
def ckey : Fin 7 → List ℕ × Fin 4 := ![([0, 0, 0, 3], 3), ([0, 0, 1, 2], 2), ([0, 0, 1, 2], 3), ([0, 1, 1, 1], 1), ([0, 1, 1, 1], 3), ([0, 1, 2, 0], 1), ([0, 1, 2, 0], 2)]
/-- A placement of the canonical view of each class, robot `0` being the robot. -/
def crep : Fin 7 → Fin 3 → Fin 4 := ![![3, 3, 3], ![2, 3, 3], ![3, 2, 3], ![1, 2, 3], ![3, 1, 2], ![1, 2, 2], ![2, 1, 2]]

/-- `frInv t` undoes `frTbl t`: applying frame `t` and then its inverse returns the original node index `u`. -/
theorem frInv_tbl : ∀ t u, frInv t (frTbl t u) = u := by decide
/-- `frTbl t` undoes `frInv t`: applying the inverse of frame `t` and then frame `t` returns the original node index `u`. -/
theorem frTbl_inv : ∀ t u, frTbl t (frInv t u) = u := by decide
/-- Every frame `frTbl t` preserves adjacency in both directions: `a` and `b` are adjacent in the `(2,2)`-grid exactly when their images under frame `t` are. -/
theorem fr_adj : ∀ (t : Fin 8) (a b : Fin 2 × Fin 2), (gridGraph 2 2).Adj a b ↔
    (gridGraph 2 2).Adj (nd (frTbl t (ix a))) (nd (frTbl t (ix b))) := by decide

/-- The frame of index `t`. -/
def fr (t : Fin 8) : Frame (gridGraph 2 2) where
  toFun x := nd (frTbl t (ix x))
  invFun x := nd (frInv t (ix x))
  left_inv x := by rw [ix_nd, frInv_tbl, nd_ix]
  right_inv x := by rw [ix_nd, frTbl_inv, nd_ix]
  adj a b := fr_adj t a b

/-! ## Views, classes and the normalised action -/

/-- The number of robots of the placement `p` (node indices) on the local node `y` of frame `t`. -/
def acount (t : Fin 8) (p : Fin 3 → Fin 4) (y : Fin 4) : ℕ :=
  (Finset.univ.filter (fun j => frTbl t (p j) = y)).card

/-- The **key** of the view of robot `i`: the local occupancy and the local node of the robot. -/
def akey (t : Fin 8) (p : Fin 3 → Fin 4) (i : Fin 3) : List ℕ × Fin 4 :=
  ([acount t p 0, acount t p 1, acount t p 2, acount t p 3], frTbl t (p i))

/-- The class of the view, when it is canonical. -/
def classOf (t : Fin 8) (p : Fin 3 → Fin 4) (i : Fin 3) : Option (Fin 7) :=
  (List.finRange 7).find? (fun k => decide (ckey k = akey t p i))

/-- If the view of robot `i` in placement `p` under frame `t` is classified as class `k`, then the canonical key of `k` is exactly that view's key: the local occupancy and local node given by `akey`. -/
theorem classOf_key {t : Fin 8} {p : Fin 3 → Fin 4} {i : Fin 3} {k : Fin 7}
    (h : classOf t p i = some k) : ckey k = akey t p i := by
  have := List.find?_some h
  simpa using this

/-- Each representative placement `crep k`, read in frame `0` from robot `0`, has exactly the canonical key `ckey k` of its class. -/
theorem crep_key : ∀ k, akey 0 (crep k) 0 = ckey k := by decide

/-- The neighbours of a node: `nbr o 0 = o`, and `nbr o 1`, `nbr o 2` its two neighbours. -/
def nbr : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![1, 0, 3], ![2, 0, 3], ![3, 1, 2]]

/-- The **normalised action** of a robot whose local node is `o`: `0` (stay, or a step to a
node that is not a neighbour, which the engine ignores), `1` or `2` (a step to `nbr o 1`,
`nbr o 2`). -/
def normAct (o : Fin 4) : RobotAct (Fin 2 × Fin 2) → Fin 3
  | .stay => 0
  | .step x => if ix x = nbr o 1 then 1 else if ix x = nbr o 2 then 2 else 0

/-- The **abstract move**: the global node a robot reaches with the normalised action `v`. -/
def amove (t : Fin 8) (p : Fin 3 → Fin 4) (i : Fin 3) (v : Fin 3) : Fin 4 :=
  frInv t (nbr (frTbl t (p i)) v)

/-! ## Lassos and their check -/

/-- A **round**: the active robots and the frame of every robot. -/
structure Rnd where
  act : Fin 3 → Bool
  frm : Fin 3 → Fin 8

/-- A **lasso**: `pre` rounds, then a cycle of `len` rounds repeated for ever; `rnds` are the
`pre + len` rounds and `poss` the `pre + len + 1` placements before and after them. -/
structure Lasso where
  pre : ℕ
  len : ℕ
  rnds : List Rnd
  poss : List (Fin 3 → Fin 4)

/-- The default round used to fill missing rounds in `check`: no robot is active and every robot uses frame `0`. -/
def dRnd : Rnd := ⟨fun _ => false, fun _ => 0⟩

/-- The start: `(0,0)`, `(0,1)`, `(1,1)`; the node `(1,0)` is free. -/
def START : Fin 3 → Fin 4 := ![0, 1, 3]

/-- The robot `i` follows the behaviour `b` in the round `r` from `p` to `q`. -/
def robotOK (b : Fin 7 → Option (Fin 3)) (r : Rnd) (p q : Fin 3 → Fin 4) (i : Fin 3) : Bool :=
  if r.act i then
    match classOf (r.frm i) p i with
    | some k =>
      match b k with
      | some v => decide (q i = amove (r.frm i) p i v)
      | none => false
    | none => false
  else decide (q i = p i)

/-- The **check** of a lasso against a partial behaviour. -/
def check (b : Fin 7 → Option (Fin 3)) (L : Lasso) : Bool :=
  decide (1 ≤ L.len) && decide (L.rnds.length = L.pre + L.len) &&
  decide (L.poss.getD 0 START = START) &&
  decide (L.poss.getD (L.pre + L.len) START = L.poss.getD L.pre START) &&
  (List.range (L.pre + L.len)).all (fun j => (List.finRange 3).all (fun i =>
    robotOK b (L.rnds.getD j dRnd) (L.poss.getD j START) (L.poss.getD (j + 1) START) i)) &&
  (List.finRange 3).all (fun i => (List.range L.len).any (fun j => (L.rnds.getD (L.pre + j) dRnd).act i)) &&
  ((List.finRange 4).any (fun v => (List.range (L.pre + L.len + 1)).all (fun j =>
      (List.finRange 3).all (fun i => decide (L.poss.getD j START i ≠ v)))) ||
    (List.range L.len).any (fun j =>
      decide (L.poss.getD (L.pre + j + 1) START ≠ L.poss.getD (L.pre + j) START)))


/-! ## The lassos (generated by a search; checked by the kernel) -/


/-- An explicit lasso with no prefix and a cycle of three rounds, every placement the start `START`; in each round exactly one robot is active. -/
def lasso0 : Lasso := ⟨0, 3, [⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 1, 3], ![0, 1, 3], ![0, 1, 3]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of three rounds: the first round moves robot `1` from node `1` to node `0`, after which every placement is `![0, 0, 3]`. -/
def lasso1 : Lasso := ⟨1, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![4, 0, 0]⟩, ⟨![false, true, false], ![0, 4, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 3], ![0, 0, 3], ![0, 0, 3]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of five rounds whose placements start at `START`, reach `![0, 3, 1]`, and return to the placement after the prefix, `![0, 3, 3]`. -/
def lasso2 : Lasso := ⟨1, 5, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 3, 3], ![0, 3, 3], ![0, 1, 3], ![0, 3, 3], ![0, 3, 1], ![0, 3, 3]]⟩

/-- An explicit lasso with the same prefix, cycle length and placements as `lasso2`, but with different frames in the cycle rounds (in particular frame `3` where `lasso2` uses frame `2` for robot `1`). -/
def lasso3 : Lasso := ⟨1, 5, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 3, 3], ![0, 3, 3], ![0, 1, 3], ![0, 3, 3], ![0, 3, 1], ![0, 3, 3]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of three rounds. The prefix takes `START` to `![0, 0, 1]` (robot `1` steps to node `0`, then robot `2` steps to node `1`); every cycle round activates exactly one robot, with frame `7`, and the placement stays `![0, 0, 1]`. -/
def lasso4 : Lasso := ⟨2, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of four rounds. The prefix is the same as in `lasso4`, taking `START` to `![0, 0, 1]`. The cycle first keeps the placement `![0, 0, 1]` for two rounds (robots `0` and `1`, frame `7`), then moves robot `2` with frame `7` to `![0, 0, 3]`, and finally moves robot `2` with frame `4` back to `![0, 0, 1]`. -/
def lasso5 : Lasso := ⟨2, 4, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![false, false, true], ![0, 0, 4]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 3], ![0, 0, 1]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of three rounds. The prefix takes `START` to `![0, 0, 3]`, then to `![0, 0, 1]`, and finally to `![0, 0, 0]` (robot `2` moving with frame `7` in the last prefix round). Every cycle round activates exactly one robot, with frame `6`, and the placement stays `![0, 0, 0]`. -/
def lasso6 : Lasso := ⟨3, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, false, false], ![6, 0, 0]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 6]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of seven rounds. The prefix takes `START` through `![0, 0, 3]`, `![0, 0, 1]`, `![0, 0, 0]` and `![1, 1, 1]` to `![1, 3, 0]`. The cycle visits `![0, 3, 0]`, `![0, 1, 0]`, `![0, 0, 0]` and `![1, 1, 1]` and ends the cycle back at `![1, 3, 0]`; it includes rounds activating all three robots together and rounds activating only robots `1` and `2`. -/
def lasso7 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![6, 6, 6]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 4, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![true, true, true], ![6, 6, 6]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 3, 0], ![0, 3, 0], ![0, 1, 0], ![0, 0, 0], ![1, 1, 1], ![1, 3, 0], ![1, 3, 0], ![1, 3, 0]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of seven rounds, like `lasso7` but with the all-robot cycle round using frame `7` and with a different post-prefix placement. The prefix takes `START` through `![0, 0, 3]`, `![0, 0, 1]`, `![0, 0, 0]` and `![1, 1, 1]` to `![1, 0, 3]`. The cycle visits `![0, 0, 3]`, `![0, 0, 1]`, `![0, 0, 0]` and `![1, 1, 1]` and ends the cycle back at `![1, 0, 3]`. -/
def lasso8 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![1, 0, 3], ![1, 0, 3]]⟩

/-- An explicit lasso with a four-round prefix and a long cycle of twenty rounds. The prefix takes `START` through `![0, 0, 3]` and `![0, 0, 2]` to `![1, 1, 2]` (robots `0` and `1` active together, frame `6`), and then to `![1, 1, 3]`. The twenty-round cycle returns to `![1, 1, 3]` and includes rounds activating two robots together as well as rounds activating a single robot. -/
def lasso9 : Lasso := ⟨4, 20, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, true, false], ![6, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, true, false], ![6, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, true], ![0, 3, 3]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 6]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩, ⟨![true, true, false], ![4, 4, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![true, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 2], ![1, 1, 2], ![1, 1, 3], ![0, 1, 3], ![0, 0, 3], ![0, 0, 2], ![1, 1, 2], ![1, 1, 3], ![1, 0, 3], ![0, 0, 3], ![0, 0, 1], ![2, 0, 1], ![2, 1, 1], ![3, 1, 1], ![3, 0, 0], ![2, 0, 0], ![2, 0, 1], ![2, 2, 1], ![2, 2, 0], ![3, 3, 0], ![3, 3, 2], ![1, 1, 2], ![1, 1, 3]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of six rounds. The prefix takes `START` to `![0, 0, 3]`, then to `![0, 0, 1]`, and finally to `![0, 1, 1]` (robot `1` with frame `7`). The cycle visits `![0, 0, 1]`, `![0, 1, 1]`, `![0, 1, 0]` and `![1, 1, 0]` before returning to `![0, 1, 1]`; every cycle round activates exactly one robot. -/
def lasso10 : Lasso := ⟨3, 6, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 1, 1], ![0, 0, 1], ![0, 1, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and cycle rounds as `lasso4`, differing only in the second prefix round: robot `2` uses frame `5` instead of frame `4`. -/
def lasso11 : Lasso := ⟨2, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and rounds as `lasso5`, except that the two robot-`2` rounds that use frame `4` there (the second prefix round and the last cycle round) use frame `5`. -/
def lasso12 : Lasso := ⟨2, 4, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 3], ![0, 0, 1]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and cycle rounds as `lasso6`, differing only in the second prefix round: robot `2` uses frame `5` instead of frame `4`. -/
def lasso13 : Lasso := ⟨3, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, false, false], ![6, 0, 0]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 6]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and rounds as `lasso7`, except that the two rounds that use frame `4` there use frame `5`: robot `2` in the second prefix round and robot `1` in the second cycle round. -/
def lasso14 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![6, 6, 6]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![true, true, true], ![6, 6, 6]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 3, 0], ![0, 3, 0], ![0, 1, 0], ![0, 0, 0], ![1, 1, 1], ![1, 3, 0], ![1, 3, 0], ![1, 3, 0]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and rounds as `lasso8`, except that the two robot-`2` rounds that use frame `4` there (the second prefix round and the second cycle round) use frame `5`. -/
def lasso15 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![1, 0, 3], ![1, 0, 3]]⟩

/-- An explicit lasso with a four-round prefix and a cycle of sixteen rounds. The prefix takes `START` through `![0, 0, 3]` and `![0, 0, 2]` to `![1, 1, 2]`, then to `![1, 1, 0]`. The cycle visits `![3, 1, 0]`, `![3, 3, 0]`, `![3, 3, 2]`, `![1, 3, 0]`, `![0, 3, 0]`, `![0, 1, 0]`, `![2, 1, 0]`, `![2, 1, 1]`, `![0, 1, 1]` and `![0, 1, 3]` before returning to `![1, 1, 0]`; it includes rounds activating robots `0` and `1` together as well as rounds activating a single robot. -/
def lasso16 : Lasso := ⟨4, 16, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, true, false], ![6, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩, ⟨![true, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 6]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, true, false], ![6, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 2], ![1, 1, 2], ![1, 1, 0], ![3, 1, 0], ![3, 3, 0], ![3, 3, 2], ![1, 1, 2], ![1, 1, 0], ![1, 3, 0], ![0, 3, 0], ![0, 1, 0], ![2, 1, 0], ![2, 1, 1], ![0, 1, 1], ![0, 1, 3], ![0, 0, 3], ![0, 0, 2], ![1, 1, 2], ![1, 1, 0]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of six rounds. The prefix takes `START` through `![0, 0, 3]` and `![0, 0, 1]` to `![0, 1, 1]`. The cycle visits `![0, 0, 1]`, `![0, 1, 0]`, `![1, 1, 0]` and back to `![0, 1, 0]` before returning to `![0, 1, 1]`; every cycle round activates exactly one robot. -/
def lasso17 : Lasso := ⟨3, 6, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, true, false], ![0, 7, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 1, 1], ![0, 0, 1], ![0, 1, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of three rounds. The prefix takes `START` to `![0, 3, 3]` (robot `1`, frame `3`); the placement then stays `![0, 3, 3]` through every cycle round, each activating exactly one robot with frame `2`. -/
def lasso18 : Lasso := ⟨1, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩],
  [![0, 1, 3], ![0, 3, 3], ![0, 3, 3], ![0, 3, 3], ![0, 3, 3]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of five rounds. The prefix takes `START` to `![0, 0, 3]` (robot `1`, frame `5`). The cycle visits `![1, 0, 3]` and `![0, 1, 3]` and returns to `![0, 0, 3]`; its rounds activate robots `0`, `0`, `1`, `1` and `2` in turn, with frames `4`, `5`, `4`, `5` and `4` respectively. -/
def lasso19 : Lasso := ⟨1, 5, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![4, 0, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, true, false], ![0, 4, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩],
  [![0, 1, 3], ![0, 0, 3], ![1, 0, 3], ![0, 0, 3], ![0, 1, 3], ![0, 0, 3], ![0, 0, 3]]⟩

/-- An explicit lasso with the same prefix, cycle length, placements and active robots as `lasso19`, but with the first four cycle rounds using frame `5` (where `lasso19` uses `4`, `5`, `4`, `5`); only the last cycle round, robot `2`, still uses frame `4`. -/
def lasso20 : Lasso := ⟨1, 5, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩],
  [![0, 1, 3], ![0, 0, 3], ![1, 0, 3], ![0, 0, 3], ![0, 1, 3], ![0, 0, 3], ![0, 0, 3]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of three rounds. The prefix takes `START` to `![0, 3, 3]` (robot `1`, frame `3`), then to `![1, 3, 3]` (robot `0`, frame `2`). The placement then stays `![1, 3, 3]` through every cycle round, each activating exactly one robot. -/
def lasso21 : Lasso := ⟨2, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3]]⟩

/-- An explicit lasso with the same two-round prefix and placements as `lasso21`, but a cycle of four rounds: the first two cycle rounds move robot `0` between `![1, 3, 3]` and `![0, 3, 3]`, and the placement then stays `![1, 3, 3]` for the last two cycle rounds. -/
def lasso22 : Lasso := ⟨2, 4, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of three rounds. The prefix takes `START` through `![0, 3, 3]` and `![1, 3, 3]` to `![3, 3, 3]` (robot `0`, frame `1`). The placement then stays `![3, 3, 3]` through every cycle round, each activating exactly one robot with frame `0`. -/
def lasso23 : Lasso := ⟨3, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, false, false], ![0, 0, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![3, 3, 3], ![3, 3, 3], ![3, 3, 3], ![3, 3, 3]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of seven rounds. The prefix takes `START` through `![0, 3, 3]`, `![1, 3, 3]` and `![3, 3, 3]` to `![1, 1, 1]` (all three robots, frame `0`), then to `![1, 3, 0]`. The cycle visits `![3, 3, 0]`, `![3, 3, 1]`, `![3, 3, 3]`, `![1, 1, 1]` and `![1, 3, 0]`, and ends back at `![1, 3, 0]`; it includes rounds activating all three robots and rounds activating robots `1` and `2` together. -/
def lasso24 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, true, true], ![0, 0, 0]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, true, true], ![0, 0, 0]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![3, 3, 3], ![1, 1, 1], ![1, 3, 0], ![3, 3, 0], ![3, 3, 1], ![3, 3, 3], ![1, 1, 1], ![1, 3, 0], ![1, 3, 0], ![1, 3, 0]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of eleven rounds. The prefix takes `START` to `![0, 0, 3]` (robot `1`, frame `5`). The cycle visits `![0, 0, 1]`, `![0, 0, 0]`, `![1, 1, 1]`, `![1, 0, 3]`, `![3, 0, 3]`, `![3, 1, 3]`, `![3, 3, 3]` and `![1, 0, 3]` before returning to `![0, 0, 3]`; it includes rounds activating all three robots and rounds activating robots `1` and `2` together. -/
def lasso25 : Lasso := ⟨1, 11, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![true, true, true], ![1, 1, 1]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![3, 0, 3], ![3, 1, 3], ![3, 3, 3], ![1, 1, 1], ![1, 0, 3], ![1, 0, 3], ![0, 0, 3]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of fifteen rounds. The prefix takes `START` through `![0, 3, 3]`, `![2, 3, 3]`, `![2, 1, 3]` and `![2, 1, 2]` to `![2, 3, 2]`. The cycle visits `![0, 3, 2]`, `![0, 3, 0]`, `![0, 1, 0]`, `![2, 1, 2]`, `![2, 3, 0]`, `![3, 3, 0]`, `![3, 3, 2]`, `![1, 1, 2]`, `![1, 1, 3]`, `![1, 0, 3]`, `![3, 0, 3]`, `![3, 1, 3]` and `![2, 1, 2]` before returning to `![2, 3, 2]`; it includes rounds activating robots `0` and `2` together and robots `0` and `1` together. -/
def lasso26 : Lasso := ⟨5, 15, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, true, false], ![0, 4, 0]⟩, ⟨![true, false, true], ![7, 0, 7]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![true, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![true, false, true], ![1, 0, 1]⟩, ⟨![false, true, false], ![0, 6, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![2, 3, 3], ![2, 1, 3], ![2, 1, 2], ![2, 3, 2], ![0, 3, 2], ![0, 3, 0], ![0, 1, 0], ![2, 1, 2], ![2, 3, 2], ![2, 3, 0], ![3, 3, 0], ![3, 3, 2], ![1, 1, 2], ![1, 1, 3], ![1, 0, 3], ![3, 0, 3], ![3, 1, 3], ![2, 1, 2], ![2, 3, 2]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of eight rounds. The prefix takes `START` through `![0, 3, 3]` and `![1, 3, 3]` to `![1, 3, 1]`. The cycle visits `![3, 3, 1]`, `![1, 3, 3]`, `![3, 1, 1]` and `![3, 3, 1]` before returning to `![1, 3, 1]`; every cycle round activates exactly one robot. -/
def lasso27 : Lasso := ⟨3, 8, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 1], ![3, 3, 1], ![1, 3, 1], ![1, 3, 3], ![1, 3, 1], ![3, 3, 1], ![3, 1, 1], ![3, 3, 1], ![1, 3, 1]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of three rounds. The prefix takes `START` to `![0, 3, 3]` (robot `1`, frame `3`), then to `![1, 3, 3]` (robot `0`, frame `3`). The placement then stays `![1, 3, 3]` through every cycle round, each activating exactly one robot with frame `1`. -/
def lasso28 : Lasso := ⟨2, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of four rounds. The prefix is as in `lasso28`, taking `START` through `![0, 3, 3]` to `![1, 3, 3]`. The cycle first moves robot `0` with frame `1` to `![0, 3, 3]`, then with frame `3` back to `![1, 3, 3]`, and the placement then stays `![1, 3, 3]` for the remaining two cycle rounds (robots `1` and `2`, frame `1`). -/
def lasso29 : Lasso := ⟨2, 4, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 3], ![1, 3, 3]]⟩

/-- An explicit lasso with a three-round prefix and a cycle of three rounds. The prefix takes `START` through `![0, 3, 3]` (robot `1`, frame `3`) and `![1, 3, 3]` (robot `0`, frame `3`) to `![3, 3, 3]` (robot `0`, frame `1`). The placement then stays `![3, 3, 3]` through every cycle round, each activating exactly one robot with frame `0`. -/
def lasso30 : Lasso := ⟨3, 3, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, false, false], ![0, 0, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![3, 3, 3], ![3, 3, 3], ![3, 3, 3], ![3, 3, 3]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of seven rounds, with the same prefix and cycle lengths and placements as `lasso24`, but with frame `3` where `lasso24` uses frame `2`: robot `0` in the second prefix round and robot `2` in the second cycle round. The prefix takes `START` through `![0, 3, 3]`, `![1, 3, 3]` and `![3, 3, 3]` to `![1, 1, 1]` (all three robots, frame `0`), then to `![1, 3, 0]`; the cycle visits `![3, 3, 0]`, `![3, 3, 1]`, `![3, 3, 3]`, `![1, 1, 1]` and `![1, 3, 0]`, and ends back at `![1, 3, 0]`. -/
def lasso31 : Lasso := ⟨5, 7, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![true, true, true], ![0, 0, 0]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, true, true], ![0, 0, 0]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![3, 3, 3], ![1, 1, 1], ![1, 3, 0], ![3, 3, 0], ![3, 3, 1], ![3, 3, 3], ![1, 1, 1], ![1, 3, 0], ![1, 3, 0], ![1, 3, 0]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of eleven rounds. The prefix takes `START` to `![0, 0, 3]` (robot `1`, frame `5`). The cycle visits `![0, 0, 1]`, `![0, 0, 0]`, `![1, 1, 1]`, `![1, 0, 3]`, `![3, 0, 3]`, `![3, 1, 3]`, `![3, 3, 3]` and `![1, 1, 1]` again, then `![1, 0, 3]` again, before returning to `![0, 0, 3]`; it includes rounds activating all three robots and rounds activating robots `1` and `2` together. -/
def lasso32 : Lasso := ⟨1, 11, [⟨![false, true, false], ![0, 5, 0]⟩, ⟨![false, false, true], ![0, 0, 5]⟩, ⟨![false, false, true], ![0, 0, 7]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![true, true, true], ![1, 1, 1]⟩, ⟨![false, true, true], ![0, 5, 3]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩],
  [![0, 1, 3], ![0, 0, 3], ![0, 0, 1], ![0, 0, 0], ![1, 1, 1], ![1, 0, 3], ![3, 0, 3], ![3, 1, 3], ![3, 3, 3], ![1, 1, 1], ![1, 0, 3], ![1, 0, 3], ![0, 0, 3]]⟩

/-- An explicit lasso with a five-round prefix and a cycle of sixteen rounds. The prefix takes `START` through `![0, 3, 3]`, `![2, 3, 3]`, `![2, 1, 3]`, `![2, 1, 2]` and `![2, 0, 2]`. The sixteen-round cycle visits, in order, `![3, 0, 2]`, `![3, 0, 3]`, `![3, 1, 3]`, `![2, 1, 2]`, `![2, 0, 2]`, `![2, 0, 3]`, `![3, 0, 3]` again, `![3, 2, 3]`, `![1, 2, 3]`, `![1, 2, 2]`, `![0, 2, 2]`, `![0, 3, 2]`, `![0, 3, 0]`, `![0, 1, 0]`, `![2, 1, 2]` again, and returns to `![2, 0, 2]`; it includes rounds activating robots `0` and `2` together as well as rounds activating a single robot. -/
def lasso33 : Lasso := ⟨5, 16, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![true, false, false], ![4, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 2]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, true], ![1, 0, 1]⟩, ⟨![false, true, false], ![0, 6, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, false, false], ![2, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![true, false, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 0]⟩, ⟨![true, false, false], ![6, 0, 0]⟩, ⟨![false, true, false], ![0, 4, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![false, true, false], ![0, 5, 0]⟩, ⟨![true, false, true], ![7, 0, 7]⟩, ⟨![false, true, false], ![0, 6, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![2, 3, 3], ![2, 1, 3], ![2, 1, 2], ![2, 0, 2], ![3, 0, 2], ![3, 0, 3], ![3, 1, 3], ![2, 1, 2], ![2, 0, 2], ![2, 0, 3], ![3, 0, 3], ![3, 2, 3], ![1, 2, 3], ![1, 2, 2], ![0, 2, 2], ![0, 3, 2], ![0, 3, 0], ![0, 1, 0], ![2, 1, 2], ![2, 0, 2]]⟩

/-- An explicit lasso with the same prefix length, cycle length, placements and cycle rounds as `lasso27`, differing only in the second prefix round: robot `0` uses frame `3` instead of frame `2`. The prefix takes `START` through `![0, 3, 3]` to `![1, 3, 1]`; the cycle visits `![3, 3, 1]`, `![1, 3, 1]`, `![1, 3, 3]`, `![1, 3, 1]`, `![3, 3, 1]`, `![3, 1, 1]` and `![3, 3, 1]` before returning to `![1, 3, 1]`; every cycle round activates exactly one robot. -/
def lasso34 : Lasso := ⟨3, 8, [⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩, ⟨![false, false, true], ![0, 0, 1]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 1, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![true, false, false], ![1, 0, 0]⟩],
  [![0, 1, 3], ![0, 3, 3], ![1, 3, 3], ![1, 3, 1], ![3, 3, 1], ![1, 3, 1], ![1, 3, 3], ![1, 3, 1], ![3, 3, 1], ![3, 1, 1], ![3, 3, 1], ![1, 3, 1]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of six rounds. The prefix takes `START` to `![2, 1, 3]` (robot `0`, frame `3`), then to `![2, 0, 3]` (robot `1`, frame `0`). The cycle visits `![2, 1, 3]`, `![2, 0, 3]`, `![2, 0, 1]`, `![3, 0, 1]` and `![2, 0, 1]` before returning to `![2, 0, 3]`; every cycle round activates exactly one robot. -/
def lasso35 : Lasso := ⟨2, 6, [⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, true, false], ![0, 2, 0]⟩, ⟨![false, true, false], ![0, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 4]⟩, ⟨![true, false, false], ![7, 0, 0]⟩, ⟨![true, false, false], ![5, 0, 0]⟩, ⟨![false, false, true], ![0, 0, 6]⟩],
  [![0, 1, 3], ![2, 1, 3], ![2, 0, 3], ![2, 1, 3], ![2, 0, 3], ![2, 0, 1], ![3, 0, 1], ![2, 0, 1], ![2, 0, 3]]⟩

/-- An explicit lasso with a one-round prefix and a cycle of three rounds. The prefix takes `START` to `![1, 1, 1]` (robots `0` and `2`, frames `3` and `5`). The placement then stays `![1, 1, 1]` through every cycle round, each activating exactly one robot with frame `3`. -/
def lasso36 : Lasso := ⟨1, 3, [⟨![true, false, true], ![3, 0, 5]⟩, ⟨![true, false, false], ![3, 0, 0]⟩, ⟨![false, true, false], ![0, 3, 0]⟩, ⟨![false, false, true], ![0, 0, 3]⟩],
  [![0, 1, 3], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]⟩

/-- An explicit lasso with a two-round prefix and a cycle of two rounds. The prefix takes `START` to `![1, 1, 1]` (robots `0` and `2`, frames `3` and `5`), then to `![3, 3, 3]` (all three robots, frame `5`). The cycle moves all three robots with frame `0` to `![1, 1, 1]`, then with frame `5` back to `![3, 3, 3]`. -/
def lasso37 : Lasso := ⟨2, 2, [⟨![true, false, true], ![3, 0, 5]⟩, ⟨![true, true, true], ![5, 5, 5]⟩, ⟨![true, true, true], ![0, 0, 0]⟩, ⟨![true, true, true], ![5, 5, 5]⟩],
  [![0, 1, 3], ![1, 1, 1], ![3, 3, 3], ![1, 1, 1], ![3, 3, 3]]⟩

/-- An explicit lasso with the same two-round prefix, cycle length and cycle rounds as `lasso37`, except that the first cycle round uses frame `7` instead of frame `0`. The prefix takes `START` to `![1, 1, 1]` (robots `0` and `2`, frames `3` and `5`), then to `![0, 0, 0]` (all three robots, frame `5`); the cycle moves all three robots with frame `7` to `![1, 1, 1]`, then with frame `5` back to `![0, 0, 0]`. -/
def lasso38 : Lasso := ⟨2, 2, [⟨![true, false, true], ![3, 0, 5]⟩, ⟨![true, true, true], ![5, 5, 5]⟩, ⟨![true, true, true], ![7, 7, 7]⟩, ⟨![true, true, true], ![5, 5, 5]⟩],
  [![0, 1, 3], ![1, 1, 1], ![0, 0, 0], ![1, 1, 1], ![0, 0, 0]]⟩


/-! ## The lasso as a function of time -/

/-- The position in the lasso of round `t`. -/
def idx (L : Lasso) (t : ℕ) : ℕ := if t < L.pre then t else L.pre + (t - L.pre) % L.len

/-- The round `t` of the lasso. -/
def rnd (L : Lasso) (t : ℕ) : Rnd := L.rnds.getD (idx L t) dRnd

/-- The placement at time `t` of the lasso. -/
def lpos (L : Lasso) (t : ℕ) : Fin 3 → Fin 4 := L.poss.getD (idx L t) START

/-- The position `idx L t` of round `t` is always within the stored rounds of `L`: it is `< L.pre + L.len`. The hypothesis `h : 1 ≤ L.len` makes the modulus `L.len` in `idx` positive, so when `t ≥ L.pre` the offset `(t - L.pre) % L.len` is `< L.len`; when `t < L.pre`, `idx L t = t < L.pre + L.len` directly. -/
theorem idx_lt (L : Lasso) (h : 1 ≤ L.len) (t : ℕ) : idx L t < L.pre + L.len := by
  unfold idx
  split_ifs
  · omega
  · have := Nat.mod_lt (t - L.pre) (show 0 < L.len by omega)
    omega

theorem mod_succ_cases (m n : ℕ) (hn : 1 ≤ n) :
    ((m + 1) % n = m % n + 1) ∨ (m % n + 1 = n ∧ (m + 1) % n = 0) := by
  have hm := Nat.div_add_mod m n
  have hlt := Nat.mod_lt m (show 0 < n by omega)
  by_cases hc : m % n + 1 < n
  · left
    have : m + 1 = n * (m / n) + (m % n + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · right
    refine ⟨by omega, ?_⟩
    have : m + 1 = n * (m / n + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.mul_mod_right]

theorem lpos_succ (L : Lasso) (h1 : 1 ≤ L.len)
    (hw : L.poss.getD (L.pre + L.len) START = L.poss.getD L.pre START) (t : ℕ) :
    lpos L (t + 1) = L.poss.getD (idx L t + 1) START := by
  unfold lpos idx
  by_cases ht : t + 1 < L.pre
  · rw [ite_eq_left ht, ite_eq_left (by omega)]
  · by_cases ht' : t < L.pre
    · have : t + 1 = L.pre := by omega
      rw [ite_eq_right ht, ite_eq_left ht', this, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
    · rw [ite_eq_right ht, ite_eq_right ht']
      have hs : t + 1 - L.pre = (t - L.pre) + 1 := by omega
      rw [hs]
      rcases mod_succ_cases (t - L.pre) L.len h1 with h | ⟨h, h'⟩
      · rw [h, Nat.add_assoc]
      · rw [h', Nat.add_zero, Nat.add_assoc, h, hw]

theorem idx_cycle (L : Lasso) (_h1 : 1 ≤ L.len) (T j : ℕ) (hj : j < L.len) :
    idx L (L.pre + L.len * T + j) = L.pre + j := by
  unfold idx
  rw [ite_eq_right (by omega)]
  have : L.pre + L.len * T + j - L.pre = L.len * T + j := by omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-! ## The check, unfolded -/

theorem robotOK_act {b : Fin 7 → Option (Fin 3)} {r : Rnd} {p q : Fin 3 → Fin 4} {i : Fin 3}
    (h : robotOK b r p q i = true) (ha : r.act i = true) :
    ∃ k v, classOf (r.frm i) p i = some k ∧ b k = some v ∧ q i = amove (r.frm i) p i v := by
  unfold robotOK at h
  rw [ite_eq_left ha] at h
  split at h
  · rename_i k hk
    split at h
    · rename_i v hv
      exact ⟨k, v, hk, hv, of_decide_eq_true h⟩
    · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem robotOK_idle {b : Fin 7 → Option (Fin 3)} {r : Rnd} {p q : Fin 3 → Fin 4} {i : Fin 3}
    (h : robotOK b r p q i = true) (ha : ¬ r.act i = true) : q i = p i := by
  unfold robotOK at h
  rw [ite_eq_right ha] at h
  exact of_decide_eq_true h

/-! ## The view of a robot depends only on the key -/

/-- The configuration of positions and lights of a placement. -/
def cfg (p : Fin 3 → Fin 4) : Fin 3 → (Fin 2 × Fin 2) × Fin 1 := fun j => (nd (p j), 0)

/-- The **canonical view** of the class `k`. -/
def canonView (k : Fin 7) : HopView (Fin 2 × Fin 2) (Fin 1) :=
  hopView (gridGraph 2 2) (gridDist_isHopDistance 2 2) (fullRange 2 2) (fun _ : Fin 3 => fr 0)
    (cfg (crep k)) 0

theorem nd_inv_iff : ∀ (s : Fin 8) (u y : Fin 4), nd u = nd (frInv s y) ↔ frTbl s u = y := by
  decide

theorem hv_ext {V C : Type*} {v w : HopView V C} (h1 : v.visible = w.visible)
    (h2 : v.colours = w.colours) (h3 : v.origin = w.origin) : v = w := by
  cases v; cases w
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem ms_eq {m m' : Multiset (Fin 1)} (h : m.card = m'.card) : m = m' := by
  rw [Multiset.eq_replicate_of_mem (s := m) (a := (0 : Fin 1)) (fun b _ => Subsingleton.elim b 0),
    Multiset.eq_replicate_of_mem (s := m') (a := (0 : Fin 1)) (fun b _ => Subsingleton.elim b 0), h]

theorem coloursAt_card (s : Fin 8) (q : Fin 3 → Fin 4) (x : Fin 2 × Fin 2) :
    (coloursAt (cfg q) ((fr s).invFun x)).card = acount s q (ix x) := by
  unfold coloursAt acount
  rw [Multiset.card_map]
  have := Finset.filter_congr (s := (Finset.univ : Finset (Fin 3)))
    (p := fun j => nd (q j) = nd (frInv s (ix x))) (q := fun j => frTbl s (q j) = ix x)
    (fun j _ => nd_inv_iff s (q j) (ix x))
  rw [← this]
  rfl

theorem look_key {t t' : Fin 8} {p p' : Fin 3 → Fin 4} {i i' : Fin 3}
    (h : akey t p i = akey t' p' i') :
    hopView (gridGraph 2 2) (gridDist_isHopDistance 2 2) (fullRange 2 2) (fun _ => fr t) (cfg p) i =
    hopView (gridGraph 2 2) (gridDist_isHopDistance 2 2) (fullRange 2 2) (fun _ => fr t')
      (cfg p') i' := by
  have hcnt : ∀ y, acount t p y = acount t' p' y := by
    simp only [akey, Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨⟨h0, h1, h2, h3, -⟩, -⟩ := h
    intro y
    fin_cases y
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have ho : frTbl t (p i) = frTbl t' (p' i') := congrArg Prod.snd h
  apply hv_ext
  · ext x
    exact iff_of_true (fullView_visible _ _ _ _) (fullView_visible _ _ _ _)
  · funext x
    rw [fullView_colours, fullView_colours]
    apply ms_eq
    rw [coloursAt_card, coloursAt_card, hcnt]
  · show nd (frTbl t (ix (nd (p i)))) = nd (frTbl t' (ix (nd (p' i'))))
    rw [ix_nd, ix_nd, ho]

/-! ## The move of a robot that sees a canonical view -/

/-- The **normalised behaviour** of a *Compute* on the seven canonical views. -/
def betaC (compute : ∀ a b : ℕ, Fin 1 → HopView (Fin a × Fin b) (Fin 1) →
    Fin 1 × Fin 1 × RobotAct (Fin a × Fin b)) (k : Fin 7) : Fin 3 :=
  normAct (ckey k).2 (compute 2 2 0 (canonView k)).2.2

theorem move_formula : ∀ (t : Fin 8) (u : Fin 4) (x : Fin 2 × Fin 2),
    (if (gridGraph 2 2).Adj (nd u) (nd (frInv t (ix x))) then nd (frInv t (ix x)) else nd u) =
      nd (frInv t (nbr (frTbl t u) (normAct (frTbl t u) (.step x)))) := by
  decide

theorem stay_formula : ∀ (t : Fin 8) (u : Fin 4), u = frInv t (nbr (frTbl t u) 0) := by decide

/-- The system of three robots on the `(2,2)`-grid with the full view. -/
abbrev Sys2 := gridSystem 2 2 (fullRange 2 2) (Fin 1) 3

/-- **The core lemma**: a robot whose view through the frame `t` is in the class `k` moves as
the normalised behaviour of class `k` says. -/
theorem core (compute : ∀ a b : ℕ, Fin 1 → HopView (Fin a × Fin b) (Fin 1) →
    Fin 1 × Fin 1 × RobotAct (Fin a × Fin b)) (t : Fin 8) (p : Fin 3 → Fin 4) (i : Fin 3)
    (k : Fin 7) (hk : classOf t p i = some k) :
    Sys2.move (fun _ => fr t) (cfg p) i
      (compute 2 2 0 (Sys2.look (fun _ => fr t) (cfg p) i)).2.2 =
      nd (amove t p i (betaC compute k)) := by
  have hkey : akey t p i = akey 0 (crep k) 0 := (classOf_key hk).symm.trans (crep_key k).symm
  have hlook : Sys2.look (fun _ => fr t) (cfg p) i = canonView k := look_key hkey
  have ho : frTbl t (p i) = (ckey k).2 := by rw [classOf_key hk]; rfl
  rw [hlook]
  unfold betaC amove
  rw [← ho]
  generalize (compute 2 2 0 (canonView k)).2.2 = a
  cases a with
  | stay =>
    show nd (p i) = nd (frInv t (nbr (frTbl t (p i)) 0))
    rw [← stay_formula]
  | step x =>
    show (if (gridGraph 2 2).Adj (nd (p i)) (nd (frInv t (ix x))) then nd (frInv t (ix x))
      else nd (p i)) = _
    exact move_formula t (p i) x

/-! ## A checked lasso is a failing execution of the generated model -/

/-- The `(2,2)`-grid with the adversary's placement `START`. -/
def twoWorld : GridRobotInstance :=
  gridWith 2 2 (by norm_num) (by norm_num) 3 (fun i => nd (START i))

theorem nd_inj {u v : Fin 4} (h : nd u = nd v) : u = v := by
  rw [← ix_nd u, ← ix_nd v, h]

/-- **Soundness of the check**: if a lasso checks against a partial behaviour that the program
follows on the canonical views, then the program does not solve the `(2,2)`-grid from `START`. -/
theorem sound (P : GridRobotProgram 1 1) (hr : P.robots = 3) (b : Fin 7 → Option (Fin 3))
    (L : Lasso) (hc : check b L = true) (hcons : ∀ k v, b k = some v → betaC P.compute k = v) :
    ¬ Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.task Models.parts_grid
      ⟨1, 1, P⟩ twoWorld := by
  rcases P with ⟨robots, initPos, init, initLight, compute, stopped, sws⟩
  dsimp only at hr hcons
  subst hr
  intro hsol
  -- the facts of the check
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.mem_finRange, true_and, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hlen, -⟩, h0⟩, hw⟩, hsteps⟩, hfairL⟩, hfail⟩ := hc
  have hok : ∀ t i, robotOK b (rnd L t) (lpos L t) (lpos L (t + 1)) i = true := by
    intro t i
    rw [lpos_succ L hlen hw]
    exact hsteps (idx L t) (idx_lt L hlen t) i trivial
  -- the execution
  let Pr : GridRobotProgram 1 1 := ⟨3, initPos, init, initLight, compute, stopped, sws⟩
  let Alg := Pr.toAlgorithm 2 2 (fullRange 2 2)
  let σ : MobilityMatters.Schedule.RoundSchedule (Fin 3) := fun t => {i | (rnd L t).act i = true}
  let adv : ℕ → Sys2.Adv := fun t i => fr ((rnd L t).frm i)
  let e : Execution Sys2 Alg :=
    runFrom (initialConfiguration Sys2 Alg (fun i => nd (START i))) σ adv
  have hpos : ∀ t i, (e.conf t i).1.1 = nd (lpos L t i) := by
    intro t
    induction t with
    | zero =>
      intro i
      show nd (START i) = nd (L.poss.getD (idx L 0) START i)
      have : idx L 0 = 0 := by
        unfold idx
        split_ifs with hp
        · rfl
        · have hp0 : L.pre = 0 := by omega
          simp [hp0]
      rw [this, h0]
    | succ t ih =>
      intro i
      have hcfg : (fun j => (e.conf t j).1) = cfg (lpos L t) :=
        funext fun j => Prod.ext (ih j) (Subsingleton.elim (α := Fin 1) _ _)
      have hs : (e.conf t i).2 = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [e.step_eq t]
      by_cases ha : (rnd L t).act i = true
      · have hi : i ∈ e.sched t := ha
        obtain ⟨k, v, hk, hbv, hq⟩ := robotOK_act (hok t i) ha
        rw [step_active_position Sys2 Alg (e.sched t) (e.adv t) (e.conf t) hi, hcfg, hs, hq,
          ← hcons k v hbv]
        exact core compute ((rnd L t).frm i) (lpos L t) i k hk
      · have hi : i ∉ e.sched t := ha
        rw [step_inactive Sys2 Alg (e.sched t) (e.adv t) (e.conf t) hi, ih i,
          robotOK_idle (hok t i) ha]
  -- fairness
  have hfair : σ.Fair := by
    intro i t
    obtain ⟨j, hj, hact⟩ := hfairL i trivial
    refine ⟨L.pre + L.len * t + j, ?_, ?_⟩
    · nlinarith
    · show (L.rnds.getD (idx L (L.pre + L.len * t + j)) dRnd).act i = true
      rw [idx_cycle L hlen t j hj]
      exact hact
  -- the goal holds on this execution
  have hgoal := hsol e.toRelaxed
    (by
      show e.conf 0 = initialConfiguration _ _ (extendStart 3 (fun i => nd (START i)) _ 3)
      rw [extendStart_self]
      rfl)
    ⟨fun _ _ h => False.elim h, trivial, e.noFaults, trivial, trivial, trivial⟩
    (holdsRun_async_of_fair e hfair)
  obtain ⟨hexp, T, hT⟩ := hgoal
  rcases hfail with ⟨v, hv⟩ | ⟨j, hj, hne⟩
  · obtain ⟨t, r, hr⟩ := hexp (nd v)
    have h1 : nd (lpos L t r) = nd v := (hpos t r).symm.trans hr
    exact hv (idx L t) (by have := idx_lt L hlen t; omega) r trivial (nd_inj h1)
  · have hT1 : e.conf (L.pre + L.len * T + j) = e.conf T :=
      hT (L.pre + L.len * T + j) (by nlinarith)
    have hT2 : e.conf (L.pre + L.len * T + j + 1) = e.conf T :=
      hT (L.pre + L.len * T + j + 1) (by nlinarith)
    apply hne
    funext i
    have e1 := hpos (L.pre + L.len * T + j) i
    have e2 := hpos (L.pre + L.len * T + j + 1) i
    rw [hT1] at e1
    rw [hT2, e1, lpos_succ L hlen hw, idx_cycle L hlen T j hj] at e2
    unfold lpos at e2
    rw [idx_cycle L hlen T j hj] at e2
    exact (nd_inj e2).symm

/-! ## The case tree on the behaviour -/

theorem fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> simp

/-- Closes the consistency side goal of a leaf of the case tree. -/
macro "gtwo_consistent" : tactic =>
  `(tactic| (intro k v hkv; fin_cases k <;> simp at hkv <;> (try subst hkv) <;> assumption))

/-- **Every three-robot oblivious program fails on the `(2,2)`-grid** from the start `START`. -/
theorem program_fails (P : GridRobotProgram 1 1) (hr : P.robots = 3) :
    ¬ Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.task Models.parts_grid
      ⟨1, 1, P⟩ twoWorld := by
  have leaf_ok : ∀ (b : Fin 7 → Option (Fin 3)) (L : Lasso), check b L = true →
      (∀ k v, b k = some v → betaC P.compute k = v) →
      ¬ Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.task Models.parts_grid
      ⟨1, 1, P⟩ twoWorld :=
    fun b L hc hcons => sound P hr b L hc hcons
  generalize betaC P.compute = β at leaf_ok
  rcases fin3_cases (β 3) with h3 | h3 | h3
  · rcases fin3_cases (β 4) with h4 | h4 | h4
    · exact leaf_ok ![none, none, none, some 0, some 0, none, none] lasso0 (by decide +kernel) (by gtwo_consistent)
    · rcases fin3_cases (β 5) with h5 | h5 | h5
      · rcases fin3_cases (β 6) with h6 | h6 | h6
        · exact leaf_ok ![none, none, none, some 0, some 1, some 0, some 0] lasso1 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, none, some 0, some 1, some 0, some 1] lasso2 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, none, some 0, some 1, some 0, some 2] lasso3 (by decide +kernel) (by gtwo_consistent)
      · rcases fin3_cases (β 2) with h2 | h2 | h2
        · rcases fin3_cases (β 1) with h1 | h1 | h1
          · exact leaf_ok ![none, some 0, some 0, some 0, some 1, some 1, none] lasso4 (by decide +kernel) (by gtwo_consistent)
          · exact leaf_ok ![none, some 1, some 0, some 0, some 1, some 1, none] lasso5 (by decide +kernel) (by gtwo_consistent)
          · rcases fin3_cases (β 0) with h0 | h0 | h0
            · exact leaf_ok ![some 0, some 2, some 0, some 0, some 1, some 1, none] lasso6 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 1, some 2, some 0, some 0, some 1, some 1, none] lasso7 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 2, some 2, some 0, some 0, some 1, some 1, none] lasso8 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 1, some 0, some 1, some 1, none] lasso9 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 2, some 0, some 1, some 1, none] lasso10 (by decide +kernel) (by gtwo_consistent)
      · rcases fin3_cases (β 2) with h2 | h2 | h2
        · rcases fin3_cases (β 1) with h1 | h1 | h1
          · exact leaf_ok ![none, some 0, some 0, some 0, some 1, some 2, none] lasso11 (by decide +kernel) (by gtwo_consistent)
          · exact leaf_ok ![none, some 1, some 0, some 0, some 1, some 2, none] lasso12 (by decide +kernel) (by gtwo_consistent)
          · rcases fin3_cases (β 0) with h0 | h0 | h0
            · exact leaf_ok ![some 0, some 2, some 0, some 0, some 1, some 2, none] lasso13 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 1, some 2, some 0, some 0, some 1, some 2, none] lasso14 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 2, some 2, some 0, some 0, some 1, some 2, none] lasso15 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 1, some 0, some 1, some 2, none] lasso16 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 2, some 0, some 1, some 2, none] lasso17 (by decide +kernel) (by gtwo_consistent)
    · rcases fin3_cases (β 5) with h5 | h5 | h5
      · rcases fin3_cases (β 6) with h6 | h6 | h6
        · exact leaf_ok ![none, none, none, some 0, some 2, some 0, some 0] lasso18 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, none, some 0, some 2, some 0, some 1] lasso19 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, none, some 0, some 2, some 0, some 2] lasso20 (by decide +kernel) (by gtwo_consistent)
      · rcases fin3_cases (β 2) with h2 | h2 | h2
        · rcases fin3_cases (β 1) with h1 | h1 | h1
          · exact leaf_ok ![none, some 0, some 0, some 0, some 2, some 1, none] lasso21 (by decide +kernel) (by gtwo_consistent)
          · exact leaf_ok ![none, some 1, some 0, some 0, some 2, some 1, none] lasso22 (by decide +kernel) (by gtwo_consistent)
          · rcases fin3_cases (β 0) with h0 | h0 | h0
            · exact leaf_ok ![some 0, some 2, some 0, some 0, some 2, some 1, none] lasso23 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 1, some 2, some 0, some 0, some 2, some 1, none] lasso24 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 2, some 2, some 0, some 0, some 2, some 1, none] lasso25 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 1, some 0, some 2, some 1, none] lasso26 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 2, some 0, some 2, some 1, none] lasso27 (by decide +kernel) (by gtwo_consistent)
      · rcases fin3_cases (β 2) with h2 | h2 | h2
        · rcases fin3_cases (β 1) with h1 | h1 | h1
          · exact leaf_ok ![none, some 0, some 0, some 0, some 2, some 2, none] lasso28 (by decide +kernel) (by gtwo_consistent)
          · exact leaf_ok ![none, some 1, some 0, some 0, some 2, some 2, none] lasso29 (by decide +kernel) (by gtwo_consistent)
          · rcases fin3_cases (β 0) with h0 | h0 | h0
            · exact leaf_ok ![some 0, some 2, some 0, some 0, some 2, some 2, none] lasso30 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 1, some 2, some 0, some 0, some 2, some 2, none] lasso31 (by decide +kernel) (by gtwo_consistent)
            · exact leaf_ok ![some 2, some 2, some 0, some 0, some 2, some 2, none] lasso32 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 1, some 0, some 2, some 2, none] lasso33 (by decide +kernel) (by gtwo_consistent)
        · exact leaf_ok ![none, none, some 2, some 0, some 2, some 2, none] lasso34 (by decide +kernel) (by gtwo_consistent)
  · exact leaf_ok ![none, none, none, some 1, none, none, none] lasso35 (by decide +kernel) (by gtwo_consistent)
  · rcases fin3_cases (β 0) with h0 | h0 | h0
    · exact leaf_ok ![some 0, none, none, some 2, none, none, none] lasso36 (by decide +kernel) (by gtwo_consistent)
    · exact leaf_ok ![some 1, none, none, some 2, none, none, none] lasso37 (by decide +kernel) (by gtwo_consistent)
    · exact leaf_ok ![some 2, none, none, some 2, none, none, none] lasso38 (by decide +kernel) (by gtwo_consistent)

/-! ## The obligations of rows 21 and 23 -/

/-- **Theorem 2 of [Devismes2012Grid] in the generated model**: every algorithm with three
oblivious robots fails on the `(2,2)`-grid, from an admitted (tower-free) start. -/
theorem twoByTwo_fails (alg : Models.model_grid.Algo) (hk : Models.model_grid.agents alg = 3) :
    ∃ w : Models.model_grid.World, Models.model_grid.admits alg w ∧ w.a = 2 ∧ w.b = 2 ∧
      ¬ Models.model_grid.Solves alg w := by
  obtain ⟨⟨c, K, P⟩, hA⟩ := alg
  have hcK : c = 1 ∧ K = 1 := hA
  obtain ⟨rfl, rfl⟩ := hcK
  have hk' : P.robots = 3 := hk
  refine ⟨twoWorld, ?_, rfl, rfl, program_fails P hk'⟩
  rcases P with ⟨robots, initPos, init, initLight, compute, stopped, sws⟩
  dsimp only at hk'
  subst hk'
  show Function.Injective (extendStart 3 (fun i => nd (START i)) _ 3)
  rw [extendStart_self]
  decide

/-- **No algorithm with at most three robots explores every admitted grid and stops**: two
robots fail on every grid of at least three nodes (`GeneratedGrid.grid_fails`), three robots
fail on the `(2,2)`-grid (`twoByTwo_fails`). -/
theorem le_three_fails (alg : Models.model_grid.Algo) (hk : Models.model_grid.agents alg ≤ 3) :
    ∃ w : Models.model_grid.World, Models.model_grid.admits alg w ∧
      ¬ Models.model_grid.Solves alg w := by
  rcases Nat.lt_or_eq_of_le hk with h | h
  · obtain ⟨w, hw, -, -, hns⟩ := grid_fails alg (by omega) 1 3 le_rfl (by norm_num) (by norm_num)
    exact ⟨w, hw, hns⟩
  · obtain ⟨w, hw, -, -, hns⟩ := twoByTwo_fails alg h
    exact ⟨w, hw, hns⟩

/-- **A solver of every admitted grid has at least four robots** (the `(2,2)`-grid). -/
theorem solver_needs_four (alg : Models.model_grid.Algo)
    (hall : ∀ w, Models.model_grid.admits alg w → Models.model_grid.Solves alg w) :
    4 ≤ Models.model_grid.agents alg := by
  by_contra h
  obtain ⟨w, hw, hns⟩ := le_three_fails alg (by omega)
  exact hns (hall w hw)

/-- **Row 21 is false as recorded** ("three robots explore any grid", with no precondition):
over the generated model with the full view, no algorithm with at most three robots explores
every admitted grid; the `(2,2)`-grid needs four ([Devismes2012Grid], Theorem 2; the survey's
own summary of the variant says so).  This is the survey record as first generated; hub task 296
restates it on the class without the (2,2)- and (3,3)-grids (`Models.threeRobotGrid_grid`). -/
theorem result_grid_false :
    ¬ Claim Models.model_grid (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite
      Bound.finite := by
  rintro ⟨alg, hk, -, -, -, -, hall⟩
  have hk3 : Models.model_grid.agents alg ≤ 3 := hk twoWorld
  obtain ⟨w, hw, hns⟩ := le_three_fails alg hk3
  exact hns (hall w hw)

/-- **Row 23 is false as recorded**: the agent complexity of the variant is not three (its upper
half fails at the `(2,2)`-grid; the lower half is `GeneratedGrid.optimal_grid_lower_half`).  This
is the survey record as first generated; hub task 296 restates it on the class without the (2,2)-
and (3,3)-grids. -/
theorem optimal_grid_false :
    ¬ AgentComplexityIs Models.model_grid 3 := by
  rintro ⟨⟨alg, hk, -, hall⟩, -⟩
  obtain ⟨w, hw, hns⟩ := le_three_fails alg hk
  exact hns (hall w hw)

end MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo

#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.sound
#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.program_fails
#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.twoByTwo_fails
#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.solver_needs_four
#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.result_grid_false
#print axioms MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo.optimal_grid_false
