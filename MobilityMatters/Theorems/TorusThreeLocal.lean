module

public import MobilityMatters.Theorems.TorusQ4Local

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots explore every torus with `φ = 2`: the local computations

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file, used by
`TorusThreeTorus` → `TorusThreeEvery` (`a2_solves`, rows of `GeneratedTorusThree.lean`) and by
`TorusThreePhi1Local`.  Proves no row itself.  Reachable (root import).

The algorithm **A₂** of Darwich, Ulucan, Bramas, Lamani, Durand and Lafourcade (*Perpetual torus
exploration by myopic luminous robots*, TCS 2023, Section 6.2: three robots, three colours `F`,
`B`, `L`, no chirality, designed for `φ = 1`), as an algorithm of the torus model of
`Assemble/LuminousTorus.lean` (`φ = 2`): the rule reads only the four neighbours of the canonical
view, finds a frame in which they are one of the nine views of the paper's rules (Figures 8 and 9),
and moves along the image of the rule's move.  The rules were decoded and checked at `φ = 1` in
`search/torus/a2check.py`, and at `φ = 2` (this model) in `search/torus3/a2phi2.py`.

This file holds the finite computations on the plane `ℤ²` that the proof for every torus rests on:

* `cmTab`: for the 28 coloured occupancy patterns that occur, the moves (world offset, new
  colour) that the scheduler can force on the robot, under the eight frames and under the four
  rotations (`cmTab_spec`, by `decide`);
* the plane step on coloured sets of three robots (`succQ`, `stepOK`), and the cycle of the
  algorithm on the plane (`chain_ok`): the column `K` (`F`, `F`, `B` upwards), the turn `Ms`, the
  departure `Ds`, the arrival `As`, and the column again, one row lower (`K'`).
-/

namespace MobilityMatters.Theorems.TorusThreeLocal

open MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Theorems.TorusQ4Local (P inv toMove slotIdx noSwapB)

/-- A robot of the plane: its node and its colour. -/
abbrev Q := P × Fin 3

/-- The colour `F` (follower). -/
abbrev cF : Fin 3 := 0
/-- The colour `B` (the landmark). -/
abbrev cB : Fin 3 := 1
/-- The colour `L` (leader). -/
abbrev cL : Fin 3 := 2

/-! ## The rule of A₂ -/

/-- The colour of the robot on a node (at most one robot), if any. -/
def colourOf : TCell → Option (Fin 3)
  | .hidden => none
  | .node l => (List.finRange 3).find? fun j => l.getD j 0 ≠ 0

/-- The robots a view shows on the four neighbours, with their colours. -/
def visibleC (v : Fin 12 → TCell) : List Q :=
  (List.finRange 4).filterMap fun i =>
    match colourOf (v ⟨i.val, by omega⟩) with
    | some c => some (slot ⟨i.val, by omega⟩, c)
    | none => none

/-- Same set of robots. -/
def sameSetQ (a b : List Q) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- **The nine rules of A₂** (Figures 8 and 9 of the paper, in the global orientation of the
figures): own colour, the neighbours (offset and colour), the move, the new colour.
`F = 0`, `B = 1`, `L = 2`; east `(1, 0)`, north `(0, 1)`. -/
def a2Rules : List (Fin 3 × List Q × P × Fin 3) :=
  [(cF, [((0, 1), cF)], (1, 0), cL),
   (cF, [((0, 1), cB), ((0, -1), cF)], (0, -1), cL),
   (cB, [((0, -1), cF)], (0, -1), cB),
   (cL, [((1, 0), cL)], (-1, 0), cL),
   (cL, [((0, 1), cB), ((-1, 0), cL)], (-1, 0), cF),
   (cB, [((0, -1), cL)], (0, 0), cB),
   (cL, [((1, 0), cF)], (-1, 0), cL),
   (cF, [((-1, 0), cL)], (-1, 0), cF),
   (cL, [((1, 0), cF), ((0, 1), cB)], (0, -1), cF)]

/-- The move and the new colour of A₂, in the frame of the view: the first frame `h` that carries
the neighbours onto the view of a rule gives the image `h⁻¹` of the rule's move. -/
def a2Find (own : Fin 3) (vis : List Q) : Option (P × Fin 3) :=
  (allFrames.flatMap fun h => a2Rules.filterMap fun r =>
      if r.1 = own ∧ sameSetQ (vis.map fun x => (act h x.1, x.2)) r.2.1 = true then
        some (act (inv h) r.2.2.1, r.2.2.2) else none).head?

/-- **The rule of A₂** (no rule applies: stay, same colour). -/
def a2Rule (v : TView 3) : Fin 3 × TMove :=
  match a2Find v.own (visibleC v.nb) with
  | some m => (m.2, toMove m.1)
  | none => (v.own, .stay)

/-- The start: the column `F (0,0)`, `F (0,1)`, `B (0,2)` (Figure 10 of the paper). -/
def a2Start (C R : ℕ) : TConfig C R 3 3 := fun i =>
  match i.val with
  | 0 => ⟨((0 : ZMod C), (0 : ZMod R)), cF⟩
  | 1 => ⟨((0 : ZMod C), (1 : ZMod R)), cF⟩
  | _ => ⟨((0 : ZMod C), (2 : ZMod R)), cB⟩

/-- **Algorithm A₂** as an algorithm of the torus model: three robots, three colours. -/
def a2Algo : TorusAlgo where
  robots := 3
  colours := 3
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule := a2Rule
  start := a2Start

/-! ## Coloured patterns and the moves they allow -/

/-- The colour of the robot of `S` on the node `u`, if any. -/
def occC (S : List Q) (u : P) : Option (Fin 3) := (S.find? fun x => decide (x.1 = u)).map Prod.snd

/-- The coloured occupancy of the twelve slots of the node `p`. -/
def patOf (S : List Q) (p : P) : List (Option (Fin 3)) :=
  (List.finRange 12).map fun i => occC S (p + slot i)

/-- The pattern `b`, read at the offset `o`. -/
def optAt (b : List (Option (Fin 3))) (o : P) : Option (Fin 3) :=
  match slotIdx o with
  | some s => b.getD s none
  | none => none

/-- What a robot sees at the offset `o` when the robots around it are given by `occ` (at most one
robot per node): opacity hides a node at distance two in a straight line when the node between is
occupied. -/
def cellAtC (occ : P → Option (Fin 3)) (o : P) : TCell :=
  if isFar o ∧ (occ (half o)).isSome then .hidden
  else .node (List.ofFn fun j : Fin 3 => if occ o = some j then 1 else 0)

/-- The neighbourhood of a robot, from the coloured occupancy `b` of its twelve slots. -/
def cellsOfC (b : List (Option (Fin 3))) : P → TCell := cellAtC (optAt b)

/-- The world moves (offset, new colour) the scheduler can force on a robot of colour `own`
whose neighbourhood is `N`, under the frames `F`. -/
def movesC (F : List (Fin 8)) (own : Fin 3) (N : P → TCell) : List (P × Fin 3) :=
  (F.filter fun g => decide (viewIn g N = canonF F N)).map fun g =>
    (act g (a2Rule ⟨own, [], canonF F N⟩).2.vec, (a2Rule ⟨own, [], canonF F N⟩).1)

/-- **The moves of the 28 coloured patterns that occur** (own colour, the coloured occupancy of
the twelve slots in the order of `slot`; the world moves and new colours the scheduler can
force).  Computed by `search/torus3/gentab.py`; checked against the model by `cmTab_spec`. -/
def cmTab : List ((Fin 3 × List (Option (Fin 3))) × List (P × Fin 3)) :=
 [((0, [some 2, none, none, none, none, none, none, none, some 1, none, none, none]), [((1, 0), 0)]),
  ((0, [some 2, none, none, none, none, none, none, none, none, some 1, none, none]), [((1, 0), 0)]),
  ((0, [some 2, none, none, none, none, none, none, none, none, none, none, none]), [((1, 0), 0)]),
  ((0, [none, some 0, none, none, none, some 1, none, none, none, none, none, none]), [((-1, 0), 2), ((1, 0), 2)]),
  ((0, [none, some 1, none, some 0, none, none, none, none, none, none, none, none]), [((0, -1), 2)]),
  ((0, [none, none, some 2, none, none, none, none, none, some 1, none, none, none]), [((-1, 0), 0)]),
  ((0, [none, none, some 2, none, none, none, none, none, none, some 1, none, none]), [((-1, 0), 0)]),
  ((0, [none, none, some 2, none, none, none, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((1, [none, none, none, some 0, none, none, none, some 0, none, none, none, none]), [((0, -1), 1)]),
  ((1, [none, none, none, some 2, none, none, none, none, none, none, some 0, none]), [((0, 0), 1)]),
  ((1, [none, none, none, some 2, none, none, none, none, none, none, some 2, none]), [((0, 0), 1)]),
  ((1, [none, none, none, some 2, none, none, none, none, none, none, none, some 0]), [((0, 0), 1)]),
  ((1, [none, none, none, some 2, none, none, none, none, none, none, none, some 2]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, some 0, none]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, some 2, none]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, none, some 0]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, none, some 2]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, none, none]), [((0, 0), 1)]),
  ((2, [some 0, some 1, none, none, none, none, none, none, none, none, none, none]), [((0, -1), 0)]),
  ((2, [some 0, none, none, none, none, none, none, none, none, some 1, none, none]), [((-1, 0), 2)]),
  ((2, [some 0, none, none, none, none, none, none, none, none, none, none, none]), [((-1, 0), 2)]),
  ((2, [some 2, some 1, none, none, none, none, none, none, none, none, none, none]), [((1, 0), 0)]),
  ((2, [some 2, none, none, none, none, none, none, none, some 1, none, none, none]), [((-1, 0), 2)]),
  ((2, [none, some 1, some 0, none, none, none, none, none, none, none, none, none]), [((0, -1), 0)]),
  ((2, [none, some 1, some 2, none, none, none, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((2, [none, none, some 0, none, none, none, none, none, some 1, none, none, none]), [((1, 0), 2)]),
  ((2, [none, none, some 0, none, none, none, none, none, none, none, none, none]), [((1, 0), 2)]),
  ((2, [none, none, some 2, none, none, none, none, none, none, some 1, none, none]), [((1, 0), 2)])]

/-- The moves of the key `b` (from the table). -/
def pm (b : Fin 3 × List (Option (Fin 3))) : List (P × Fin 3) :=
  match cmTab.find? (fun e => decide (e.1 = b)) with
  | some e => e.2
  | none => []

/-- Is the key `b` in the table? -/
def inTab (b : Fin 3 × List (Option (Fin 3))) : Bool := cmTab.any fun e => decide (e.1 = b)

/-- **The table is right**: for every pattern of the table, every move the scheduler can force on
the robot -- under the eight frames (no chirality) and under the four rotations (chirality) --
is a move of the table. -/
theorem cmTab_spec : ∀ e ∈ cmTab, (∀ x ∈ movesC allFrames e.1.1 (cellsOfC e.1.2), x ∈ e.2) ∧
    (∀ x ∈ movesC rotFrames e.1.1 (cellsOfC e.1.2), x ∈ e.2) := by decide

/-! ## The plane step on coloured sets -/

/-- The combinations of moves, one per robot. -/
def combosQ : List (List Q) → List (List Q)
  | [] => [[]]
  | l :: ls => l.flatMap fun m => (combosQ ls).map fun rest => m :: rest

/-- The robots (node and colour) a robot `x` of `S` may become. -/
def optsQ (S : List Q) (x : Q) : List Q := (pm (x.2, patOf S x.1)).map fun m => (x.1 + m.1, m.2)

/-- **The successors of the set `S`** (aligned with `S`), over every choice of the scheduler. -/
def succQ (S : List Q) : List (List Q) := combosQ (S.map (optsQ S))

/-- **A step from `S` is safe**: every robot sees a pattern of the table, and no choice of the
scheduler produces a collision or a swap. -/
def stepOK (S : List Q) : Bool :=
  S.all (fun x => inTab (x.2, patOf S x.1)) &&
    (succQ S).all fun D => decide (D.map Prod.fst).Nodup && noSwapB (S.map Prod.fst) (D.map Prod.fst)

/-- The nodes of `S` are within a `5 × 5` box. -/
def box4 (S : List Q) : Bool :=
  S.all fun p => S.all fun q =>
    decide (q.1.1 - p.1.1 ≤ 4 ∧ p.1.1 - q.1.1 ≤ 4 ∧ q.1.2 - p.1.2 ≤ 4 ∧ p.1.2 - q.1.2 ≤ 4)

/-- **A safe step from `S` that always ends in `T`** (up to the order of the robots), from a set
in a `5 × 5` box. -/
def goesTo (S T : List Q) : Bool :=
  stepOK S && box4 S && (succQ S).all fun S' => sameSetQ S' T

/-! ## The cycle of A₂ on the plane -/

/-- **The column**: `F (0,0)`, `F (0,1)`, `B (0,2)` (the start, and the end of every cycle). -/
def K : List Q := [((0, 0), cF), ((0, 1), cF), ((0, 2), cB)]

/-- The column one row lower. -/
def K' : List Q := [((0, -1), cF), ((0, 0), cF), ((0, 1), cB)]

/-- **The turn** (one round after the column): the lower `F` stepped sideways (east for `s = 1`,
west for `s = -1`, the scheduler's choice), both `F` became `L`, the landmark stepped down. -/
def Ms (s : ℤ) : List Q := [((s, 0), cL), ((0, 0), cL), ((0, 1), cB)]

/-- **The departure**: the leader `k` steps away from the landmark's column, the follower behind
it, the landmark above the start of the row. -/
def Ds (s k : ℤ) : List Q := [((s * k, 0), cL), ((s * (k - 1), 0), cF), ((0, 1), cB)]

/-- **The arrival**: the leader `j` steps before the landmark's column. -/
def As (s j : ℤ) : List Q := [((-(s * j), 0), cL), ((-(s * (j + 1)), 0), cF), ((0, 1), cB)]

/-- The travelling pair alone: the leader at `(s, 0)`, the follower at the origin. -/
def Pr (s : ℤ) : List Q := [((s, 0), cL), ((0, 0), cF)]

/-- The landmark alone. -/
def Bo : List Q := [((0, 0), cB)]

/-- **The cycle on the plane**: every step is safe, in a `5 × 5` box, and ends in the next set:
`K → Ms s → Ds s 2 → Ds s 3 → ⋯ → As s 3 → As s 2 → As s 1 → As s 0 → K'`. -/
theorem chain_ok :
    (stepOK K && box4 K &&
      (succQ K).all fun S' => sameSetQ S' (Ms 1) || sameSetQ S' (Ms (-1))) = true ∧
    ∀ s ∈ ([1, -1] : List ℤ), goesTo (Ms s) (Ds s 2) = true ∧ goesTo (Ds s 2) (Ds s 3) = true ∧
      goesTo (As s 3) (As s 2) = true ∧ goesTo (As s 2) (As s 1) = true ∧
      goesTo (As s 1) (As s 0) = true ∧ goesTo (As s 0) K' = true := by
  decide

/-- **The moves of the travel**: the leader and the follower step along `s`, the landmark stays;
no other choice. -/
theorem travel_pm : ∀ s ∈ ([1, -1] : List ℤ),
    pm (cL, patOf (Pr s) (s, 0)) = [((s, 0), cL)] ∧ pm (cF, patOf (Pr s) (0, 0)) = [((s, 0), cF)] ∧
    pm (cB, patOf Bo (0, 0)) = [((0, 0), cB)] := by
  decide

end MobilityMatters.Theorems.TorusThreeLocal
