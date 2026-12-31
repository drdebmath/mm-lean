module

public import MobilityMatters.Theorems.TorusQ4Local

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours explore every torus with chirality (`φ = 2`): the local part

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file (the
rule of c121 and its finite tables).  Chain: `TorusChiralTwoTorus` → `TorusChiralTwoEvery`
(`c121_solves`) → `Survey/ExplorationLuminous/GeneratedTorusChiralTwo.lean`, row
`obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0`; also used by
`TorusChiralPhi1Local`.  Proves no row itself.  Reachable (root import).

The algorithm **c121** (three robots, two colours `A`, `B`, chirality), found by the search of
`search/torus` (`chiral_found.log`, the third algorithm; checked at `φ = 2` with the four
rotations in `search/torus3/chiral2.py`), as an algorithm of the torus model of
`Assemble/LuminousTorus.lean` (`φ = 2`, chirality: the frames are the four rotations).  It is a
search-found algorithm, not the paper's `A₁` (whose rules the paper gives only for `φ = 1`).
Its rule reads only the four neighbours of the canonical view, finds a rotation in which they are
one of its eleven views, and moves along the image of the rule's move.  The start is the column
`A (0,0)`, `B (0,1)`, `B (0,2)` (a configuration of c121's own run from the start of the log).

This file holds the finite computations on the plane `ℤ²`, as `TorusThreeLocal` does for A₂:

* `cmTab`: for the 29 coloured occupancy patterns that occur, the moves (world offset, new
  colour) that the scheduler can force on the robot under the four rotations (`cmTab_spec`, by
  `decide`; computed by `search/torus3/gen121.py`);
* the plane step on coloured sets of three robots (`succQ`, `stepOK`), and the cycle of c121 on
  the plane (`chain_ok`): the column `K` (`A`, `B`, `B` upwards), the turn (`T1`, `T2`), the
  horizontal pair `A B` travelling north along the columns `-1`, `0` (`V k`, landmark `B` at
  `(-1,-1)`), its arrival (`Va j`), the vertical pair travelling west along the rows `-2`, `-1`
  (`H k`, landmark `B` at `(0,-1)`), its arrival (`Ha j`), the end (`E1`, `E2`), and the column
  again, two rows lower (`K'`).
-/

namespace MobilityMatters.Theorems.TorusChiralTwoLocal

open MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Theorems.TorusQ4Local (P inv toMove slotIdx noSwapB)

/-- A robot of the plane: its node and its colour. -/
abbrev Q := P × Fin 2

/-- The colour `A`. -/
abbrev cA : Fin 2 := 0
/-- The colour `B`. -/
abbrev cB : Fin 2 := 1

/-! ## The rule of c121 -/

/-- The colour of the robot on a node (at most one robot), if any. -/
def colourOf : TCell → Option (Fin 2)
  | .hidden => none
  | .node l => (List.finRange 2).find? fun j => l.getD j 0 ≠ 0

/-- The robots a view shows on the four neighbours, with their colours. -/
def visibleC (v : Fin 12 → TCell) : List Q :=
  (List.finRange 4).filterMap fun i =>
    match colourOf (v ⟨i.val, by omega⟩) with
    | some c => some (slot ⟨i.val, by omega⟩, c)
    | none => none

/-- Same set of robots. -/
def sameSetQ (a b : List Q) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- **The eleven rules of c121** (`search/torus3/chiral2.py`, `ALG['c121']`): own colour, the
neighbours (offset and colour), the move, the new colour.  `A = 0`, `B = 1`; east `(1, 0)`,
north `(0, 1)`. -/
def c121Rules : List (Fin 2 × List Q × P × Fin 2) :=
  [(cA, [((0, -1), cB)], (1, 0), cA),
   (cB, [((0, 1), cA), ((0, -1), cA)], (1, 0), cB),
   (cA, [], (0, 0), cB),
   (cB, [((0, -1), cA)], (-1, 0), cB),
   (cB, [], (0, 0), cB),
   (cB, [((0, -1), cB)], (0, 0), cA),
   (cB, [((0, 1), cA), ((0, -1), cB)], (1, 0), cA),
   (cA, [((0, -1), cA)], (0, 1), cA),
   (cA, [((-1, 0), cB), ((0, -1), cB)], (1, 0), cA),
   (cB, [((-1, 0), cB), ((0, -1), cA)], (0, -1), cB),
   (cA, [((-1, 0), cB), ((0, -1), cA)], (-1, 0), cA)]

/-- The move and the new colour of c121, in the frame of the view: the first rotation `h` that
carries the neighbours onto the view of a rule gives the image `h⁻¹` of the rule's move. -/
def c121Find (own : Fin 2) (vis : List Q) : Option (P × Fin 2) :=
  (rotFrames.flatMap fun h => c121Rules.filterMap fun r =>
      if r.1 = own ∧ sameSetQ (vis.map fun x => (act h x.1, x.2)) r.2.1 = true then
        some (act (inv h) r.2.2.1, r.2.2.2) else none).head?

/-- **The rule of c121** (no rule applies: stay, same colour). -/
def c121Rule (v : TView 2) : Fin 2 × TMove :=
  match c121Find v.own (visibleC v.nb) with
  | some m => (m.2, toMove m.1)
  | none => (v.own, .stay)

/-- The start: the column `A (0,0)`, `B (0,1)`, `B (0,2)`. -/
def c121Start (C R : ℕ) : TConfig C R 2 3 := fun i =>
  match i.val with
  | 0 => ⟨((0 : ZMod C), (0 : ZMod R)), cA⟩
  | 1 => ⟨((0 : ZMod C), (1 : ZMod R)), cB⟩
  | _ => ⟨((0 : ZMod C), (2 : ZMod R)), cB⟩

/-- **Algorithm c121** as an algorithm of the torus model: three robots, two colours. -/
def c121Algo : TorusAlgo where
  robots := 3
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule := c121Rule
  start := c121Start

/-! ## Coloured patterns and the moves they allow -/

/-- The colour of the robot of `S` on the node `u`, if any. -/
def occC (S : List Q) (u : P) : Option (Fin 2) := (S.find? fun x => decide (x.1 = u)).map Prod.snd

/-- The coloured occupancy of the twelve slots of the node `p`. -/
def patOf (S : List Q) (p : P) : List (Option (Fin 2)) :=
  (List.finRange 12).map fun i => occC S (p + slot i)

/-- The pattern `b`, read at the offset `o`. -/
def optAt (b : List (Option (Fin 2))) (o : P) : Option (Fin 2) :=
  match slotIdx o with
  | some s => b.getD s none
  | none => none

/-- What a robot sees at the offset `o` when the robots around it are given by `occ` (at most one
robot per node): opacity hides a node at distance two in a straight line when the node between is
occupied. -/
def cellAtC (occ : P → Option (Fin 2)) (o : P) : TCell :=
  if isFar o ∧ (occ (half o)).isSome then .hidden
  else .node (List.ofFn fun j : Fin 2 => if occ o = some j then 1 else 0)

/-- The neighbourhood of a robot, from the coloured occupancy `b` of its twelve slots. -/
def cellsOfC (b : List (Option (Fin 2))) : P → TCell := cellAtC (optAt b)

/-- The world moves (offset, new colour) the scheduler can force on a robot of colour `own`
whose neighbourhood is `N`, under the frames `F`. -/
def movesC (F : List (Fin 8)) (own : Fin 2) (N : P → TCell) : List (P × Fin 2) :=
  (F.filter fun g => decide (viewIn g N = canonF F N)).map fun g =>
    (act g (c121Rule ⟨own, [], canonF F N⟩).2.vec, (c121Rule ⟨own, [], canonF F N⟩).1)

/-- **The moves of the 29 coloured patterns that occur** (own colour, the coloured occupancy of
the twelve slots in the order of `slot`; the world moves and new colours the scheduler can
force under the four rotations).  Computed by `search/torus3/gen121.py`; checked against the
model by `cmTab_spec`. -/
def cmTab : List ((Fin 2 × List (Option (Fin 2))) × List (P × Fin 2)) :=
 [((0, [some 1, some 0, none, none, none, none, none, none, none, none, none, none]), [((1, 0), 0)]),
  ((0, [some 1, some 1, none, none, none, none, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((0, [some 1, none, none, none, none, some 1, none, none, none, none, none, none]), [((0, 1), 0)]),
  ((0, [some 1, none, none, none, none, none, none, none, none, none, none, none]), [((0, 1), 0)]),
  ((0, [none, some 0, none, none, none, none, none, none, none, none, none, none]), [((0, -1), 0)]),
  ((0, [none, some 1, none, none, none, some 1, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((0, [none, some 1, none, none, none, none, none, none, none, some 1, none, none]), [((-1, 0), 0)]),
  ((0, [none, some 1, none, none, none, none, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((0, [none, none, none, some 0, none, none, none, none, some 0, none, none, none]), [((0, 1), 0)]),
  ((0, [none, none, none, some 0, none, none, none, none, none, none, none, some 1]), [((0, 1), 0)]),
  ((0, [none, none, none, none, none, none, none, none, none, none, some 0, none]), [((0, 0), 1)]),
  ((0, [none, none, none, none, none, none, none, none, none, none, none, some 1]), [((0, 0), 1)]),
  ((0, [none, none, none, none, none, none, none, none, none, none, none, none]), [((0, 0), 1)]),
  ((1, [some 1, none, none, none, none, none, none, none, none, none, none, some 0]), [((0, 0), 0)]),
  ((1, [none, some 1, none, some 0, none, none, none, none, none, none, none, none]), [((-1, 0), 0)]),
  ((1, [none, none, some 0, none, none, none, none, none, none, some 0, none, none]), [((0, 1), 1)]),
  ((1, [none, none, some 0, none, none, none, none, none, none, some 1, none, none]), [((0, 1), 1)]),
  ((1, [none, none, some 0, none, none, none, none, none, none, none, none, none]), [((0, 1), 1)]),
  ((1, [none, none, some 1, some 0, none, none, none, none, none, none, none, none]), [((0, -1), 1)]),
  ((1, [none, none, none, some 0, some 1, none, none, none, none, none, none, none]), [((-1, 0), 1)]),
  ((1, [none, none, none, some 0, none, none, some 1, none, none, none, none, none]), [((-1, 0), 1)]),
  ((1, [none, none, none, some 0, none, none, none, none, none, some 0, none, none]), [((-1, 0), 1)]),
  ((1, [none, none, none, some 0, none, none, none, none, none, none, none, some 1]), [((-1, 0), 1)]),
  ((1, [none, none, none, some 0, none, none, none, none, none, none, none, none]), [((-1, 0), 1)]),
  ((1, [none, none, none, some 1, none, none, none, some 0, none, none, none, none]), [((0, 0), 0)]),
  ((1, [none, none, none, none, some 1, none, none, none, none, none, none, none]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, some 1, none, none, none, none, none]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, some 0, none, none, none, none]), [((0, 0), 1)]),
  ((1, [none, none, none, none, none, none, none, none, none, none, none, none]), [((0, 0), 1)])]

/-- The moves of the key `b` (from the table). -/
def pm (b : Fin 2 × List (Option (Fin 2))) : List (P × Fin 2) :=
  match cmTab.find? (fun e => decide (e.1 = b)) with
  | some e => e.2
  | none => []

/-- Is the key `b` in the table? -/
def inTab (b : Fin 2 × List (Option (Fin 2))) : Bool := cmTab.any fun e => decide (e.1 = b)

/-- **The table is right**: for every pattern of the table, every move the scheduler can force on
the robot under the four rotations (chirality) is a move of the table. -/
theorem cmTab_spec : ∀ e ∈ cmTab, ∀ x ∈ movesC rotFrames e.1.1 (cellsOfC e.1.2), x ∈ e.2 := by
  decide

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

/-! ## The cycle of c121 on the plane -/

/-- **The column**: `A (0,0)`, `B (0,1)`, `B (0,2)` (the start, and the end of every cycle). -/
def K : List Q := [((0, 0), cA), ((0, 1), cB), ((0, 2), cB)]

/-- The column two rows lower. -/
def K' : List Q := [((0, -2), cA), ((0, -1), cB), ((0, 0), cB)]

/-- The first round of the turn. -/
def T1 : List Q := [((-1, 0), cA), ((-1, 1), cA), ((0, 2), cA)]

/-- The second round of the turn. -/
def T2 : List Q := [((-1, 2), cA), ((-1, -1), cA), ((0, 2), cB)]

/-- **The vertical travel**: the horizontal pair `A (-1, k)`, `B (0, k)` goes north, the
landmark `B` at `(-1, -1)`. -/
def V (k : ℤ) : List Q := [((-1, k), cA), ((0, k), cB), ((-1, -1), cB)]

/-- **The arrival of the vertical travel**: the pair `j` rows below the landmark's row, minus
one. -/
def Va (j : ℤ) : List Q := [((-1, -1 - j), cA), ((0, -1 - j), cB), ((-1, -1), cB)]

/-- **The horizontal travel**: the vertical pair `A (-k, -2)`, `B (-k, -1)` goes west, the
landmark `B` at `(0, -1)`. -/
def H (k : ℤ) : List Q := [((-k, -2), cA), ((-k, -1), cB), ((0, -1), cB)]

/-- **The arrival of the horizontal travel**: the pair `j` columns east of the landmark. -/
def Ha (j : ℤ) : List Q := [((j, -2), cA), ((j, -1), cB), ((0, -1), cB)]

/-- The first round of the end. -/
def E1 : List Q := [((0, -2), cA), ((0, -1), cA), ((1, -2), cB)]

/-- The second round of the end. -/
def E2 : List Q := [((0, 0), cA), ((1, -2), cA), ((1, -1), cB)]

/-- The pair of the vertical travel alone. -/
def PV : List Q := [((0, 0), cA), ((1, 0), cB)]

/-- The pair of the horizontal travel alone. -/
def PH : List Q := [((0, 0), cA), ((0, 1), cB)]

/-- The landmark alone. -/
def Bo : List Q := [((0, 0), cB)]

/-- **The cycle on the plane**: every step is safe, in a `5 × 5` box, and ends in the next set:
`K → T1 → T2 → V 3 → ⋯`, `Va 3 → Va 2 → Va 1 → H 2 → H 3 → ⋯`,
`Ha 3 → Ha 2 → Ha 1 → E1 → E2 → K'`. -/
theorem chain_ok :
    goesTo K T1 = true ∧ goesTo T1 T2 = true ∧ goesTo T2 (V 3) = true ∧
    goesTo (Va 3) (Va 2) = true ∧ goesTo (Va 2) (Va 1) = true ∧ goesTo (Va 1) (H 2) = true ∧
    goesTo (H 2) (H 3) = true ∧ goesTo (Ha 3) (Ha 2) = true ∧ goesTo (Ha 2) (Ha 1) = true ∧
    goesTo (Ha 1) E1 = true ∧ goesTo E1 E2 = true ∧ goesTo E2 K' = true := by
  decide

/-- **The moves of the travels**: the pairs step north (vertical travel) or west (horizontal
travel), the landmark stays; no other choice. -/
theorem travel_pm :
    pm (cA, patOf PV (0, 0)) = [((0, 1), cA)] ∧ pm (cB, patOf PV (1, 0)) = [((0, 1), cB)] ∧
    pm (cA, patOf PH (0, 0)) = [((-1, 0), cA)] ∧ pm (cB, patOf PH (0, 1)) = [((-1, 0), cB)] ∧
    pm (cB, patOf Bo (0, 0)) = [((0, 0), cB)] := by
  decide

end MobilityMatters.Theorems.TorusChiralTwoLocal
