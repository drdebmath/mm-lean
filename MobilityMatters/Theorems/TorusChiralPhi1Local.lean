module

public import MobilityMatters.Assemble.LuminousTorusPhi1
public import MobilityMatters.Theorems.TorusChiralTwoLocal

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours explore every torus with chirality and `φ = 1`: the local part

**Linkage to the survey (artifact audit, hub task 330).**  Class: a supporting lemma file (the rule
of c112 and its finite tables), used by `Theorems/TorusChiralPhi1Every.lean`, whose `c112_solves`
proves rows of `torus-fsync-perpetual-chirality` in `Survey/ExplorationLuminous/GeneratedTorusPhi1.lean`.
It proves no row itself.  Reachable (root import).

The algorithm **c112** (three robots, two colours `A`, `B`, chirality), found by the exhaustive
search of `search/torus` (`chiral_found.log`, the second algorithm `FOUND`; the search model is
`φ = 1` with the four rotations), as an algorithm of the torus model with `φ = 1`
(`Assemble/LuminousTorusPhi1.lean`, chirality: the frames are the four rotations).  It is a
search-found algorithm, **not the paper's `A₁`** (whose rules the paper gives only in figures).
Its rule reads the four neighbours of the canonical view, finds a rotation in which they are one
of its nine views, and moves along the image of the rule's move.  It was checked in this model on
every torus with sides `4..12` in `search/torusphi1/cyc112.py`, which also prints its run.

Its run is deterministic.  From the column `K` (`A`, `A`, `B` upwards) the robots make the
sets `S1`, `S2`, `S3`, then the vertical pair `A B` travels east along the row of the column
(`T k`: `A (k, 0)`, `B (k, 1)`), the lower `A` of the column having stayed behind at `(1, -1)` as
a landmark; when the pair is above the landmark the robots form the column again at `(1, -1)`,
`C + 3` rounds after the start, and the row of the column has been visited.

The finite computations on the plane, on the **four neighbours** only:

* `cmTab`: for the coloured occupancy patterns of the four neighbours that occur, the moves that
  the scheduler can force on the robot under the four rotations (`cmTab_spec`, by `decide`);
* the plane step on coloured sets of three robots (`succQ`, `stepOK`) and the steps of the cycle
  that are not travel (`chain_ok`), every set in a `3 × 3` box (`box2`).
-/

namespace MobilityMatters.Theorems.TorusChiralPhi1Local

open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot TCell TConfig TMove)
open MobilityMatters.Assemble.LuminousTorusPhi1 (nb4 viewIn canonF TView TorusAlgo)
open MobilityMatters.Theorems.TorusQ4Local (P inv toMove noSwapB)
open MobilityMatters.Theorems.TorusChiralTwoLocal (Q cA cB colourOf sameSetQ occC combosQ)

/-! ## The rule of c112 -/

/-- The robots a view shows on the four neighbours, with their colours. -/
def visibleC (v : Fin 4 → TCell) : List Q :=
  (List.finRange 4).filterMap fun i =>
    match colourOf (v i) with
    | some c => some (nb4 i, c)
    | none => none

/-- **The nine rules of c112** (`search/torus3/chiral2.py`, `ALG['c112']`, keys
`(own, east, north, west, south)`): own colour, the neighbours (offset and colour), the move, the
new colour.  `A = 0`, `B = 1`; east `(1, 0)`, north `(0, 1)`. -/
def c112Rules : List (Fin 2 × List Q × P × Fin 2) :=
  [(cA, [((0, -1), cA)], (0, 0), cA),
   (cA, [((0, 1), cA), ((0, -1), cB)], (0, 0), cB),
   (cB, [((0, -1), cA)], (1, 0), cB),
   (cA, [((0, -1), cB)], (-1, 0), cA),
   (cB, [], (0, 0), cB),
   (cB, [((0, 1), cA), ((0, -1), cB)], (0, 1), cA),
   (cB, [((0, -1), cB)], (0, -1), cB),
   (cA, [((-1, 0), cA), ((0, -1), cB)], (0, 1), cA),
   (cA, [], (0, 0), cA)]

/-- The move and the new colour of c112, in the frame of the view: the first rotation `h` that
carries the neighbours onto the view of a rule gives the image `h⁻¹` of the rule's move. -/
def c112Find (own : Fin 2) (vis : List Q) : Option (P × Fin 2) :=
  (rotFrames.flatMap fun h => c112Rules.filterMap fun r =>
      if r.1 = own ∧ sameSetQ (vis.map fun x => (act h x.1, x.2)) r.2.1 = true then
        some (act (inv h) r.2.2.1, r.2.2.2) else none).head?

/-- **The rule of c112** (no rule applies: stay, same colour). -/
def c112Rule (v : TView 2) : Fin 2 × TMove :=
  match c112Find v.own (visibleC v.nb) with
  | some m => (m.2, toMove m.1)
  | none => (v.own, .stay)

/-- The start: the column `A (0,0)`, `A (0,1)`, `B (0,2)`. -/
def c112Start (C R : ℕ) : TConfig C R 2 3 := fun i =>
  match i.val with
  | 0 => ⟨((0 : ZMod C), (0 : ZMod R)), cA⟩
  | 1 => ⟨((0 : ZMod C), (1 : ZMod R)), cA⟩
  | _ => ⟨((0 : ZMod C), (2 : ZMod R)), cB⟩

/-- **Algorithm c112** as an algorithm of the torus model with `φ = 1`: three robots, two
colours. -/
def c112Algo : TorusAlgo where
  robots := 3
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule := c112Rule
  start := c112Start

/-! ## Coloured patterns of the four neighbours and the moves they allow -/

/-- The coloured occupancy of the four neighbours of the node `p`. -/
def patOf (S : List Q) (p : P) : List (Option (Fin 2)) :=
  (List.finRange 4).map fun i => occC S (p + nb4 i)

/-- The index of a neighbour offset. -/
def nbIdx (o : P) : Option ℕ := ((List.finRange 4).find? fun i => decide (nb4 i = o)).map (·.val)

/-- The pattern `b`, read at the offset `o`. -/
def optAt (b : List (Option (Fin 2))) (o : P) : Option (Fin 2) :=
  match nbIdx o with
  | some s => b.getD s none
  | none => none

/-- What a robot sees at the offset `o` when the robots around it are given by `occ`. -/
def cellAtC (occ : P → Option (Fin 2)) (o : P) : TCell :=
  .node (List.ofFn fun j : Fin 2 => if occ o = some j then 1 else 0)

/-- The neighbourhood of a robot, from the coloured occupancy `b` of its four neighbours. -/
def cellsOfC (b : List (Option (Fin 2))) : P → TCell := cellAtC (optAt b)

/-- The world moves (offset, new colour) the scheduler can force on a robot of colour `own`
whose neighbourhood is `N`, under the frames `F`. -/
def movesC (F : List (Fin 8)) (own : Fin 2) (N : P → TCell) : List (P × Fin 2) :=
  (F.filter fun g => decide (viewIn g N = canonF F N)).map fun g =>
    (act g (c112Rule ⟨own, [], canonF F N⟩).2.vec, (c112Rule ⟨own, [], canonF F N⟩).1)

/-! ## The sets of the cycle -/

/-- **The column**: `A (0,0)`, `A (0,1)`, `B (0,2)` (the start, and the end of every cycle). -/
def K : List Q := [((0, 0), cA), ((0, 1), cA), ((0, 2), cB)]

/-- The column at `(1, -1)`. -/
def K' : List Q := [((1, -1), cA), ((1, 0), cA), ((1, 1), cB)]

/-- The first set after the column. -/
def S1 : List Q := [((0, 0), cA), ((0, 1), cB), ((1, 2), cB)]

/-- The second set after the column. -/
def S2 : List Q := [((1, 0), cA), ((1, 1), cB), ((1, 2), cB)]

/-- The third set after the column. -/
def S3 : List Q := [((2, 0), cA), ((1, 0), cA), ((1, 1), cB)]

/-- **The travel**: the vertical pair `A (k, 0)`, `B (k, 1)` goes east, the landmark `A` at
`(1, -1)`. -/
def T (k : ℤ) : List Q := [((k, 0), cA), ((k, 1), cB), ((1, -1), cA)]

/-- The pair of the travel alone. -/
def PT : List Q := [((0, 0), cA), ((0, 1), cB)]

/-- The landmark alone. -/
def LA : List Q := [((0, 0), cA)]

/-- **The moves of the 10 coloured patterns that occur** (own colour, the coloured occupancy of
the four neighbours east, north, west, south; the world moves and new colours the scheduler can
force under the four rotations).  Computed by `#eval` of `movesC` on the sets of the cycle;
checked against the model by `cmTab_spec`. -/
def cmTab : List ((Fin 2 × List (Option (Fin 2))) × List (P × Fin 2)) :=
  [((0, [none, some 0, none, none]), [((0, 0), 0)]),
   ((0, [none, some 1, none, some 0]), [((0, 0), 1)]),
   ((1, [none, none, none, none]), [((0, 0), 1)]),
   ((1, [none, some 1, none, some 0]), [((0, -1), 0)]),
   ((1, [none, none, none, some 1]), [((0, -1), 1)]),
   ((0, [none, none, some 0, none]), [((0, 0), 0)]),
   ((0, [some 0, some 1, none, none]), [((0, -1), 0)]),
   ((0, [none, some 1, none, none]), [((1, 0), 0)]),
   ((1, [none, none, none, some 0]), [((1, 0), 1)]),
   ((0, [none, none, none, none]), [((0, 0), 0)])]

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

/-- The robots (node and colour) a robot `x` of `S` may become. -/
def optsQ (S : List Q) (x : Q) : List Q := (pm (x.2, patOf S x.1)).map fun m => (x.1 + m.1, m.2)

/-- **The successors of the set `S`** (aligned with `S`), over every choice of the scheduler. -/
def succQ (S : List Q) : List (List Q) := combosQ (S.map (optsQ S))

/-- **A step from `S` is safe**: every robot sees a pattern of the table, and no choice of the
scheduler produces a collision or a swap. -/
def stepOK (S : List Q) : Bool :=
  S.all (fun x => inTab (x.2, patOf S x.1)) &&
    (succQ S).all fun D => decide (D.map Prod.fst).Nodup && noSwapB (S.map Prod.fst) (D.map Prod.fst)

/-- The nodes of `S` are within a `3 × 3` box. -/
def box2 (S : List Q) : Bool :=
  S.all fun p => S.all fun q =>
    decide (q.1.1 - p.1.1 ≤ 2 ∧ p.1.1 - q.1.1 ≤ 2 ∧ q.1.2 - p.1.2 ≤ 2 ∧ p.1.2 - q.1.2 ≤ 2)

/-- **A safe step from `S` that always ends in `T`** (up to the order of the robots), from a set
in a `3 × 3` box. -/
def goesTo (S T : List Q) : Bool :=
  stepOK S && box2 S && (succQ S).all fun S' => sameSetQ S' T

/-- **The steps of the cycle that are not travel**: `K → S1 → S2 → S3 → T 2`, every step safe
and in a `3 × 3` box, with a single successor. -/
theorem chain_ok :
    goesTo K S1 = true ∧ goesTo S1 S2 = true ∧ goesTo S2 S3 = true ∧ goesTo S3 (T 2) = true := by
  decide

/-- **The moves of the travel**: the pair steps east, the landmark stays; no other choice. -/
theorem travel_pm :
    pm (cA, patOf PT (0, 0)) = [((1, 0), cA)] ∧ pm (cB, patOf PT (0, 1)) = [((1, 0), cB)] ∧
    pm (cA, patOf LA (0, 0)) = [((0, 0), cA)] := by
  decide

end MobilityMatters.Theorems.TorusChiralPhi1Local
