module

public import MobilityMatters.Assemble.LuminousTorusPhi1
public import MobilityMatters.Theorems.TorusThreeLocal

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots explore every torus with `φ = 1`: the local computations

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file, used by
`TorusThreePhi1Every` (`a2_solves`, rows of `GeneratedTorusPhi1.lean`).  Proves no row itself.
Reachable (root import).

The algorithm **A₂** of Darwich et al. (TCS 2023, Section 6.2: three robots, three colours `F`,
`B`, `L`, no chirality, designed for `φ = 1`), as an algorithm of the torus model with `φ = 1`
(`Assemble/LuminousTorusPhi1.lean`): the rule reads the four neighbours of the canonical view,
finds a frame in which they are one of the nine views of the paper's rules (Figures 8 and 9;
`TorusThreeLocal.a2Rules`), and moves along the image of the rule's move.  The rules were checked
at `φ = 1` in `search/torus/a2check.py` and, in this model, on every torus with sides `4..12`, with
the eight frames and with the four rotations, in `search/torusphi1/phi1check.py`.

The finite computations on the plane `ℤ²`, on the **four neighbours** only:

* `cmTab`: for the coloured occupancy patterns of the four neighbours that occur, the moves
  (world offset, new colour) that the scheduler can force on the robot, under the eight frames
  and under the four rotations (`cmTab_spec`, by `decide`);
* the plane step on coloured sets of three robots (`succQ`, `stepOK`), and the steps of the cycle
  that are not travel (`chain_ok`): the column `K` turns (`Ms s`), departs (`Ds s 2`), and from
  the arrival `As s 0` forms the column one row lower (`K'`); every set of these steps lies in a
  `3 × 3` box (`box2`), which is faithful on every torus with sides at least four.
-/

namespace MobilityMatters.Theorems.TorusThreePhi1Local

open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot TCell TConfig TMove)
open MobilityMatters.Assemble.LuminousTorusPhi1 (nb4 viewIn canonF TView TorusAlgo)
open MobilityMatters.Theorems.TorusQ4Local (P inv toMove noSwapB)
open MobilityMatters.Theorems.TorusThreeLocal (Q cF cB cL colourOf sameSetQ a2Rules a2Find
  a2Start occC K K' Ms Ds As Pr Bo combosQ)

/-! ## The rule of A₂ at `φ = 1` -/

/-- The robots a view shows on the four neighbours, with their colours. -/
def visibleC (v : Fin 4 → TCell) : List Q :=
  (List.finRange 4).filterMap fun i =>
    match colourOf (v i) with
    | some c => some (nb4 i, c)
    | none => none

/-- **The rule of A₂** at `φ = 1` (no rule applies: stay, same colour). -/
def a2Rule (v : TView 3) : Fin 3 × TMove :=
  match a2Find v.own (visibleC v.nb) with
  | some m => (m.2, toMove m.1)
  | none => (v.own, .stay)

/-- **Algorithm A₂** as an algorithm of the torus model with `φ = 1`: three robots, three
colours, the start of the paper (the column `F`, `F`, `B`, Figure 10). -/
def a2Algo : TorusAlgo where
  robots := 3
  colours := 3
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule := a2Rule
  start := a2Start

/-! ## Coloured patterns of the four neighbours and the moves they allow -/

/-- The coloured occupancy of the four neighbours of the node `p`. -/
def patOf (S : List Q) (p : P) : List (Option (Fin 3)) :=
  (List.finRange 4).map fun i => occC S (p + nb4 i)

/-- The index of a neighbour offset. -/
def nbIdx (o : P) : Option ℕ := ((List.finRange 4).find? fun i => decide (nb4 i = o)).map (·.val)

/-- The pattern `b`, read at the offset `o`. -/
def optAt (b : List (Option (Fin 3))) (o : P) : Option (Fin 3) :=
  match nbIdx o with
  | some s => b.getD s none
  | none => none

/-- What a robot sees at the offset `o` when the robots around it are given by `occ` (at most one
robot per node; a neighbour is never hidden). -/
def cellAtC (occ : P → Option (Fin 3)) (o : P) : TCell :=
  .node (List.ofFn fun j : Fin 3 => if occ o = some j then 1 else 0)

/-- The neighbourhood of a robot, from the coloured occupancy `b` of its four neighbours. -/
def cellsOfC (b : List (Option (Fin 3))) : P → TCell := cellAtC (optAt b)

/-- The world moves (offset, new colour) the scheduler can force on a robot of colour `own`
whose neighbourhood is `N`, under the frames `F`. -/
def movesC (F : List (Fin 8)) (own : Fin 3) (N : P → TCell) : List (P × Fin 3) :=
  (F.filter fun g => decide (viewIn g N = canonF F N)).map fun g =>
    (act g (a2Rule ⟨own, [], canonF F N⟩).2.vec, (a2Rule ⟨own, [], canonF F N⟩).1)

/-- The sets of the plane whose patterns the proof uses. -/
def allSets : List (List Q) :=
  [K, Ms 1, Ms (-1), Ds 1 2, Ds (-1) 2, As 1 0, As (-1) 0, Pr 1, Pr (-1), Bo]

/-- The keys (own colour, pattern) of the sets of the plane the proof uses. -/
def keysOf (S : List Q) : List (Fin 3 × List (Option (Fin 3))) := S.map fun x => (x.2, patOf S x.1)

/-- **The moves of the 15 coloured patterns that occur** (own colour, the coloured occupancy of
the four neighbours east, north, west, south; the world moves and new colours the scheduler can
force, under the eight frames or the four rotations).  Computed by `#eval` of `movesC` on the
sets `allSets`; checked against the model by `cmTab_spec`. -/
def cmTab : List ((Fin 3 × List (Option (Fin 3))) × List (P × Fin 3)) :=
  [((0, [none, some 0, none, none]), [((-1, 0), 2), ((1, 0), 2)]),
   ((0, [none, some 1, none, some 0]), [((0, -1), 2)]),
   ((1, [none, none, none, some 0]), [((0, -1), 1)]),
   ((2, [none, none, some 2, none]), [((1, 0), 2)]),
   ((2, [some 2, some 1, none, none]), [((1, 0), 0)]),
   ((2, [some 2, none, none, none]), [((-1, 0), 2)]),
   ((2, [none, some 1, some 2, none]), [((-1, 0), 0)]),
   ((2, [none, some 1, some 0, none]), [((0, -1), 0)]),
   ((2, [some 0, some 1, none, none]), [((0, -1), 0)]),
   ((1, [none, none, none, some 2]), [((0, 0), 1)]),
   ((2, [none, none, some 0, none]), [((1, 0), 2)]),
   ((0, [some 2, none, none, none]), [((1, 0), 0)]),
   ((2, [some 0, none, none, none]), [((-1, 0), 2)]),
   ((0, [none, none, some 2, none]), [((-1, 0), 0)]),
   ((1, [none, none, none, none]), [((0, 0), 1)])]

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

/-! ## The steps of the cycle of A₂ that are not travel -/

/-- **The cycle on the plane, at `φ = 1`**: the column turns (`K → Ms s`, the scheduler chooses
`s`), the pair departs (`Ms s → Ds s 2`), and the arrival forms the column one row lower
(`As s 0 → K'`); every step is safe and in a `3 × 3` box.  Between `Ds s 2` and `As s 0` the
pair travels (`travel_pm`). -/
theorem chain_ok :
    (stepOK K && box2 K &&
      (succQ K).all fun S' => sameSetQ S' (Ms 1) || sameSetQ S' (Ms (-1))) = true ∧
    ∀ s ∈ ([1, -1] : List ℤ), goesTo (Ms s) (Ds s 2) = true ∧ goesTo (As s 0) K' = true ∧
      box2 (Ds s 2) = true := by
  decide

/-- **The moves of the travel**: the leader and the follower step along `s`, the landmark stays;
no other choice. -/
theorem travel_pm : ∀ s ∈ ([1, -1] : List ℤ),
    pm (cL, patOf (Pr s) (s, 0)) = [((s, 0), cL)] ∧ pm (cF, patOf (Pr s) (0, 0)) = [((s, 0), cF)] ∧
    pm (cB, patOf Bo (0, 0)) = [((0, 0), cB)] := by
  decide

end MobilityMatters.Theorems.TorusThreePhi1Local
