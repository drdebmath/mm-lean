module

public import MobilityMatters.Assemble.LuminousTorus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Algorithm Q4 on the torus model: the local computations

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file, used by
`TorusQ4Torus` → `TorusQ4Every` (rows `obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1`,
`_chirality_phi2_1`) and, for its plane helpers, by `TorusThreeLocal`, `TorusChiralTwoLocal`,
`TorusChiralPhi1Local`.  Proves no row itself.  Reachable (root import).

The algorithm **Q4** of the report `proof/torus-four-oblivious-phi2.md` (four oblivious robots,
twelve rules, `φ = 2`), as an algorithm of the torus model of `Assemble/LuminousTorus.lean`, and
the finite computations on the plane `ℤ²` that the proof for every torus rests on:

* `q4Algo`: the rule reads the occupancy of the canonical view, finds a frame in which it is one
  of the twelve views of the table, and moves along the image of the rule's move;
* `pmTab`: for every occupancy pattern of the twelve slots that occurs, the moves (as world
  offsets) that the scheduler can force on the robot, under the eight frames and under the four
  rotations (`pmTab_spec`, by `decide`);
* the plane step on sets of four nodes (`psucc`), the travelling triples (`travelSet`), and the
  four meetings (`meetA`, …), each enumerated level by level with the visited nodes.
-/

namespace MobilityMatters.Theorems.TorusQ4Local

open MobilityMatters.Assemble.LuminousTorus

/-- A point of the plane. -/
abbrev P := ℤ × ℤ

/-! ## The rule of Q4 -/

/-- Does the content show a robot? -/
def occCell : TCell → Bool
  | .hidden => false
  | .node l => l.any (· ≠ 0)

/-- The offsets of the robots a view shows. -/
def visible (v : Fin 12 → TCell) : List P :=
  (List.finRange 12).filterMap fun i => if occCell (v i) then some (slot i) else none

/-- The inverse of a frame. -/
def inv (g : Fin 8) : Fin 8 :=
  match g.val with
  | 1 => 3
  | 3 => 1
  | _ => g

/-- Same set of points (both lists are short). -/
def sameSet (a b : List P) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- **The twelve rules of Q4** (Section 4.1 of the report): the visible robots, as offsets in
the frame of the rule, and the move in that frame. -/
def q4Rules : List (List P × P) :=
  [([], (0, 0)),
   ([(1, 0)], (-1, 0)),
   ([(2, 0)], (1, 0)),
   ([(1, 1)], (0, 0)),
   ([(1, 0), (1, 1)], (0, 0)),
   ([(-1, 0), (0, -1), (1, 1)], (1, 0)),
   ([(2, 0), (1, 1)], (0, 1)),
   ([(0, -1), (2, 0), (1, 1)], (1, 0)),
   ([(2, 0), (0, 2), (1, 1)], (0, 0)),
   ([(2, 0), (-2, 0), (1, 1)], (0, 0)),
   ([(1, 1), (-1, 1)], (0, -1)),
   ([(1, 1), (-1, 1), (-1, -1)], (0, 0))]

/-- The move of Q4, in the frame of the view, for the visible robots `vis`: the first frame `h`
that carries `vis` onto the view of a rule gives the move `h⁻¹` of the rule's move. -/
def q4Offset (vis : List P) : P :=
  match (allFrames.flatMap fun h => q4Rules.filterMap fun r =>
      if sameSet (vis.map (act h)) r.1 then some (act (inv h) r.2) else none).head? with
  | some o => o
  | none => (0, 0)

/-- An offset as a move. -/
def toMove (o : P) : TMove :=
  if o = (1, 0) then .step 0
  else if o = (0, 1) then .step 1
  else if o = (-1, 0) then .step 2
  else if o = (0, -1) then .step 3
  else .stay

/-- **The rule of Q4**: one colour; the move read from the robots the canonical view shows. -/
def q4Rule (v : TView 1) : Fin 1 × TMove := (0, toMove (q4Offset (visible v.nb)))

/-- **Algorithm Q4** as an algorithm of the torus model: four robots, one colour (oblivious),
the start of the report: the travelling triple `{(0,0), (0,2), (1,1)}` and the landmark
`(-4, 2)`. -/
def q4Algo : TorusAlgo where
  robots := 4
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule := q4Rule
  start C R := fun i =>
    ⟨match i.val with
      | 0 => ((0 : ZMod C), (0 : ZMod R))
      | 1 => ((0 : ZMod C), (2 : ZMod R))
      | 2 => ((1 : ZMod C), (1 : ZMod R))
      | _ => (((-4 : ℤ) : ZMod C), (2 : ZMod R)), 0⟩

/-! ## Occupancy patterns and the moves they allow -/

/-- The index of the slot with the offset `o`, if any. -/
def slotIdx (o : P) : Option ℕ := ((List.finRange 12).find? fun i => decide (slot i = o)).map (·.val)

/-- The occupancy `b` of the twelve slots, read at the offset `o`. -/
def bitOf (b : List Bool) (o : P) : Bool :=
  match slotIdx o with
  | some s => b.getD s false
  | none => false

/-- What a robot sees at the offset `o` when the occupied offsets are given by `occ` (at most
one robot per node, one colour): opacity hides a node at distance two in a straight line when
the node between is occupied. -/
def cellAt (occ : P → Bool) (o : P) : TCell :=
  if isFar o ∧ occ (half o) then .hidden else .node [if occ o then 1 else 0]

/-- The neighbourhood of a robot, from the occupancy `b` of its twelve slots. -/
def cellsOf (b : List Bool) : P → TCell := cellAt (bitOf b)

/-- The world moves the scheduler can force on a robot whose neighbourhood is `N`, under the
frames `F`: the images of the rule's move under the frames of `F` that realise the canonical
view. -/
def movesF (F : List (Fin 8)) (N : P → TCell) : List P :=
  (F.filter fun g => decide (viewIn g N = canonF F N)).map fun g =>
    act g (q4Rule ⟨0, [1], canonF F N⟩).2.vec

/-- The occupancy of the twelve slots of the node `p` in the set `S`. -/
def occ12 (S : List P) (p : P) : List Bool := (List.finRange 12).map fun i => decide (p + slot i ∈ S)

/-- **The moves of the 25 occupancy patterns that occur** (the occupancy of the twelve slots, in
the order of `slot`, and the world moves the scheduler can force).  Computed from the rule; the
table is checked against the model by `pmTab_spec`. -/
def pmTab : List (List Bool × List P) :=
 [([false, false, false, false, false, true, false, false, true, false, false, false], [(1, 0)]),
  ([false, false, false, false, false, false, false, true, false, false, false, true], [(1, 0)]),
  ([false, false, false, false, false, false, false, false, false, true, true, false], [(1, 0)]),
  ([false, false, false, false, false, false, false, false, false, false, false, false], [(0, 0)]),
  ([false, false, false, false, true, false, false, true, false, false, false, true], [(0, 0)]),
  ([false, false, false, false, false, false, false, false, true, true, true, false], [(0, 0)]),
  ([false, false, false, false, false, false, true, false, false, false, true, false], [(0, -1)]),
  ([false, false, false, false, false, false, false, false, false, false, false, true], [(0, 0)]),
  ([false, true, false, false, false, false, false, false, true, false, false, false], [(0, 0)]),
  ([true, false, false, true, false, false, false, false, false, true, false, false], [(0, 1), (-1, 0)]),
  ([false, false, true, false, false, false, false, false, false, false, true, false], [(0, 0)]),
  ([true, false, false, false, false, false, false, false, false, false, false, false], [(-1, 0)]),
  ([false, false, true, false, false, false, false, true, false, false, false, true], [(0, -1)]),
  ([false, true, false, false, true, false, false, false, false, false, false, true], [(1, 0)]),
  ([false, false, false, true, false, false, false, false, false, false, false, false], [(0, 1)]),
  ([false, false, false, false, false, false, false, false, true, true, false, false], [(0, -1)]),
  ([false, false, false, false, true, false, false, false, false, false, false, true], [(0, -1)]),
  ([false, false, false, false, false, true, false, true, false, false, false, true], [(0, 0)]),
  ([false, false, false, false, false, false, false, true, false, false, false, false], [(0, -1)]),
  ([false, true, false, false, false, false, false, false, false, false, false, false], [(0, -1)]),
  ([false, false, false, false, false, false, false, false, true, false, false, false], [(0, 0)]),
  ([false, false, false, false, false, false, false, false, false, false, true, false], [(0, 0)]),
  ([false, false, false, false, true, false, false, false, false, false, false, false], [(1, 0)]),
  ([false, false, false, false, true, false, true, false, false, false, false, true], [(0, 0)]),
  ([false, false, true, false, false, false, false, false, false, false, false, false], [(1, 0)])]

/-- The moves of the occupancy pattern `b` (from the table). -/
def pm (b : List Bool) : List P :=
  match pmTab.find? (fun e => decide (e.1 = b)) with
  | some e => e.2
  | none => []

/-- Is the pattern `b` in the table? -/
def inTab (b : List Bool) : Bool := pmTab.any fun e => decide (e.1 = b)

/-- **The table is right**: for every pattern of the table, every move the scheduler can force
on the robot -- under the eight frames (no chirality) and under the four rotations
(chirality) -- is a move of the table. -/
theorem pmTab_spec : ∀ e ∈ pmTab, (∀ x ∈ movesF allFrames (cellsOf e.1), x ∈ e.2) ∧
    (∀ x ∈ movesF rotFrames (cellsOf e.1), x ∈ e.2) := by decide

/-! ## The plane step on sets of nodes -/

/-- Lexicographic order on points. -/
def ltP (a b : P) : Bool := decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

def insertP (p : P) : List P → List P
  | [] => [p]
  | q :: l => if p = q then q :: l else if ltP p q then p :: q :: l else q :: insertP p l

/-- The sorted list of the points (without repetition). -/
def sortP : List P → List P
  | [] => []
  | p :: l => insertP p (sortP l)

/-- The combinations of moves, one per robot. -/
def combos : List (List P) → List (List P)
  | [] => [[]]
  | l :: ls => l.flatMap fun m => (combos ls).map fun rest => m :: rest

/-- Do two robots exchange their nodes? -/
def hasSwap : List P → List P → Bool
  | [], _ => false
  | o :: os, n :: ns => (os.zip ns).any (fun q => q.1 == n && q.2 == o) || hasSwap os ns
  | _, _ => false


/-- No two robots exchange their nodes (the robots at the nodes `S` go to `D`). -/
def noSwapB (S D : List P) : Bool :=
  (S.zip D).all fun a => (S.zip D).all fun b => !(decide (a.2 = b.1) && decide (b.2 = a.1)) ||
    decide (a.1 = b.1)

/-- The destinations a robot at `p` may reach in the set `S`. -/
def opts (S : List P) (p : P) : List P := (pm (occ12 S p)).map (p + ·)

/-- The destination lists of the robots of `S` (aligned with `S`), over every choice of the
scheduler. -/
def combosOf (S : List P) : List (List P) := combos (S.map (opts S))

/-- **The successors of the set `S`** (sorted). -/
def psucc (S : List P) : List (List P) := (combosOf S).map sortP

/-- **A step from `S` is safe**: every robot sees a pattern of the table, and no choice of the
scheduler produces a collision or a swap. -/
def stepOK (S : List P) : Bool :=
  S.all (fun p => inTab (occ12 S p)) && (combosOf S).all fun D => decide D.Nodup && noSwapB S D

/-- The nodes of `S` are within a `7 × 7` box. -/
def boxOK (S : List P) : Bool :=
  S.all fun p => S.all fun q => decide (q.1 - p.1 ≤ 6 ∧ p.1 - q.1 ≤ 6 ∧ q.2 - p.2 ≤ 6 ∧ p.2 - q.2 ≤ 6)

/-! ## The travelling triples and the four meetings -/

/-- The four approach states of the macro automaton of the report (Lemma 2), in the absolute
frame of the start: `A` and `B` travel east, `A'` and `B'` travel south. -/
inductive Mac where
  | A | B | A' | B'
  deriving DecidableEq

/-- The direction of travel. -/
def Mac.dir : Mac → P
  | .A => (1, 0)
  | .B => (1, 0)
  | .A' => (0, -1)
  | .B' => (0, -1)

/-- The offset of the triple's anchor from the landmark, across the track. -/
def Mac.base : Mac → P
  | .A => (0, -2)
  | .B => (0, -4)
  | .A' => (0, 0)
  | .B' => (2, 0)

/-- The travelling triple `>`, east (`{(0,0), (0,2), (1,1)}`) or south. -/
def Mac.shape : Mac → List P
  | .A => [(0, 0), (0, 2), (1, 1)]
  | .B => [(0, 0), (0, 2), (1, 1)]
  | .A' => [(0, 0), (2, 0), (1, -1)]
  | .B' => [(0, 0), (2, 0), (1, -1)]

/-- **The travelling configuration**: the landmark at `L`, and the triple `k` steps before the
landmark (its anchor at `L + base - k dir`). -/
def travelSet (m : Mac) (L : P) (k : ℤ) : List P :=
  L :: m.shape.map fun o => L + m.base - (k * m.dir.1, k * m.dir.2) + o

/-- The approach state: the triple four steps before the landmark (relative to the landmark). -/
def Mac.app (m : Mac) : List P := sortP (travelSet m 0 4)

/-- The round at which the meeting ends (the triple is three steps past the new landmark). -/
def Mac.E : Mac → ℕ
  | .A => 7
  | .B => 6
  | .A' => 7
  | .B' => 6

/-- The exits of the meeting: the next approach state and the new landmark (relative to the
old one). -/
def Mac.exits : Mac → List (Mac × P)
  | .A => [(.B', (-3, 0)), (.B, (-2, 1))]
  | .B => [(.A', (0, 0))]
  | .A' => [(.B', (-1, 2)), (.B, (0, 3))]
  | .B' => [(.A, (0, 0))]

/-- The length of a lap: the side of the torus along the direction of travel. -/
def Mac.track (m : Mac) (C R : ℕ) : ℤ :=
  match m with
  | .A => C
  | .B => C
  | .A' => R
  | .B' => R

/-- One full lap along the direction of travel. -/
def Mac.lap (m : Mac) (C R : ℕ) : P := (m.track C R * m.dir.1, m.track C R * m.dir.2)

/-- One step of a meeting, with the visited nodes. -/
def succSV (n : List P × List P) : List (List P × List P) :=
  (psucc n.1).map fun S' => (S', sortP (n.2 ++ S'))

/-- **The meeting from the approach state `m`**, level by level: the configurations (relative to
the landmark) and the nodes visited since the approach, for every choice of the scheduler. -/
def levels (m : Mac) : ℕ → List (List P × List P)
  | 0 => [(m.app, m.app)]
  | j + 1 => (levels m j).flatMap succSV


/-- **The meeting `m` is safe and ends in an exit**: every step before the end is safe (the
patterns are in the table, no collision, no swap) and stays in a `7 × 7` box; at the end every
configuration is a travelling configuration of one of the exits, the triple three steps past
the new landmark. -/
def meetOK (m : Mac) : Bool :=
  (List.range m.E).all (fun j => (levels m j).all fun n => stepOK n.1 && boxOK n.1) &&
  (levels m m.E).all fun n => m.exits.any fun x => sameSet n.1 (travelSet x.1 x.2 (-3))

/-- The missing nodes of a lap: the nodes of the lines of the triple that the travel from the
exit to the next approach does not visit (relative to the landmark). -/
def missing (m : Mac) : List P :=
  m.shape.flatMap fun o => ([-2, -1, 0, 1, 2, 3] : List ℤ).map fun k =>
    m.base + o - (k * m.dir.1, k * m.dir.2)

/-- **Lemma 4 of the report (full laps)**: after a meeting `m` that ends in the exit `x`, every
missing node of the lap was visited by the meeting `m` (on that branch) or is visited by the
next meeting (on every branch). -/
def lapOK (m : Mac) : Bool :=
  (levels m m.E).all fun n => m.exits.all fun x =>
    !sameSet n.1 (travelSet x.1 x.2 (-3)) ||
    (missing x.1).all fun q => decide (q + x.2 ∈ n.2) ||
      (levels x.1 x.1.E).all fun n' => decide (q ∈ n'.2)

theorem meetOK_all : meetOK .A = true ∧ meetOK .B = true ∧ meetOK .A' = true ∧
    meetOK .B' = true := by decide

theorem lapOK_A : lapOK .A = true ∧ lapOK .A' = true := by decide

end MobilityMatters.Theorems.TorusQ4Local
