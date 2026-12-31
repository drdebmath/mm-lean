module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The model of the variant `line` of the family `hybrid-maintenance`

HAND-WRITTEN MODEL (hub task #822, 9 Dec 2026), registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #822); the
generator never writes over this file (it carries no generated banner).

Source: [Nokhanji2023Dynamic] (Nokhanji, Flocchini, Santoro, IJNC 13(1):18-47, 2023), §2.1
(pp. 21-22), §3.1 (pp. 23-27); source contract: hub task #865 (accepted 9 Dec 2026) and the
coordinator's ruling posted on #822 (team = 1; World = (n, start, fault schedule); Solves =
the three DLM constraints plus removal in finite time over every SSYNC fair schedule;
Lemma 2's `n > f` read as part of the goal).

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| infinite triangular lattice, lines `L_y` (p.21) | `Line.Node = ℤ × ℤ`, `Line.Dir`, `Line.Adj` | axial coordinates; `L_y` is the row `y`; `rightup`/`leftup` lie on `L_{y+1}` (p.22, WLOG for one robot) |
| `n` tiles, initially a segment on `L0` (p.21) | `World.n`, `init` | tile `i` posed at `(i, 0)` |
| one robot on a tile; DLR1: on LastNode, the leftmost tile (§3.1 p.23) | `World.start`, `admits` | `admits alg w ↔ w.start = 0`: the paper's start of Theorem 3. NOT FORMALISED: the preprocessing of §4.2.6 (p.39) from any tile; those starts are worlds the model does not admit |
| sense of orientation telling apart the six neighbours (p.22); left/right of `L0` agreed (Assumption p.21) | `Dir` read in the global frame | with one robot its frame is the global one (WLOG p.22) |
| finite automaton (p.21) | `Algo`: `k` states, `δ : Fin k → View → Fin k × Action` | |
| the robot detects whether the tile it is on, nearby, or carrying is faulty (p.22) | `View`: `here`, `nbr` (six neighbours), `carrying`, each `none` (no tile) or the tile's fault flag | "nearby" read as the six neighbours |
| lift, carry at most one tile, place on an empty node, move to a neighbour (§3.1.3) | `Action`, `Config.apply` | a lift with no tile or while carrying, and a place on a tiled node, do nothing |
| faults at any time and place, `f` unbounded, also while carried, several at once (p.22) | `World.failAt : Fin n → Option ℕ` | tile `i` is faulty from round `s` on iff `failAt i = some s`; `f = World.f ≤ n` |
| SSYNC with fairness (p.21) | `act : ℕ → Bool`, `Fair` | one robot: a round activates it or not; fair = active infinitely often |
| DLM (p.22): faulty tiles removed from `L0` within finite time | `Solves`, third part | from some round `T ≥ s` on, the tile is never posed on `L0` (stable reading; Lemma 2.1 gives this stability) |
| (1) Line Maintenance: eventually all non-faulty tiles in one segment of `L0` | `LineOnL0` from some round on | stable reading, as Lemma 2.1 (p.27) |
| (2) Basic Connectivity: at any time the non-faulty tiles are connected in the sub-grid of nodes occupied by robots and tiles | `Connected` at every round | a carried tile sits at the robot's node |
| (3) Collisionless | not stated | vacuous with one robot |
| Lemma 2: `n > f` (p.27) | `w.f < w.n →` inside `Solves` | part of the goal (coordinator note on #822), not an exclusion; (2) is required for every `f` |
| no round bound (survey: time "finite") | `time = 0`, `timeBounded = False` | the library's convention for an unbounded measure; the finite time is inside the goal |

The faulty tile's destination `L1` (Return, p.27) is a property of DLR1, not of DLM: the goal asks
only that it leave `L0`.

## Rows of the variant (`Formalization/Claims/HybridMaintenance/Line.lean`)

| row | source | status |
|---|---|---|
| `obligation_Nokhanji2023Dynamic_line_0` | Theorem 3, p.27 (DLR1, r = 1) | STATED ONLY over `model_line`: `model_line_row0` and `model_line_assumptions` in `Models/Assumptions/Line.lean`; DLR1 not formalised |
| lower bound (Theorem 2, p.23) | trajectory property | WITHHELD: not a bound on `time` (generator correct) |
| optimality `time` | unknown | nothing to state |
| `open_line_hybrid_maintenance_0` | open question | text only (a comment in the claims file) |

## Sanity of the model (this file)

* `Line.w0_admitted`: the world `w0` (one tile, no fault) is admitted.
* `Line.idle_solves_w0`: the robot that never acts solves `w0`.
* `Line.alwaysLift_fails_w0`: a robot that lifts the tile fails `w0` (Line Maintenance).
* `Line.idle_fails_w1`: the idle robot fails `w1` (two tiles, tile 0 faulty at round 0):
  the removal clause bites.
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

namespace Line

/-- A node of the triangular lattice, in axial coordinates: `(x, y)` is on the line `L_y`. -/
abbrev Node := ℤ × ℤ

/-- The six neighbours of a node, in the robot's sense of orientation (p.22). -/
inductive Dir
  | right | rightUp | leftUp | left | leftDown | rightDown
  deriving DecidableEq, Repr

/-- The displacement to the neighbour in a direction. -/
def Dir.vec : Dir → ℤ × ℤ
  | .right => (1, 0)
  | .rightUp => (0, 1)
  | .leftUp => (-1, 1)
  | .left => (-1, 0)
  | .leftDown => (0, -1)
  | .rightDown => (1, -1)

/-- Two nodes are adjacent in the triangular lattice. -/
def Adj (u v : Node) : Prop := ∃ d : Dir, v = u + d.vec

/-- **An instance**: `n` tiles on `L0`, the start tile of the robot, and the fault schedule
(tile `i` becomes faulty at round `s` iff `failAt i = some s`; faults are permanent). -/
structure World where
  n : ℕ
  start : Fin n
  failAt : Fin n → Option ℕ

/-- Tile `i` is faulty at round `t`. -/
def World.faultyAt (w : World) (t : ℕ) (i : Fin w.n) : Bool :=
  match w.failAt i with
  | some s => decide (s ≤ t)
  | none => false

/-- The number `f` of tiles that ever become faulty. -/
def World.f (w : World) : ℕ :=
  (Finset.univ.filter fun i => (w.failAt i).isSome).card

/-- A configuration: the node of every tile (meaningless for the carried one), the tile the
robot carries, and the robot's node. -/
structure Config (n : ℕ) where
  pos : Fin n → Node
  carry : Option (Fin n)
  robot : Node

variable {n : ℕ}

/-- Tile `i` is posed (not carried). -/
def Config.posed (c : Config n) (i : Fin n) : Prop := c.carry ≠ some i

/-- The node where tile `i` is: the robot's node when it is carried. -/
def Config.loc (c : Config n) (i : Fin n) : Node :=
  if c.carry = some i then c.robot else c.pos i

/-- The posed tile on a node, if any. -/
def Config.tileAt (c : Config n) (v : Node) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (c.carry ≠ some i ∧ c.pos i = v)

/-- A node is occupied: the robot or a posed tile is on it. -/
def Config.occupied (c : Config n) (v : Node) : Prop :=
  v = c.robot ∨ ∃ i, c.posed i ∧ c.pos i = v

/-- What the robot sees: for its node and each neighbour, no tile (`none`) or a tile with its
fault flag, and the fault flag of the tile it carries. -/
structure View where
  here : Option Bool
  nbr : Dir → Option Bool
  carrying : Option Bool

/-- The view of the robot at round `t`. -/
def view (w : World) (t : ℕ) (c : Config w.n) : View where
  here := (c.tileAt c.robot).map (w.faultyAt t)
  nbr d := (c.tileAt (c.robot + d.vec)).map (w.faultyAt t)
  carrying := c.carry.map (w.faultyAt t)

/-- The actions of one activation. -/
inductive Action
  | stay
  | move (d : Dir)
  | lift
  | place

/-- An algorithm: a finite automaton with `k` states. -/
structure Algo where
  k : ℕ
  q0 : Fin k
  δ : Fin k → View → Fin k × Action

/-- The effect of an action. -/
def Config.apply (c : Config n) : Action → Config n
  | .stay => c
  | .move d => { c with robot := c.robot + d.vec }
  | .lift =>
    match c.carry, c.tileAt c.robot with
    | none, some i => { c with carry := some i }
    | _, _ => c
  | .place =>
    match c.carry, c.tileAt c.robot with
    | some i, none => { c with carry := none, pos := Function.update c.pos i c.robot }
    | _, _ => c

/-- The start: tile `i` posed at `(i, 0)`, the robot on its start tile. -/
def init (w : World) : Config w.n where
  pos i := (((i : ℕ) : ℤ), 0)
  carry := none
  robot := (((w.start : ℕ) : ℤ), 0)

/-- The run of `alg` on `w` under the activation schedule `act` (SSYNC, one robot). -/
def run (alg : Algo) (w : World) (act : ℕ → Bool) : ℕ → Fin alg.k × Config w.n
  | 0 => (alg.q0, init w)
  | t + 1 =>
    let s := run alg w act t
    if act t then ((alg.δ s.1 (view w t s.2)).1, s.2.apply (alg.δ s.1 (view w t s.2)).2) else s

/-- The SSYNC fairness of one robot: it is activated infinitely often. -/
def Fair (act : ℕ → Bool) : Prop := ∀ t, ∃ t' ≥ t, act t' = true

/-- (2) Basic Connectivity at round `t`. -/
def Connected (w : World) (t : ℕ) (c : Config w.n) : Prop :=
  ∀ i j, w.faultyAt t i = false → w.faultyAt t j = false →
    Relation.ReflTransGen (fun u v => c.occupied u ∧ c.occupied v ∧ Adj u v) (c.loc i) (c.loc j)

/-- (1) The non-faulty tiles are posed on `L0` and form one segment there. -/
def LineOnL0 (w : World) (t : ℕ) (c : Config w.n) : Prop :=
  (∀ i, w.faultyAt t i = false → c.posed i ∧ (c.pos i).2 = 0) ∧
  ∀ i j, w.faultyAt t i = false → w.faultyAt t j = false → ∀ x : ℤ,
    (c.pos i).1 ≤ x → x ≤ (c.pos j).1 →
      ∃ k, w.faultyAt t k = false ∧ c.posed k ∧ c.pos k = (x, 0)

/-- Tile `i` is not posed on `L0`. -/
def OffL0 (c : Config n) (i : Fin n) : Prop := ¬ (c.posed i ∧ (c.pos i).2 = 0)

/-- **Dynamic Line Maintenance** (p.22) for one robot, over every fair SSYNC schedule. -/
def Solves (alg : Algo) (w : World) : Prop :=
  ∀ act : ℕ → Bool, Fair act →
    (∀ t, Connected w t (run alg w act t).2) ∧
    (w.f < w.n →
      (∃ T, ∀ t ≥ T, LineOnL0 w t (run alg w act t).2) ∧
      ∀ i s, w.failAt i = some s → ∃ T ≥ s, ∀ t ≥ T, OffL0 (run alg w act t).2 i)

end Line

open Line in
/-- The **model** of the variant "Line, one agent" of the family `hybrid-maintenance`
([Nokhanji2023Dynamic], Theorem 3): one finite-automaton robot keeps a line of tiles on `L0`
under dynamic faults. See the module docstring for the reading of every assumption. -/
def model_line : Model where
  assumptions := [("agents", "one"), ("structure", "line")]
  World := Line.World
  Algo := Line.Algo
  goal := Line.Solves
  Solves := Line.Solves
  team := fun _ => 1
  size := fun w => w.n
  edges := fun w => w.n - 1
  degree := fun w => min 2 (w.n - 1)
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun alg _ => Nat.clog 2 alg.k
  time := fun _ _ => 0
  admits := fun _ w => w.start.val = 0
  timeBounded := fun _ _ => False

/-- The assumptions of the model are the survey's (`agents = one`, `structure = line`). -/
theorem model_line_assumptions_eq :
    model_line.assumptions = [("agents", "one"), ("structure", "line")] := rfl

/-- The team of the model is one robot. -/
theorem model_line_team (w : model_line.World) : model_line.team w = 1 := rfl

namespace Line

/-- The robot that never acts. -/
def idle : Algo := ⟨1, (0 : Fin 1), fun q _ => (q, .stay)⟩

/-- The robot that always lifts. -/
def alwaysLift : Algo := ⟨1, (0 : Fin 1), fun q _ => (q, .lift)⟩

/-- One tile, no fault. -/
def w0 : World := ⟨1, (0 : Fin 1), fun _ => none⟩

/-- Two tiles, tile `0` faulty from round `0`. -/
def w1 : World := ⟨2, (0 : Fin 2), fun i => if (i : ℕ) = 0 then some 0 else none⟩

/-- The idle robot never changes anything: in every world, under every activation schedule, at every round the run is the initial state `idle.q0` and the initial configuration `init w`. -/
theorem idle_run (w : World) (act : ℕ → Bool) (t : ℕ) : run idle w act t = (idle.q0, init w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, ih]
    cases act t <;> simp [idle, Config.apply]

/-- The world `w0` (one tile, no fault) is admitted by `model_line` for the idle robot: its start tile is `0`. -/
theorem w0_admitted : model_line.admits idle w0 := rfl

/-- Sanity: the idle robot solves `w0` over every fair schedule. Connectivity is trivial with one tile, the tile stays posed on `L0` forming a segment, and no tile ever fails. -/
theorem idle_solves_w0 : model_line.Solves idle w0 := by
  intro act _
  simp only [idle_run]
  refine ⟨fun t i j _ _ => ?_, fun _ => ⟨⟨0, fun t _ => ⟨?_, ?_⟩⟩, ?_⟩⟩
  · have hij : i = j := Fin.ext (by
      have hi := i.isLt; have hj := j.isLt; change _ < 1 at hi hj; omega)
    rw [hij]
  · intro i _
    exact ⟨by simp [Config.posed, init], rfl⟩
  · intro i j _ _ x hi hj
    have hi0 : (i : ℕ) = 0 := by have := i.isLt; change _ < 1 at this; omega
    have hj0 : (j : ℕ) = 0 := by have := j.isLt; change _ < 1 at this; omega
    have hi' : (0 : ℤ) ≤ x := by simpa [init, hi0] using hi
    have hj' : x ≤ 0 := by simpa [init, hj0] using hj
    have hx : x = 0 := le_antisymm hj' hi'
    refine ⟨i, by simp [World.faultyAt, w0], by simp [Config.posed, init], ?_⟩
    simp [init, hx, hi0]
  · intro i s h
    exact absurd h (by simp [w0])

/-- Under the schedule that activates the robot every round, the always-lifting robot carries tile `0` of `w0` at every round `t + 1`. -/
theorem alwaysLift_carry (t : ℕ) :
    (run alwaysLift w0 (fun _ => true) (t + 1)).2.carry = some (0 : Fin 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (run alwaysLift w0 (fun _ => true) (t + 1 + 1)).2 =
        (run alwaysLift w0 (fun _ => true) (t + 1)).2.apply .lift := rfl
    rw [this]
    simp only [Config.apply, ih]
    rfl

/-- Sanity: the always-lifting robot does not solve `w0`. It carries the only non-faulty tile forever, so the tile is never posed on `L0` and Line Maintenance fails. -/
theorem alwaysLift_fails_w0 : ¬ model_line.Solves alwaysLift w0 := by
  intro h
  obtain ⟨_, h2⟩ := h (fun _ => true) (fun t => ⟨t, le_rfl, rfl⟩)
  obtain ⟨⟨T, hT⟩, _⟩ := h2 (by decide)
  have h1 := ((hT (T + 1) (Nat.le_succ T)).1 (0 : Fin 1) rfl).1
  exact h1 (alwaysLift_carry T)

/-- Sanity: the idle robot does not solve `w1`. Tile `0` becomes faulty at round `0` yet stays posed on `L0`, so the removal clause of `Solves` fails. -/
theorem idle_fails_w1 : ¬ model_line.Solves idle w1 := by
  intro h
  obtain ⟨_, h2⟩ := h (fun _ => true) (fun t => ⟨t, le_rfl, rfl⟩)
  obtain ⟨_, h3⟩ := h2 (by decide)
  obtain ⟨T, _, hT⟩ := h3 (0 : Fin 2) 0 rfl
  apply hT T le_rfl
  rw [idle_run]
  exact ⟨by simp [Config.posed, init], rfl⟩

end Line

end MobilityMatters.Survey.HybridMaintenance.Models
