module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Claims.HybridMaintenance.LineMany
public import MobilityMatters.Survey.HybridMaintenance.Models.Line

@[expose] public section

/-!
# The model of the variant `line_many` of the family `hybrid-maintenance`

HAND-WRITTEN MODEL (hub task #823, 9 Dec 2026), to be registered for the generator as an entry
of `HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #823); the
generator never writes over this file (it carries no generated banner). It reuses the lattice
of `Models/Line.lean` (`Line.Node`, `Line.Dir`, `Line.Adj`).

Source: [Nokhanji2023Dynamic] (Nokhanji, Flocchini, Santoro, IJNC 13(1):18-47, 2023), §2.1
(pp. 20-22), Assumption of §2.2 (p.22), §4 (pp. 32-45), Theorem 7 (p.45); source contract: hub
task #866 (accepted 9 Dec 2026) and the coordinator's note on #823 (admits must not restrict the
team; the goal allows the faulty tiles on one or two lines of `L1`; `f < n` is part of the goal).

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| infinite triangular lattice, lines `L_y` (p.20) | `Line.Node`, `Line.Dir`, `Line.Adj` | axial coordinates; `L_y` is the row `y` |
| `n` tiles, initially a segment of `L0` (p.21) | `World.n`, `init` | tile `i` posed at `(i, 0)` |
| `r` robots, `1 ≤ r ≤ n`, on distinct tiles of the line (§4 p.32) | `World.r`, `World.start`, `admits` | `admits alg w ↔ 1 ≤ r ∧ r ≤ n ∧ start injective`: every team is admitted (#866 S4) |
| robots agree on left/right of `L0` (Assumption, p.22); up/down is not assumed (built by DLR, pp.22-23) | `World.mirror`, `World.orient` | each robot's frame is the global one or its mirror image in `L0` (`flipDir`), chosen by the adversary |
| identical finite automata knowing neither `r` nor `n` (p.20, §4.2.6 p.39) | `Algo`: `k` states, `m` messages, one `δ` for all robots, all start in `q0` | |
| Look: tiles (with fault flag) on the own and the six neighbouring nodes, the carried tile, the robots on neighbouring nodes, their state and whether they carry a tile, the messages received (p.21) | `View` | in the robot's own frame |
| Compute: action and a constant-size message to each neighbouring robot (p.21) | `δ : Fin k → View k m → Fin k × Action × (Dir → Option (Fin m))` | |
| a message sent at round `t` is processed at the receiver's next activation (p.21) | `Config.inbox`, `msgPhase` | kept, per direction, until the receiver is next active; a newer message overwrites |
| Move: place, pass to a neighbouring robot, move to a node with no robot, lift (p.21) | `Action`, `tileAct`, `moveTo` | a pass is accepted at once by a robot carrying nothing (the paper: at its next Look). Moves are simultaneous and checked against the round's snapshot (two robots may then collide); tile actions are applied in robot order, a failed precondition is `nil` |
| faults at any time and place, also on carried tiles (p.22) | `World.failAt` | as in `Models/Line.lean` |
| SSYNC with fairness (p.21) | `act : ℕ → Fin r → Bool`, `Fair` | every robot active infinitely often |
| (1) Line Maintenance, (2) Basic Connectivity, (3) Collisionless (p.22) | `Solves` | (2) and (3) at every round; if `f < n` (Lemma 9's "a non-faulty tile is left"), (1) from some round on and every faulty tile stably off `L0` |
| Lemma 9: faulty tiles on one or two lines of `L1` | not required | a property of DLR, allowed by the goal (off `L0`) |
| "a robot stands on or next to a tile" (p.21) | not stated | a constraint on algorithms, as in `Models/Line.lean` |
| no round bound (survey: time "finite") | `time = 0`, `timeBounded = False` | the library's convention; `TimeHolds M .finite = True` |

## Rows of the variant (`Formalization/Claims/HybridMaintenance/LineMany.lean`)

| row | source | Lean | status |
|---|---|---|---|
| `obligation_Nokhanji2023Dynamic_line_many_0` | Theorem 7, p.45 (DLR, any `r`) | `model_line_many_row0`, `model_line_many_assumptions`, `model_line_many_row0_iff` | STATED ONLY: DLR is not formalised |
| optimality `time` | unknown | none | nothing to state |
| `open_line_many_hybrid_maintenance_0` | open question (§5 p.45) | none | text only (a comment in the claims file) |

## Sanity of the model (this file)

* `LineMany.admits_iff`, `LineMany.admits_every_team`: every team `1 ≤ r ≤ n` is admitted.
* `LineMany.idle_solves_faultfree`: the robots that never act solve every admitted world without
  faults, for every team (`idle_solves_wTeam`).
* `LineMany.alwaysLift_fails_w0`: robots that lift fail `w0` (one tile, one robot, no fault).
* `LineMany.idle_fails_w1`: the idle robots fail `w1` (tile 0 faulty at round 0): the removal
  clause bites.
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

namespace LineMany

open Line (Node Dir Adj)

/-- The mirror image of a direction in the line `L0`: left and right are kept, up and down are
swapped. -/
def flipDir : Dir → Dir
  | .right => .right
  | .rightUp => .rightDown
  | .leftUp => .leftDown
  | .left => .left
  | .leftDown => .leftUp
  | .rightDown => .rightUp

/-- The opposite direction. -/
def oppDir : Dir → Dir
  | .right => .left
  | .rightUp => .leftDown
  | .leftUp => .rightDown
  | .left => .right
  | .leftDown => .rightUp
  | .rightDown => .leftUp

/-- Adjacency on `Node` is symmetric: if `u` is adjacent to `v` via some direction, then `v` is adjacent to `u` via the opposite direction `oppDir`. The hypothesis `h : Adj u v` is the only input; no condition on `u` or `v` beyond being nodes. -/
theorem adj_symm {u v : Node} (h : Adj u v) : Adj v u := by
  unfold Line.Adj at h ⊢
  obtain ⟨d, rfl⟩ := h
  refine ⟨oppDir d, ?_⟩
  cases d <;> ext <;> simp [oppDir, Line.Dir.vec]

/-- **An instance**: `n` tiles on `L0`, `r` robots with their start tiles and their frames
(`mirror j`: robot `j` sees up and down swapped), and the fault schedule. -/
structure World where
  n : ℕ
  r : ℕ
  start : Fin r → Fin n
  mirror : Fin r → Bool
  failAt : Fin n → Option ℕ

/-- The global direction of the local direction `d` of robot `j`. -/
def World.orient (w : World) (j : Fin w.r) (d : Dir) : Dir :=
  if w.mirror j then flipDir d else d

/-- Tile `i` is faulty at round `t`. -/
def World.faultyAt (w : World) (t : ℕ) (i : Fin w.n) : Bool :=
  match w.failAt i with
  | some s => decide (s ≤ t)
  | none => false

/-- The number `f` of tiles that ever become faulty. -/
def World.f (w : World) : ℕ :=
  (Finset.univ.filter fun i => (w.failAt i).isSome).card

/-- A configuration: the node of every tile (meaningless for a carried one), the tile each robot
carries, the node of each robot, and its received messages (by the global direction of the
sender). -/
structure Config (n r m : ℕ) where
  pos : Fin n → Node
  carry : Fin r → Option (Fin n)
  robot : Fin r → Node
  inbox : Fin r → Dir → Option (Fin m)

variable {n r m : ℕ}

/-- Tile `i` is posed (no robot carries it). -/
def Config.posed (c : Config n r m) (i : Fin n) : Prop := ∀ j, c.carry j ≠ some i

/-- The robot carrying tile `i`, if any. -/
def Config.carrierOf (c : Config n r m) (i : Fin n) : Option (Fin r) :=
  (List.finRange r).find? fun j => decide (c.carry j = some i)

/-- The node where tile `i` is: its carrier's node when it is carried. -/
def Config.loc (c : Config n r m) (i : Fin n) : Node :=
  match c.carrierOf i with
  | some j => c.robot j
  | none => c.pos i

/-- The posed tile on a node, if any. -/
def Config.tileAt (c : Config n r m) (v : Node) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide ((∀ j, c.carry j ≠ some i) ∧ c.pos i = v)

/-- A robot on a node, if any. -/
def Config.robotAt (c : Config n r m) (v : Node) : Option (Fin r) :=
  (List.finRange r).find? fun j => decide (c.robot j = v)

/-- A node is occupied: a robot or a posed tile is on it. -/
def Config.occupied (c : Config n r m) (v : Node) : Prop :=
  (∃ j, c.robot j = v) ∨ ∃ i, c.posed i ∧ c.pos i = v

/-- What a robot sees, in its own frame: the tile on its node, the tile it carries, the tile and
the robot (state, carrying or not) on each neighbouring node, and the messages received. -/
structure View (k m : ℕ) where
  here : Option Bool
  carrying : Option Bool
  nbrTile : Dir → Option Bool
  nbrRobot : Dir → Option (Fin k × Bool)
  inbox : Dir → Option (Fin m)

/-- The actions of one activation (p.21). -/
inductive Action
  | stay
  | move (d : Dir)
  | lift
  | place
  | pass (d : Dir)

/-- An algorithm: one finite automaton with `k` states and `m` messages, run by every robot. -/
structure Algo where
  k : ℕ
  m : ℕ
  q0 : Fin k
  δ : Fin k → View k m → Fin k × Action × (Dir → Option (Fin m))

/-- The state of a run: the automaton state of every robot and the configuration. -/
abbrev State (alg : Algo) (w : World) := (Fin w.r → Fin alg.k) × Config w.n w.r alg.m

/-- The view of robot `j` at round `t`. -/
def view (alg : Algo) (w : World) (t : ℕ) (s : State alg w) (j : Fin w.r) : View alg.k alg.m where
  here := (s.2.tileAt (s.2.robot j)).map (w.faultyAt t)
  carrying := (s.2.carry j).map (w.faultyAt t)
  nbrTile d := (s.2.tileAt (s.2.robot j + (w.orient j d).vec)).map (w.faultyAt t)
  nbrRobot d := (s.2.robotAt (s.2.robot j + (w.orient j d).vec)).map
    fun j' => (s.1 j', (s.2.carry j').isSome)
  inbox d := s.2.inbox j (w.orient j d)

/-- The decision of robot `j` at round `t`. -/
def decision (alg : Algo) (w : World) (t : ℕ) (s : State alg w) (j : Fin w.r) :
    Fin alg.k × Action × (Dir → Option (Fin alg.m)) :=
  alg.δ (s.1 j) (view alg w t s j)

/-- The tile action of robot `j` (lift, place, pass); other actions leave the tiles. -/
def tileAct (w : World) (c : Config w.n w.r m) (j : Fin w.r) : Action → Config w.n w.r m
  | .lift =>
    match c.carry j, c.tileAt (c.robot j) with
    | none, some i => { c with carry := Function.update c.carry j (some i) }
    | _, _ => c
  | .place =>
    match c.carry j, c.tileAt (c.robot j) with
    | some i, none =>
      { c with carry := Function.update c.carry j none, pos := Function.update c.pos i (c.robot j) }
    | _, _ => c
  | .pass d =>
    match c.carry j, c.robotAt (c.robot j + (w.orient j d).vec) with
    | some i, some j' =>
      if c.carry j' = none then
        { c with carry := Function.update (Function.update c.carry j none) j' (some i) }
      else c
    | _, _ => c
  | _ => c

/-- The node robot `j` moves to: the neighbour in its direction if no robot is there. -/
def moveTo (w : World) (c : Config w.n w.r m) (j : Fin w.r) : Action → Node
  | .move d =>
    if (c.robotAt (c.robot j + (w.orient j d).vec)).isSome then c.robot j
    else c.robot j + (w.orient j d).vec
  | _ => c.robot j

/-- One step of the tile phase: robot `j` performs its tile action if it is active. -/
def tileStep (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w)
    (c : Config w.n w.r alg.m) (j : Fin w.r) : Config w.n w.r alg.m :=
  if act t j then tileAct w c j (decision alg w t s j).2.1 else c

/-- The tile phase of round `t`: the tile actions in robot order. -/
def tilePhase (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w) :
    Config w.n w.r alg.m :=
  (List.finRange w.r).foldl (tileStep alg w act t s) s.2

/-- The move phase of round `t`: simultaneous moves, checked against the snapshot. -/
def movePhase (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w) :
    Fin w.r → Node :=
  fun j => if act t j then moveTo w s.2 j (decision alg w t s j).2.1 else s.2.robot j

/-- The message robot `j` receives at round `t` from the neighbour in global direction `g`. -/
def incoming (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w)
    (j : Fin w.r) (g : Dir) : Option (Fin alg.m) :=
  match s.2.robotAt (s.2.robot j + g.vec) with
  | some j' => if act t j' then (decision alg w t s j').2.2 (w.orient j' (oppDir g)) else none
  | none => none

/-- The messages after round `t`: the new ones, and the old ones of robots not active. -/
def msgPhase (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w) :
    Fin w.r → Dir → Option (Fin alg.m) :=
  fun j g => match incoming alg w act t s j g with
    | some x => some x
    | none => if act t j then none else s.2.inbox j g

/-- The automaton states after round `t`. -/
def statePhase (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w) :
    Fin w.r → Fin alg.k :=
  fun j => if act t j then (decision alg w t s j).1 else s.1 j

/-- One SSYNC round. -/
def step (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State alg w) :
    State alg w :=
  (statePhase alg w act t s,
    { tilePhase alg w act t s with
      robot := movePhase alg w act t s
      inbox := msgPhase alg w act t s })

/-- The start: tile `i` posed at `(i, 0)`, robot `j` on its start tile, no message. -/
def init (alg : Algo) (w : World) : Config w.n w.r alg.m where
  pos i := (((i : ℕ) : ℤ), 0)
  carry _ := none
  robot j := (((w.start j : ℕ) : ℤ), 0)
  inbox _ _ := none

/-- The run of `alg` on `w` under the activation schedule `act`. -/
def run (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) : ℕ → State alg w
  | 0 => (fun _ => alg.q0, init alg w)
  | t + 1 => step alg w act t (run alg w act t)

/-- SSYNC fairness: every robot is activated infinitely often. -/
def Fair {r : ℕ} (act : ℕ → Fin r → Bool) : Prop := ∀ j t, ∃ t' ≥ t, act t' j = true

/-- (3) Collisionless: no two robots on the same node. -/
def Collisionless (c : Config n r m) : Prop := ∀ j j', c.robot j = c.robot j' → j = j'

/-- (2) Basic Connectivity at round `t`. -/
def Connected (w : World) (t : ℕ) (c : Config w.n w.r m) : Prop :=
  ∀ i j, w.faultyAt t i = false → w.faultyAt t j = false →
    Relation.ReflTransGen (fun u v => c.occupied u ∧ c.occupied v ∧ Adj u v) (c.loc i) (c.loc j)

/-- (1) The non-faulty tiles are posed on `L0` and form one segment there. -/
def LineOnL0 (w : World) (t : ℕ) (c : Config w.n w.r m) : Prop :=
  (∀ i, w.faultyAt t i = false → c.posed i ∧ (c.pos i).2 = 0) ∧
  ∀ i j, w.faultyAt t i = false → w.faultyAt t j = false → ∀ x : ℤ,
    (c.pos i).1 ≤ x → x ≤ (c.pos j).1 →
      ∃ k, w.faultyAt t k = false ∧ c.posed k ∧ c.pos k = (x, 0)

/-- Tile `i` is not posed on `L0`. -/
def OffL0 (c : Config n r m) (i : Fin n) : Prop := ¬ (c.posed i ∧ (c.pos i).2 = 0)

/-- **Dynamic Line Maintenance** (p.22) by `r` robots, over every fair SSYNC schedule. -/
def Solves (alg : Algo) (w : World) : Prop :=
  ∀ act : ℕ → Fin w.r → Bool, Fair act →
    (∀ t, Collisionless (run alg w act t).2) ∧
    (∀ t, Connected w t (run alg w act t).2) ∧
    (w.f < w.n →
      (∃ T, ∀ t ≥ T, LineOnL0 w t (run alg w act t).2) ∧
      ∀ i s, w.failAt i = some s → ∃ T ≥ s, ∀ t ≥ T, OffL0 (run alg w act t).2 i)

end LineMany

open LineMany in
/-- The **model** of the variant "Line, any number of agents, common direction" of the family
`hybrid-maintenance` ([Nokhanji2023Dynamic], Theorem 7): `r` identical finite-automaton robots,
`1 ≤ r ≤ n`, agreeing on left/right only, keep a line of tiles on `L0` under dynamic faults.
See the module docstring for the reading of every assumption. -/
def model_line_many : Model where
  assumptions := [("agents", "any"), ("orientation", "direction"), ("structure", "line")]
  World := LineMany.World
  Algo := LineMany.Algo
  goal := LineMany.Solves
  Solves := LineMany.Solves
  team := fun w => w.r
  size := fun w => w.n
  edges := fun w => w.n - 1
  degree := fun w => min 2 (w.n - 1)
  agents := fun _ => 0
  colours := fun _ => 0
  bits := fun alg _ => Nat.clog 2 alg.k
  time := fun _ _ => 0
  admits := fun _ w => 1 ≤ w.r ∧ w.r ≤ w.n ∧ Function.Injective w.start
  timeBounded := fun _ _ => False
  teamAt := fun _ w => w.r

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_line_many_assumptions :
    model_line_many.assumptions = Claims.hybrid_maintenance.assumptions_line_many := rfl

/-- **Row R1 over the model** ([Nokhanji2023Dynamic] Theorem 7, p.45): one finite automaton
admits a world and solves Dynamic Line Maintenance on every admitted world, i.e. for every team
`1 ≤ r ≤ n`, every start, every frame, every fault schedule and every fair SSYNC schedule.
STATED ONLY: algorithm DLR is not formalised. -/
def model_line_many_row0 : Prop :=
  Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_many_0 model_line_many
    model_line_many_assumptions

/-- The row says exactly: one algorithm admits a world and solves every admitted world. -/
theorem model_line_many_row0_iff :
    model_line_many_row0 ↔ ∃ alg : model_line_many.Algo,
      (∃ w, model_line_many.admits alg w) ∧
      ∀ w, model_line_many.admits alg w → model_line_many.Solves alg w := by
  simp only [model_line_many_row0, Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_many_0,
    Claim, Bound.holds, TimeHolds, true_and]

namespace LineMany

open Line (Node Dir Adj)

/-- The admitted worlds: every team `1 ≤ r ≤ n` on distinct start tiles (#866 S4). -/
theorem admits_iff (alg : Algo) (w : World) :
    model_line_many.admits alg w ↔ 1 ≤ w.r ∧ w.r ≤ w.n ∧ Function.Injective w.start := Iff.rfl

/-- `n` tiles, the robots on the tiles `0, …, r - 1`, the global frame, no fault. -/
def wTeam (n r : ℕ) (h : r ≤ n) : World :=
  ⟨n, r, fun j => ⟨j, lt_of_lt_of_le j.isLt h⟩, fun _ => false, fun _ => none⟩

/-- Every team size is admitted on the witness world `wTeam n r h`. Given `1 ≤ r` and `h : r ≤ n`, the world `wTeam n r h` places `r` robots on the distinct tiles `0, ..., r - 1` with the global frame and no faults, so `model_line_many.admits alg (wTeam n r h)` holds for every algorithm `alg` by `admits_iff`: the team bounds and injectivity of `wTeam`'s `start`. -/
theorem admits_every_team (alg : Algo) (n r : ℕ) (h1 : 1 ≤ r) (h : r ≤ n) :
    model_line_many.admits alg (wTeam n r h) := by
  refine (admits_iff alg _).2 ⟨h1, h, ?_⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  exact Fin.ext hv

/-- The robots that never act. -/
def idle : Algo := ⟨1, 0, (0 : Fin 1), fun q _ => (q, .stay, fun _ => none)⟩

/-- The robots that always lift. -/
def alwaysLift : Algo := ⟨1, 0, (0 : Fin 1), fun q _ => (q, .lift, fun _ => none)⟩

/-- One tile, one robot, no fault. -/
def w0 : World := ⟨1, 1, fun _ => 0, fun _ => false, fun _ => none⟩

/-- Two tiles, one robot, tile `0` faulty from round `0`. -/
def w1 : World := ⟨2, 1, fun _ => 0, fun _ => false, fun i => if (i : ℕ) = 0 then some 0 else none⟩

/-- The tile phase of an idle run changes nothing. For any world `w`, schedule `act`, round `t` and state `s : State idle w`, `tilePhase idle w act t s = s.2`: `idle` always decides `.stay`, so each `tileStep` is the identity on the configuration, whether or not the robot is active. -/
theorem idle_tilePhase (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State idle w) :
    tilePhase idle w act t s = s.2 := by
  unfold tilePhase
  suffices h : ∀ (l : List (Fin w.r)) c, l.foldl (tileStep idle w act t s) c = c from h _ _
  intro l
  induction l with
  | nil => intro c; rfl
  | cons a l ih =>
    intro c
    rw [List.foldl_cons, ih]
    unfold tileStep
    split <;> rfl

/-- The move phase of an idle run changes no robot position. For any world `w`, schedule `act`, round `t` and state `s : State idle w`, `movePhase idle w act t s = s.2.robot`: `idle` always decides `.stay`, so `moveTo` returns the robot's current node whether or not it is active. -/
theorem idle_movePhase (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (s : State idle w) :
    movePhase idle w act t s = s.2.robot := by
  funext j
  unfold movePhase
  split <;> rfl

/-- The idle run stays at its initial configuration forever. For any world `w`, schedule `act` and round `t`, the tile positions, carried tiles and robot nodes of `run idle w act t` are exactly those of `init idle w`, by induction on `t` using `idle_tilePhase` and `idle_movePhase`. -/
theorem idle_run (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) :
    (run idle w act t).2.pos = (init idle w).pos ∧ (run idle w act t).2.carry = (init idle w).carry ∧
      (run idle w act t).2.robot = (init idle w).robot := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg Config.pos (idle_tilePhase w act t (run idle w act t))).trans h1
    · exact (congrArg Config.carry (idle_tilePhase w act t (run idle w act t))).trans h2
    · exact (idle_movePhase w act t (run idle w act t)).trans h3

/-- When no robot carries anything, a tile is located at its posed position. If `h : ∀ j, c.carry j = none`, then `c.carrierOf i = none` for every tile `i`, so `c.loc i` falls back to `c.pos i`. -/
theorem loc_of_carry_none (c : Config n r m) (h : ∀ j, c.carry j = none) (i : Fin n) :
    c.loc i = c.pos i := by
  have hc : c.carrierOf i = none := by
    unfold Config.carrierOf
    rw [List.find?_eq_none]
    intro j _
    simp [h j]
  unfold Config.loc
  rw [hc]

/-- A reflexive-transitive chain can be reversed when the relation is symmetric. If `hs : ∀ u v, R u v → R v u` and `h : Relation.ReflTransGen R a b`, then `Relation.ReflTransGen R b a`, by induction on `h`, using `hs` on each step. -/
theorem rtg_symm {α : Type} {R : α → α → Prop} (hs : ∀ u v, R u v → R v u) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

/-- Two points of `L0` below `N` are joined by a chain along `L0`. If `hP` says `P ((x : ℤ), 0)` for every `x : ℕ` with `x < N`, then for `a b : ℕ` with `ha : a < N` and `hb : b < N` there is a `Relation.ReflTransGen` chain from `((a : ℤ), 0)` to `((b : ℤ), 0)` in `fun u v => P u ∧ P v ∧ Adj u v`, moving by `.right` steps from the smaller index to the larger, and reversing with `rtg_symm` and `adj_symm` when `b ≤ a`. -/
theorem path_L0 {N : ℕ} (P : Node → Prop) (hP : ∀ x : ℕ, x < N → P ((x : ℤ), 0)) (a b : ℕ)
    (ha : a < N) (hb : b < N) :
    Relation.ReflTransGen (fun u v => P u ∧ P v ∧ Adj u v) ((a : ℤ), 0) ((b : ℤ), 0) := by
  have hsymm : ∀ u v, (P u ∧ P v ∧ Adj u v) → (P v ∧ P u ∧ Adj v u) :=
    fun _ _ h => ⟨h.2.1, h.1, adj_symm h.2.2⟩
  have hup : ∀ a b, a ≤ b → b < N →
      Relation.ReflTransGen (fun u v => P u ∧ P v ∧ Adj u v) ((a : ℤ), 0) ((b : ℤ), 0) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact Relation.ReflTransGen.refl
    | succ b _ ih =>
      intro hb
      have hadj : Adj ((b : ℤ), 0) (((b + 1 : ℕ) : ℤ), 0) := by
        unfold Line.Adj
        exact ⟨.right, by ext <;> simp [Line.Dir.vec]⟩
      exact Relation.ReflTransGen.tail (ih (by omega)) ⟨hP b (by omega), hP (b + 1) hb, hadj⟩
  rcases le_total a b with h | h
  · exact hup a b h hb
  · exact rtg_symm hsymm (hup b a h ha)

/-- **A solver on every fault-free admitted world**: the idle robots, for every team. -/
theorem idle_solves_faultfree (w : World) (hadm : model_line_many.admits idle w)
    (hf : ∀ i, w.failAt i = none) : model_line_many.Solves idle w := by
  obtain ⟨_, _, hinj⟩ := hadm
  intro act _
  have hfa : ∀ t i, w.faultyAt t i = false := fun t i => by simp [World.faultyAt, hf i]
  have hcn : ∀ t j, (run idle w act t).2.carry j = none := fun t j => by
    rw [(idle_run w act t).2.1]; rfl
  have hposed : ∀ t i, (run idle w act t).2.posed i := fun t i => by
    unfold Config.posed; intro j; rw [hcn t j]; simp
  refine ⟨fun t => ?_, fun t => ?_, fun _ => ⟨⟨0, fun t _ => ?_⟩, fun i s h => ?_⟩⟩
  · intro j j' h
    rw [(idle_run w act t).2.2] at h
    apply hinj
    have := congrArg Prod.fst h
    simp only [init] at this
    exact Fin.ext (by omega)
  · intro i j _ _
    rw [loc_of_carry_none _ (hcn t) i, loc_of_carry_none _ (hcn t) j, (idle_run w act t).1]
    show Relation.ReflTransGen _ (((i : ℕ) : ℤ), 0) (((j : ℕ) : ℤ), 0)
    refine path_L0 (N := w.n) _ (fun x hx => Or.inr ⟨⟨x, hx⟩, hposed t _, ?_⟩) i j i.isLt j.isLt
    rw [(idle_run w act t).1]
    rfl
  · unfold LineOnL0
    refine ⟨fun i _ => ⟨hposed t i, ?_⟩, fun i j _ _ x hi hj => ?_⟩
    · rw [(idle_run w act t).1]; rfl
    · rw [(idle_run w act t).1] at hi hj
      simp only [init] at hi hj
      have hjn := j.isLt
      refine ⟨⟨x.toNat, by omega⟩, hfa t _, hposed t _, ?_⟩
      rw [(idle_run w act t).1]
      exact Prod.ext (by simp only [init]; omega) rfl
  · rw [hf i] at h
    cases h

/-- The idle robots solve `wTeam` for every team. Given `h1 : 1 ≤ r` and `h : r ≤ n`, `wTeam n r h` is admitted by `idle` (`admits_every_team`) and is fault-free, so `idle_solves_faultfree` gives `model_line_many.Solves idle (wTeam n r h)`. -/
theorem idle_solves_wTeam (n r : ℕ) (h1 : 1 ≤ r) (h : r ≤ n) :
    model_line_many.admits idle (wTeam n r h) ∧ model_line_many.Solves idle (wTeam n r h) :=
  ⟨admits_every_team idle n r h1 h,
    idle_solves_faultfree _ (admits_every_team idle n r h1 h) (fun _ => rfl)⟩

/-- `w0` (one tile, one robot on tile `0`, the global frame, no fault) is admitted by `idle`: the bounds are `1 ≤ 1 ≤ 1` and `w0`'s `start` is injective on `Fin 1`, by `admits_iff`. -/
theorem w0_admitted : model_line_many.admits idle w0 := by
  refine (admits_iff _ _).2 ⟨le_rfl, le_rfl, ?_⟩
  intro a b _
  have ha := a.isLt
  have hb := b.isLt
  change (a : ℕ) < 1 at ha
  change (b : ℕ) < 1 at hb
  exact Fin.ext (by omega)

/-- Under the constantly active schedule, `alwaysLift` has tile `0` in hand after every positive round on `w0`. For every `t`, `(run alwaysLift w0 (fun _ _ => true) (t + 1)).2.carry (0 : Fin 1) = some (0 : Fin 1)`: the first lift picks up tile `0` at `(0, 0)`, and further lifts are no-ops while it is carried. -/
theorem alwaysLift_carry (t : ℕ) :
    (run alwaysLift w0 (fun _ _ => true) (t + 1)).2.carry (0 : Fin 1) = some (0 : Fin 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (run alwaysLift w0 (fun _ _ => true) (t + 1 + 1)).2.carry =
        (tileAct w0 (run alwaysLift w0 (fun _ _ => true) (t + 1)).2 (0 : Fin 1) .lift).carry := rfl
    rw [e]
    generalize (run alwaysLift w0 (fun _ _ => true) (t + 1)).2 = c at ih ⊢
    simp only [tileAct, ih]
    rfl

/-- `alwaysLift` does not solve `w0`. On `w0`, `f = 0 < 1 = n`, so `Solves` would require the non-faulty tiles eventually to be posed on `L0` (`LineOnL0`); but `alwaysLift_carry` shows tile `0` is carried at every positive round, hence never posed, contradicting that eventual clause. -/
theorem alwaysLift_fails_w0 : ¬ model_line_many.Solves alwaysLift w0 := by
  intro h
  obtain ⟨_, _, h2⟩ := h (fun _ _ => true) (fun _ t => ⟨t, le_rfl, rfl⟩)
  obtain ⟨⟨T, hT⟩, _⟩ := h2 (by decide)
  have h1 := ((hT (T + 1) (Nat.le_succ T)).1 (0 : Fin 1) rfl).1
  exact h1 (0 : Fin 1) (alwaysLift_carry T)

theorem idle_fails_w1 : ¬ model_line_many.Solves idle w1 := by
  intro h
  obtain ⟨_, _, h2⟩ := h (fun _ _ => true) (fun _ t => ⟨t, le_rfl, rfl⟩)
  obtain ⟨_, h3⟩ := h2 (by decide)
  obtain ⟨T, _, hT⟩ := h3 (0 : Fin 2) 0 rfl
  apply hT T le_rfl
  refine ⟨?_, ?_⟩
  · unfold Config.posed
    intro j
    rw [(idle_run w1 (fun _ _ => true) T).2.1]
    simp [init]
  · rw [(idle_run w1 (fun _ _ => true) T).1]
    rfl

end LineMany

end MobilityMatters.Survey.HybridMaintenance.Models
