module

public import MobilityMatters.Formalization.Framework.Core
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The model of the variant `tree` of the family `hybrid-maintenance`

HAND-WRITTEN MODEL (hub task #825, 9 Dec 2026), to be registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #825); the
generator never writes over this file (it carries no generated banner).

Source: [Wang2026Tree] (CIST 124), §2.1 (p.3), §2.2 (pp.3-4), §3 (pp.4-7); source contract: hub
task #868 (accepted 9 Dec 2026) and the coordinator's requirements posted on #825 (team = agents
= 1; World = (initial tree `T(0)` on the triangular grid, start vertex, fault schedule); the robot
detects faults only on the tile it stands on or carries; Solves = Connectivity at every time and,
within finite time after the last fault, every faulty tile discarded and the non-faulty tiles
acyclic).

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| infinite triangular grid `G = (V, E)` (p.3) | `Tree.Node = ℤ × ℤ`, `Tree.Dir`, `Tree.Grid` | axial coordinates; `Grid` is the 6-regular lattice graph |
| six neighbours `U, UR, RD, D, LD, LU` in clockwise order, sense of direction (p.3) | `Dir.up … Dir.leftUp`, read in the global frame | with one robot its frame is the global one |
| `n ≥ 1` tiles at distinct vertices, `T(0)` connected and acyclic (p.3) | `World.n`, `World.init`, `admits` | `admits alg w ↔ init injective ∧ (tileGraph w.init).IsTree`; `n ≥ 1` from `start : Fin n` |
| robot initially on an arbitrary vertex of `T(0)` (p.3) | `World.start` | every start tile is admitted |
| finite automaton, no knowledge of the structure, perceives only its immediate surroundings (p.3) | `Algo`: `k` states, `δ : Fin k → View → Fin k × Action` | |
| detects whether the tile it is on (or carrying) is faulty (p.3); no other fault information (contract #868) | `View`: `here`, `carrying` carry the fault flag; `nbr` only whether a posed tile is on each neighbour | |
| lift one tile, carry it, place it on an unoccupied node, dispose of it on an unoccupied node (p.3) | `Action`, `Config.apply` | a lift with no tile or while carrying, a place or discard on a node with a posed tile, do nothing |
| discarded = removed from the structure, for good (p.3) | `Config.gone` | a discarded tile occupies no node and never comes back |
| faults at any time and place, unbounded in number, also while carried, several at once (p.3) | `World.failAt : Fin n → Option ℕ` | tile `i` is faulty from round `s` on iff `failAt i = some s`; faults are permanent, so there is a last fault |
| no scheduler named, one robot, time `t` (p.3) | `run`: one action per round | |
| Connectivity: `∀ t, T*(t) = r(t) ∪ T(t)` connected (p.3) | `Connected` at every round | `T(t)` = the posed tiles (faulty ones included until discarded) |
| "remove any faulty tile and rearrange the other ones so that within finite time they restore an acyclic configuration" (p.3) | `Solves`, parts 2 and 3 | a discarded tile is faulty; from some round `T` on every faulty tile is discarded, every non-faulty tile is posed and the posed non-faulty tiles are acyclic (stable reading: it can only hold after the last fault, as the proof of Theorem 1, p.4, says) |
| no round bound (survey: time "finite") | `time = 0`, `timeBounded = False` | the library's convention for an unbounded measure; the finite time is inside the goal |

## Rows of the variant (`Formalization/Claims/HybridMaintenance/Tree.lean`)

| row | source | status |
|---|---|---|
| `obligation_Wang2026Tree_tree_0` | Theorem 2, p.7 (algorithm DTM) | STATED ONLY over `model_tree`: `model_tree_row0` and `model_tree_assumptions` in `Models/Assumptions/Tree.lean`; DTM not formalised (the paper omits its correctness proofs, p.2) |
| lower bound (Theorem 1, p.4) | trajectory property | WITHHELD: not a bound on `time` (generator correct) |
| optimality `time` | unknown | nothing to state |
| `open_tree_hybrid_maintenance_0/1/2` | open questions | text only (a comment in the claims file) |

## Sanity of the model (this file)

* `Tree.w0_admitted`, `Tree.w1_admitted`: one tile, no fault / faulty from round 0; both admitted.
* `Tree.idle_solves_w0`: the robot that never acts solves `w0`.
* `Tree.alwaysLift_fails_w0`: a robot that lifts the tile and keeps it fails `w0`.
* `Tree.idle_fails_w1`: the idle robot fails `w1`: the discard clause bites.
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

namespace Tree

/-- A node of the triangular grid, in axial coordinates. -/
abbrev Node := ℤ × ℤ

/-- The six neighbours of a node, in the robot's clockwise order (p.3). -/
inductive Dir
  | up | upRight | rightDown | down | leftDown | leftUp
  deriving DecidableEq, Repr

/-- The displacement to the neighbour in a direction. -/
def Dir.vec : Dir → ℤ × ℤ
  | .up => (0, 1)
  | .upRight => (1, 0)
  | .rightDown => (1, -1)
  | .down => (0, -1)
  | .leftDown => (-1, 0)
  | .leftUp => (-1, 1)

/-- One step of the grid. -/
def Step (u v : Node) : Prop := ∃ d : Dir, v = u + d.vec

/-- The infinite triangular grid `G` (p.3). -/
def Grid : SimpleGraph Node := SimpleGraph.fromRel Step

/-- The graph of the tiles at positions `p`: the subgraph of `G` they induce (for injective `p`). -/
def tileGraph {n : ℕ} (p : Fin n → Node) : SimpleGraph (Fin n) := Grid.comap p

/-- **An instance**: `n` tiles at their initial nodes `init` (`T(0)`), the start tile of the
robot, and the fault schedule (tile `i` is faulty from round `s` on iff `failAt i = some s`). -/
structure World where
  n : ℕ
  init : Fin n → Node
  start : Fin n
  failAt : Fin n → Option ℕ

/-- Tile `i` is faulty at round `t`. -/
def World.faultyAt (w : World) (t : ℕ) (i : Fin w.n) : Bool :=
  match w.failAt i with
  | some s => decide (s ≤ t)
  | none => false

/-- A configuration: the node of every tile (meaningless for a carried or discarded one), the
tile the robot carries, the discarded tiles, and the robot's node. -/
structure Config (n : ℕ) where
  pos : Fin n → Node
  carry : Option (Fin n)
  gone : Fin n → Bool
  robot : Node

variable {n : ℕ}

/-- Tile `i` is posed: neither lifted nor discarded. -/
def Config.posed (c : Config n) (i : Fin n) : Prop := c.carry ≠ some i ∧ c.gone i = false

/-- The posed tile on a node, if any. -/
def Config.tileAt (c : Config n) (v : Node) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (c.carry ≠ some i ∧ c.gone i = false ∧ c.pos i = v)

/-- A node of `T*(t) = r(t) ∪ T(t)`: the robot's node or the node of a posed tile. -/
def Config.occupied (c : Config n) (v : Node) : Prop :=
  v = c.robot ∨ ∃ i, c.posed i ∧ c.pos i = v

/-- What the robot sees: the fault flag of the posed tile on its node (`none`: no tile), whether
a posed tile is on each neighbour, and the fault flag of the tile it carries. -/
structure View where
  here : Option Bool
  nbr : Dir → Bool
  carrying : Option Bool

/-- The view of the robot at round `t`. -/
def view (w : World) (t : ℕ) (c : Config w.n) : View where
  here := (c.tileAt c.robot).map (w.faultyAt t)
  nbr d := (c.tileAt (c.robot + d.vec)).isSome
  carrying := c.carry.map (w.faultyAt t)

/-- The actions of one round. -/
inductive Action
  | stay
  | move (d : Dir)
  | lift
  | place
  | discard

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
  | .discard =>
    match c.carry, c.tileAt c.robot with
    | some i, none => { c with carry := none, gone := Function.update c.gone i true }
    | _, _ => c

/-- The start: the tiles of `T(0)` posed, the robot on its start tile. -/
def init (w : World) : Config w.n where
  pos := w.init
  carry := none
  gone := fun _ => false
  robot := w.init w.start

/-- The run of `alg` on `w`: one action per round. -/
def run (alg : Algo) (w : World) : ℕ → Fin alg.k × Config w.n
  | 0 => (alg.q0, init w)
  | t + 1 =>
    let s := run alg w t
    ((alg.δ s.1 (view w t s.2)).1, s.2.apply (alg.δ s.1 (view w t s.2)).2)

/-- **Connectivity** (p.3): `T*(t) = r(t) ∪ T(t)` is connected in `G`. -/
def Connected (c : Config n) : Prop :=
  ∀ u v, c.occupied u → c.occupied v →
    Relation.ReflTransGen (fun a b => c.occupied a ∧ c.occupied b ∧ Grid.Adj a b) u v

/-- The posed non-faulty tiles are acyclic in `G`. -/
def Acyclic (w : World) (t : ℕ) (c : Config w.n) : Prop :=
  (Grid.comap fun i : {i : Fin w.n // c.posed i ∧ w.faultyAt t i = false} => c.pos i.1).IsAcyclic

/-- **Dynamic Tree Maintenance** (§2.2, p.3) for one robot: Connectivity at every round; only
faulty tiles are discarded; and from some round on every faulty tile is discarded, every
non-faulty tile is posed and the posed non-faulty tiles are acyclic. -/
def Solves (alg : Algo) (w : World) : Prop :=
  (∀ t, Connected (run alg w t).2) ∧
  (∀ t i, (run alg w t).2.gone i = true → w.faultyAt t i = true) ∧
  ∃ T, ∀ t ≥ T,
    (∀ i, w.faultyAt t i = true → (run alg w t).2.gone i = true) ∧
    (∀ i, w.faultyAt t i = false → (run alg w t).2.posed i) ∧
    Acyclic w t (run alg w t).2

end Tree

/-- The **model** of the variant "Tree, one agent" of the family `hybrid-maintenance`
([Wang2026Tree], Theorem 2): one finite-automaton robot keeps a tree of tiles connected and
restores its acyclicity under dynamic faults. See the module docstring for the reading of every
assumption. -/
noncomputable def model_tree : Model where
  assumptions := [("agents", "one"), ("structure", "tree")]
  World := Tree.World
  Algo := Tree.Algo
  goal := Tree.Solves
  Solves := Tree.Solves
  team := fun _ => 1
  size := fun w => w.n
  edges := fun w => w.n - 1
  degree := fun w => by
    classical
    exact Finset.univ.sup fun i : Fin w.n =>
      (Finset.univ.filter fun j : Fin w.n => (Tree.tileGraph w.init).Adj i j).card
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun alg _ => Nat.clog 2 alg.k
  time := fun _ _ => 0
  admits := fun _ w => Function.Injective w.init ∧ (Tree.tileGraph w.init).IsTree
  timeBounded := fun _ _ => False

/-- The assumptions of the model are the survey's (`agents = one`, `structure = tree`). -/
theorem model_tree_assumptions_eq :
    model_tree.assumptions = [("agents", "one"), ("structure", "tree")] := rfl

/-- The team of the model is one robot. -/
theorem model_tree_team (w : model_tree.World) : model_tree.team w = 1 := rfl

namespace Tree

/-- Tiles all on one node span no edge of `G`. -/
theorem acyclic_of_const {α : Type} (p : α → Node) (h : ∀ a b, p a = p b) :
    (Grid.comap p).IsAcyclic := by
  have hbot : Grid.comap p = ⊥ := by
    ext a b
    simp [Grid, h a b]
  rw [hbot]
  exact SimpleGraph.isAcyclic_bot

/-- One tile is a tree. -/
theorem one_tile_tree (p : Fin 1 → Node) : Function.Injective p ∧ (tileGraph p).IsTree :=
  ⟨fun a b _ => Subsingleton.elim a b,
    ⟨SimpleGraph.Connected.mk fun a b => by
        obtain rfl := Subsingleton.elim a b
        exact SimpleGraph.Reachable.refl a,
      acyclic_of_const p fun a b => by rw [Subsingleton.elim a b]⟩⟩

/-- The robot that never acts. -/
def idle : Algo := ⟨1, (0 : Fin 1), fun q _ => (q, .stay)⟩

/-- The robot that always lifts. -/
def alwaysLift : Algo := ⟨1, (0 : Fin 1), fun q _ => (q, .lift)⟩

/-- One tile at the origin, no fault. -/
def w0 : World := ⟨1, fun _ => (0, 0), 0, fun _ => none⟩

/-- One tile at the origin, faulty from round `0`. -/
def w1 : World := ⟨1, fun _ => (0, 0), 0, fun _ => some 0⟩

/-- The idle robot never changes state or configuration: at every round `t`, on every world `w`, its run is its initial state with the start configuration `init w`. -/
theorem idle_run (w : World) (t : ℕ) : run idle w t = (idle.q0, init w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, ih]
    rfl

/-- The world `w0` (one tile, no fault) is admitted by the model `model_tree` for the idle robot: its initial tiles are injective and form a tree. -/
theorem w0_admitted : model_tree.admits idle w0 := one_tile_tree _

/-- The world `w1` (one tile, faulty from round `0`) is admitted by the model `model_tree` for the idle robot: its initial tiles are injective and form a tree. -/
theorem w1_admitted : model_tree.admits idle w1 := one_tile_tree _

/-- Sanity: the idle robot solves `w0` in `model_tree`. The single tile stays connected, nothing is discarded, no tile ever fails, and one posed tile is acyclic. -/
theorem idle_solves_w0 : model_tree.Solves idle w0 := by
  show Solves idle w0
  have key : ∀ u, (init w0).occupied u → u = (0, 0) := by
    rintro u (rfl | ⟨i, _, rfl⟩) <;> rfl
  refine ⟨fun t => ?_, fun t i h => ?_, ⟨0, fun t _ => ⟨fun i h => ?_, fun i _ => ?_, ?_⟩⟩⟩
  · rw [idle_run]
    intro u v hu hv
    obtain rfl := key u hu
    obtain rfl := key v hv
    exact Relation.ReflTransGen.refl
  · rw [idle_run] at h
    simp [init] at h
  · simp [World.faultyAt, w0] at h
  · rw [idle_run]
    simp [Config.posed, init]
  · rw [idle_run]
    exact acyclic_of_const _ fun _ _ => rfl

/-- After at least one round, the always-lifting robot on `w0` carries tile `0` at every round `t + 1`: it lifts the tile in round one and further lifts do nothing while it carries. -/
theorem alwaysLift_carry (t : ℕ) :
    (run alwaysLift w0 (t + 1)).2.carry = some (0 : Fin 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (run alwaysLift w0 (t + 1 + 1)).2 = (run alwaysLift w0 (t + 1)).2.apply .lift := rfl
    rw [this]
    simp only [Config.apply, ih]
    rfl

/-- Sanity: the always-lifting robot does not solve `w0` in `model_tree`. It carries the non-faulty tile forever, so that tile is never posed again, against the second-stage clause of `Solves`. -/
theorem alwaysLift_fails_w0 : ¬ model_tree.Solves alwaysLift w0 := by
  rintro ⟨_, _, T, hT⟩
  exact ((hT (T + 1) (Nat.le_succ T)).2.1 (0 : Fin 1) rfl).1 (alwaysLift_carry T)

/-- Sanity: the idle robot does not solve `w1` in `model_tree`. The only tile is faulty from round `0` and is never discarded, so the discard clause of `Solves` fails. -/
theorem idle_fails_w1 : ¬ model_tree.Solves idle w1 := by
  rintro ⟨_, _, T, hT⟩
  have h := (hT T le_rfl).1 (0 : Fin 1) (by simp [World.faultyAt, w1])
  rw [idle_run] at h
  simp [init] at h

end Tree

end MobilityMatters.Survey.HybridMaintenance.Models
