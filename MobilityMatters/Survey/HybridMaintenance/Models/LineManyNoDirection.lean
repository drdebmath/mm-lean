module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Claims.HybridMaintenance.LineManyNoDirection
public import MobilityMatters.Survey.HybridMaintenance.Models.Line

@[expose] public section

/-!
# The model of the variant `line-many-no-direction` of the family `hybrid-maintenance`

HAND-WRITTEN MODEL (hub task #824, 9 Dec 2026), registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #824); the
generator never writes over this file (it carries no generated banner).

Source: [Nokhanji2023Dynamic] (Nokhanji, Flocchini, Santoro, IJNC 13(1):18-47, 2023), §2.1-2.2
(pp. 21-23), Theorem 1 (p. 22); source contract: hub task #867 (accepted 9 Dec 2026) and the
coordinator's note on #824 (admits independent of the team, frames adversarial, `Solves` over a
schedule class containing FSYNC with free faults).

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| infinite triangular lattice, lines `L_y` (p.21) | `Line.Node`, `Line.Dir`, `Line.Adj` | axial coordinates, as in `Models/Line.lean` |
| `n` tiles, initially a segment of `L0` (p.21) | `World.n`, `init` | tile `i` posed at `(i, 0)` |
| `r` robots on distinct tiles, any placement (Theorem 1: "regardless of the initial position of the robots") | `World.r`, `World.start`, `admits` | `admits alg w ↔ 1 ≤ r ∧ r ≤ n ∧ start injective`: every team, every placement (#867 S4) |
| no agreement on the direction of `L0` (Theorem 1 drops the Assumption of p.22) | `World.frame`, `glob` | each robot's frame is one of the four lattice symmetries keeping the axis of `L0` (left/right swapped or not, up/down swapped or not), chosen by the adversary per robot |
| identical deterministic finite automata (p.21) | `Algo`: `k` states, `m` messages, one `δ`, all robots start in `q0` | no identifiers in the `World` |
| Look: tiles (with fault flag) on the own and the six neighbouring nodes, the carried tile, the robots on neighbouring nodes (state, carrying or not), the messages received (p.21) | `View`, `view` | in the robot's own frame |
| Compute: an action and a message to each neighbour (p.21) | `δ : Fin k → View k m → Fin k × Action × (Dir → Option (Fin m))` | |
| Move: lift, place, pass to a neighbouring robot, move to a node with no robot (p.21) | `Action`, `newCarry`, `newPos`, `moveTo` | one round is simultaneous and read off the snapshot; a pass succeeds when its sender and its receiver (carrying nothing) are each the other's only partner; a received tile overrides the receiver's own action; a move to a node with a robot is not made |
| messages are read at the receiver's next activation (p.21) | `Config.inbox`, `newInbox` | stored by the sender's global direction; a newer message overwrites |
| faults at any time and place, also on carried tiles (p.22) | `World.failAt` | as in `Models/Line.lean` |
| SSYNC with fairness; FSYNC is one schedule (Theorem 1) | `act : ℕ → Fin r → Bool`, `Fair`, `fsync` | `Solves` quantifies over every fair schedule |
| (1) Line Maintenance, (2) Basic Connectivity, (3) Collisionless (p.22) | `Solves` | (2) and (3) at every round; if `f < n`, (1) from some round on and every faulty tile stably off `L0` |
| no round bound (survey: time "impossible") | `time = 0`, `timeBounded = False` | the library's convention; `TimeHolds M .finite = True` |

The semantics of a round in a collision (two robots on one node) is a junk value (a tile may then
be carried twice); every such run already fails the goal (3).

## Rows of the variant (`Formalization/Claims/HybridMaintenance/LineManyNoDirection.lean`)

| row | source | Lean | status |
|---|---|---|---|
| `obligation_optimal_time_line_many_no_direction` (`Question`) | Theorem 1, p.22 | `model_line_many_no_direction_optimal_time` | PROVED |
| lower bound `time` "impossible" (no proposition generated) | Theorem 1, p.22, "for all r > 1" | `model_line_many_no_direction_questionOn_two` (`QuestionOn` on `2 ≤ team`), with `model_line_many_no_direction_questionOn_two_inhabited` | PROVED (the generator states no row; the theorem is the shape proposed by #867) |

## The proof (Theorem 1, p.22)

The hard world `wStar`: three tiles, the centre one faulty from round 0 (`f = 1`), two robots
on the end tiles, the second turned by 180° about the centre (`turn`). Under FSYNC the run
stays symmetric (`sym_run`): the second robot's state, node, tile and messages are the turned
images of the first's. So the centre tile never moves (`pos_centre`), and a robot that ever
carries it stood on the centre node, where the turned robot stood as well (`carry_centre`): a
collision. Hence no algorithm solves `wStar` (`wStar_unsolvable`), and `wStar` is admitted by
every algorithm.

## Sanity of the model

* `wStar_admitted`: the hard world is admitted by every algorithm.
* `idle_solves_w0`: the robot that never acts solves `w0` (one tile, one robot, no fault).
* `idle_fails_wStar`: the same algorithm fails `wStar` (as every algorithm does).
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

open Line (Node Dir Adj)

namespace LineManyNoDirection

/-! ### Directions and frames -/

/-- The opposite direction (the turn by 180°). -/
def opp : Dir → Dir
  | .right => .left
  | .rightUp => .leftDown
  | .leftUp => .rightDown
  | .left => .right
  | .leftDown => .rightUp
  | .rightDown => .leftUp

/-- The mirror image across a line orthogonal to `L0` (left and right swapped). -/
def flipLR : Dir → Dir
  | .right => .left
  | .rightUp => .leftUp
  | .leftUp => .rightUp
  | .left => .right
  | .leftDown => .rightDown
  | .rightDown => .leftDown

/-- The mirror image in `L0` (up and down swapped). -/
def flipUD : Dir → Dir
  | .right => .right
  | .rightUp => .rightDown
  | .leftUp => .leftDown
  | .left => .left
  | .leftDown => .leftUp
  | .rightDown => .rightUp

/-- The global direction of the local direction `d` of a robot with frame `f`: `f.1` swaps left
and right, `f.2` swaps up and down. -/
def glob (f : Bool × Bool) (d : Dir) : Dir :=
  if f.2 then flipUD (if f.1 then flipLR d else d) else (if f.1 then flipLR d else d)

/-- Applying the opposite direction twice returns the original direction `d`. -/
theorem opp_opp (d : Dir) : opp (opp d) = d := by cases d <;> rfl

/-- The displacement vector of the opposite direction `opp d` is the negation of the displacement vector `d.vec` of `d`. -/
theorem vec_opp (d : Dir) : (opp d).vec = -d.vec := by cases d <;> decide

/-- Flipping both frame booleans, from `(h, v)` to `(!h, !v)`, turns the global direction `glob (h, v) d` into its opposite: `glob (!h, !v) d = opp (glob (h, v) d)`. -/
theorem glob_rot (h v : Bool) (d : Dir) : glob (!h, !v) d = opp (glob (h, v) d) := by
  cases h <;> cases v <;> cases d <;> rfl

/-- Taking the opposite commutes with converting from a robot frame to a global direction: the global direction of the local opposite `opp d` is the opposite of the global direction of `d`. -/
theorem glob_opp (f : Bool × Bool) (d : Dir) : glob f (opp d) = opp (glob f d) := by
  obtain ⟨h, v⟩ := f
  cases h <;> cases v <;> cases d <;> rfl

/-! ### Instances, configurations and rounds -/

/-- **An instance**: `n` tiles on `L0`, `r` robots with their start tiles and their frames, and
the fault schedule (tile `i` is faulty from round `s` on iff `failAt i = some s`). -/
structure World where
  n : ℕ
  r : ℕ
  start : Fin r → Fin n
  frame : Fin r → Bool × Bool
  failAt : Fin n → Option ℕ

/-- Tile `i` is faulty at round `t`. -/
def World.faultyAt (w : World) (t : ℕ) (i : Fin w.n) : Bool :=
  match w.failAt i with
  | some s => decide (s ≤ t)
  | none => false

/-- The number `f` of tiles that ever become faulty. -/
def World.f (w : World) : ℕ :=
  (Finset.univ.filter fun i => (w.failAt i).isSome).card

open Classical in
/-- The element with a property, if there is exactly one. -/
noncomputable def uniq {α : Type} (P : α → Prop) : Option α :=
  if h : ∃! a, P a then some h.exists.choose else none

/-- `uniq P` is `some a` exactly when `a` satisfies `P` and is the only such element: every `b` with `P b` equals `a`. -/
theorem uniq_eq_some {α : Type} {P : α → Prop} {a : α} :
    uniq P = some a ↔ P a ∧ ∀ b, P b → b = a := by
  unfold uniq
  split
  · rename_i h
    have hs := h.exists.choose_spec
    constructor
    · intro e
      have e' : h.exists.choose = a := Option.some.inj e
      subst e'
      exact ⟨hs, fun b hb => h.unique hb hs⟩
    · rintro ⟨_, hu⟩
      exact congrArg some (hu _ hs)
  · rename_i h
    constructor
    · intro e
      cases e
    · rintro ⟨ha, hu⟩
      exact absurd ⟨a, ha, hu⟩ h

/-- If no element satisfies `P`, then `uniq P` is `none`. -/
theorem uniq_eq_none {α : Type} {P : α → Prop} (h : ∀ a, ¬ P a) : uniq P = none := by
  cases hu : uniq P with
  | none => rfl
  | some a => exact absurd (uniq_eq_some.1 hu).1 (h a)

/-- Transporting the predicate along the equivalence `e`, with `Q (e a)` equivalent to `P a` for every `a`, transports the unique element: the unique `Q`-element is `e` applied to the unique `P`-element, and `none` maps to `none`. -/
theorem uniq_map {α : Type} (e : α ≃ α) {P Q : α → Prop} (h : ∀ a, Q (e a) ↔ P a) :
    uniq Q = (uniq P).map e := by
  cases hP : uniq P with
  | none =>
    cases hQ : uniq Q with
    | none => rfl
    | some b =>
      exfalso
      obtain ⟨hb, hu⟩ := uniq_eq_some.1 hQ
      have : uniq P = some (e.symm b) := uniq_eq_some.2 ⟨(h _).1 (by simpa using hb),
        fun c hc => by
          have := hu (e c) ((h c).2 hc)
          rw [← this]
          simp⟩
      rw [hP] at this
      cases this
  | some a =>
    obtain ⟨ha, hu⟩ := uniq_eq_some.1 hP
    show uniq Q = some (e a)
    exact uniq_eq_some.2 ⟨(h a).2 ha, fun b hb => by
      have := hu (e.symm b) ((h _).1 (by simpa using hb))
      rw [← this]
      simp⟩

/-- A configuration: the node of every tile (meaningful for a posed one), the tile each robot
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

/-- The posed tile on a node, if there is exactly one. -/
noncomputable def Config.tileAt (c : Config n r m) (v : Node) : Option (Fin n) :=
  uniq fun i => c.posed i ∧ c.pos i = v

/-- The robot on a node, if there is exactly one. -/
noncomputable def Config.robotAt (c : Config n r m) (v : Node) : Option (Fin r) :=
  uniq fun j => c.robot j = v

/-- The node where tile `i` is: its carrier's node when it is carried. -/
noncomputable def Config.loc (c : Config n r m) (i : Fin n) : Node :=
  match uniq fun j => c.carry j = some i with
  | some j => c.robot j
  | none => c.pos i

/-- A node is occupied: a robot or a posed tile is on it. -/
def Config.occupied (c : Config n r m) (v : Node) : Prop :=
  (∃ j, c.robot j = v) ∨ ∃ i, c.posed i ∧ c.pos i = v

/-- What a robot sees, in its own frame. -/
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
noncomputable def view (alg : Algo) (w : World) (t : ℕ) (s : State alg w) (j : Fin w.r) :
    View alg.k alg.m where
  here := (s.2.tileAt (s.2.robot j)).map (w.faultyAt t)
  carrying := (s.2.carry j).map (w.faultyAt t)
  nbrTile d := (s.2.tileAt (s.2.robot j + (glob (w.frame j) d).vec)).map (w.faultyAt t)
  nbrRobot d := (s.2.robotAt (s.2.robot j + (glob (w.frame j) d).vec)).map
    fun j' => (s.1 j', (s.2.carry j').isSome)
  inbox d := s.2.inbox j (glob (w.frame j) d)

/-- The decision of robot `j` at round `t`. -/
noncomputable def decision (alg : Algo) (w : World) (t : ℕ) (s : State alg w) (j : Fin w.r) :
    Fin alg.k × Action × (Dir → Option (Fin alg.m)) :=
  alg.δ (s.1 j) (view alg w t s j)

/-- The node a pass is addressed to. -/
def passTarget (f : Bool × Bool) (p : Node) : Action → Option Node
  | .pass d => some (p + (glob f d).vec)
  | _ => none

/-- Robot `x`, active, carrying a tile, passes it towards robot `y`, which carries nothing. -/
def Sends (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool) (s : State alg w)
    (x y : Fin w.r) : Prop :=
  a x = true ∧ passTarget (w.frame x) (s.2.robot x) (decision alg w t s x).2.1 = some (s.2.robot y) ∧
    (s.2.carry x).isSome = true ∧ s.2.carry y = none

/-- The pass from `x` to `y` succeeds: each is the other's only partner. -/
def Transfer (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool) (s : State alg w)
    (x y : Fin w.r) : Prop :=
  Sends alg w t a s x y ∧ (∀ x', Sends alg w t a s x' y → x' = x) ∧
    ∀ y', Sends alg w t a s x y' → y' = y

/-- The carried tile after the robot's own lift or place (`cur`: the carried tile, `here`: the
posed tile on its node). -/
def own (cur here : Option (Fin n)) : Action → Option (Fin n)
  | .lift => if cur = none then here else cur
  | .place => if here = none then none else cur
  | _ => cur

open Classical in
/-- The tile robot `j` carries after round `t`. -/
noncomputable def newCarry (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool)
    (s : State alg w) (j : Fin w.r) : Option (Fin w.n) :=
  match uniq fun x => Transfer alg w t a s x j with
  | some x => s.2.carry x
  | none =>
    if ∃ y, Transfer alg w t a s j y then none
    else if a j = true then own (s.2.carry j) (s.2.tileAt (s.2.robot j)) (decision alg w t s j).2.1
    else s.2.carry j

/-- Robot `j` places tile `i` on its node at round `t`. -/
def Places (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool) (s : State alg w)
    (j : Fin w.r) (i : Fin w.n) : Prop :=
  a j = true ∧ (decision alg w t s j).2.1 = .place ∧ s.2.carry j = some i ∧
    s.2.tileAt (s.2.robot j) = none

/-- The node of tile `i` after round `t`. -/
noncomputable def newPos (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool)
    (s : State alg w) (i : Fin w.n) : Node :=
  match uniq fun j => Places alg w t a s j i with
  | some j => s.2.robot j
  | none => s.2.pos i

/-- The node robot `j` moves to: the neighbour in its direction if no robot is there. -/
def moveTo (w : World) (c : Config w.n w.r m) (j : Fin w.r) : Action → Node
  | .move d =>
    if ∃ j', c.robot j' = c.robot j + (glob (w.frame j) d).vec then c.robot j
    else c.robot j + (glob (w.frame j) d).vec
  | _ => c.robot j

/-- The message robot `j` receives at round `t` from the neighbour in global direction `g`. -/
noncomputable def incoming (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool)
    (s : State alg w) (j : Fin w.r) (g : Dir) : Option (Fin alg.m) :=
  match s.2.robotAt (s.2.robot j + g.vec) with
  | some j' => if a j' = true then (decision alg w t s j').2.2 (glob (w.frame j') (opp g)) else none
  | none => none

/-- The messages after round `t`: the new ones, and the old ones of robots not active. -/
noncomputable def newInbox (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool)
    (s : State alg w) (j : Fin w.r) (g : Dir) : Option (Fin alg.m) :=
  match incoming alg w t a s j g with
  | some x => some x
  | none => if a j = true then none else s.2.inbox j g

/-- One round, with the robots `a` active, read off the snapshot `s`. -/
noncomputable def step (alg : Algo) (w : World) (t : ℕ) (a : Fin w.r → Bool) (s : State alg w) :
    State alg w :=
  (fun j => if a j = true then (decision alg w t s j).1 else s.1 j,
    { pos := newPos alg w t a s
      carry := newCarry alg w t a s
      robot := fun j => if a j = true then moveTo w s.2 j (decision alg w t s j).2.1 else s.2.robot j
      inbox := newInbox alg w t a s })

/-- The start: tile `i` posed at `(i, 0)`, robot `j` on its start tile, no message. -/
def init (alg : Algo) (w : World) : Config w.n w.r alg.m where
  pos i := (((i : ℕ) : ℤ), 0)
  carry _ := none
  robot j := (((w.start j : ℕ) : ℤ), 0)
  inbox _ _ := none

/-- The run of `alg` on `w` under the activation schedule `act`. -/
noncomputable def run (alg : Algo) (w : World) (act : ℕ → Fin w.r → Bool) : ℕ → State alg w
  | 0 => (fun _ => alg.q0, init alg w)
  | t + 1 => step alg w t (act t) (run alg w act t)

/-- SSYNC fairness: every robot is activated infinitely often. -/
def Fair {r : ℕ} (act : ℕ → Fin r → Bool) : Prop := ∀ j t, ∃ t' ≥ t, act t' j = true

/-- FSYNC: every robot is active at every round. -/
def fsync {r : ℕ} : ℕ → Fin r → Bool := fun _ _ => true

/-- The synchronous schedule `fsync` is fair: every robot is active at every round, so for any robot `j` and round `t` the round `t` itself is an activation of `j` at or after `t`. -/
theorem fsync_fair {r : ℕ} : Fair (@fsync r) := fun _ t => ⟨t, le_rfl, rfl⟩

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

/-- **Dynamic Line Maintenance** (p.22) by `r` robots without a common direction, over every
fair SSYNC schedule (FSYNC included). -/
def Solves (alg : Algo) (w : World) : Prop :=
  ∀ act : ℕ → Fin w.r → Bool, Fair act →
    (∀ t, Collisionless (run alg w act t).2) ∧
    (∀ t, Connected w t (run alg w act t).2) ∧
    (w.f < w.n →
      (∃ T, ∀ t ≥ T, LineOnL0 w t (run alg w act t).2) ∧
      ∀ i s, w.failAt i = some s → ∃ T ≥ s, ∀ t ≥ T, OffL0 (run alg w act t).2 i)

end LineManyNoDirection

open LineManyNoDirection in
/-- The **model** of the variant "Line, any number of agents, no common direction" of the family
`hybrid-maintenance` ([Nokhanji2023Dynamic], Theorem 1): `r` identical finite-automaton robots,
`1 ≤ r ≤ n`, with adversarial frames, keep a line of tiles on `L0` under dynamic faults. See the
module docstring for the reading of every assumption. -/
def model_line_many_no_direction : Model where
  assumptions := [("agents", "any"), ("orientation", "none"), ("structure", "line")]
  World := LineManyNoDirection.World
  Algo := LineManyNoDirection.Algo
  goal := LineManyNoDirection.Solves
  Solves := LineManyNoDirection.Solves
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
theorem model_line_many_no_direction_assumptions :
    model_line_many_no_direction.assumptions =
      Claims.hybrid_maintenance.assumptions_line_many_no_direction := rfl

namespace LineManyNoDirection

/-! ### The hard world of Theorem 1 and its symmetry -/

/-- **The hard world** (Theorem 1, p.22): three tiles, the centre one faulty from round `0`, two
robots on the end tiles, the second one's frame turned by 180°. -/
def wStar : World where
  n := 3
  r := 2
  start := fun j => if (j : ℕ) = 0 then 0 else 2
  frame := fun j => if (j : ℕ) = 0 then (false, false) else (true, true)
  failAt := fun i => if (i : ℕ) = 1 then some 0 else none

/-- The centre tile. -/
def centre : Fin wStar.n := ⟨1, by decide⟩

/-- The turn by 180° about the centre node `(1, 0)`. -/
def turn (p : Node) : Node := ((2 : ℤ), (0 : ℤ)) - p

/-- The half-turn `turn` about the centre node `(1, 0)` is an involution: turning a node `p` twice returns `p`. -/
theorem turn_turn (p : Node) : turn (turn p) = p := by simp [turn]

/-- The half-turn `turn` about `(1, 0)` is injective: `turn p = turn q` exactly when `p = q`. -/
theorem turn_inj {p q : Node} : turn p = turn q ↔ p = q := by
  constructor
  · intro h
    rw [← turn_turn p, h, turn_turn]
  · rintro rfl; rfl

/-- The half-turn `turn` sends a displacement to its negation: turning `p + v` gives `turn p + (-v)`. -/
theorem turn_add (p v : Node) : turn (p + v) = turn p + -v := by
  simp only [turn]; abel

/-- The only fixed point of the half-turn `turn` about `(1, 0)` is the centre itself: if `turn p = p`, then `p = (1, 0)`. -/
theorem turn_eq_self {p : Node} (h : turn p = p) : p = (1, 0) := by
  obtain ⟨x, y⟩ := p
  simp only [turn, Prod.mk_sub_mk, Prod.mk.injEq] at h
  ext <;> simp <;> omega

/-- The centre node `(1, 0)` is fixed by the half-turn `turn` about it: turning it returns `(1, 0)` itself. -/
theorem turn_centre : turn (1, 0) = (1, 0) := by decide

/-- The hard world `wStar` is admitted by every algorithm `alg`: `admits` requires `1 ≤ r`, `r ≤ n`
and an injective start map, and `wStar` has `r = 2`, `n = 3`, with the two robots starting on the
distinct end tiles `0` and `2`. -/
theorem wStar_admitted (alg : Algo) : model_line_many_no_direction.admits alg wStar :=
  ⟨by decide, by decide, by unfold Function.Injective; decide⟩

/-- Reversing a robot in `wStar` (where `Fin.rev` swaps the two robots) flips both frame booleans,
from `(false, false)` to `(true, true)` or back. Hence the global direction of a local direction `d`
for the reversed robot is the opposite of its global direction for `j`, by `glob_rot`. -/
theorem frame_rev (j : Fin wStar.r) (d : Dir) :
    glob (wStar.frame (Fin.rev j)) d = opp (glob (wStar.frame j) d) := by
  have h : ∀ j : Fin wStar.r, wStar.frame (Fin.rev j) = (!(wStar.frame j).1, !(wStar.frame j).2) := by
    decide
  rw [h j]
  exact glob_rot _ _ d

/-- In `wStar` there are only two robots and `Fin.rev` swaps them, so reversal has no fixed point:
`Fin.rev j ≠ j` for every robot `j`. -/
theorem rev_ne : ∀ j : Fin wStar.r, Fin.rev j ≠ j := by decide

/-- Faultiness in `wStar` is invariant under reversal of tiles: the only faulty tile is the centre
`1`, which `Fin.rev` fixes, and it is faulty from round `0` on, while the two end tiles `0` and `2`,
swapped by `Fin.rev`, are never faulty. Thus tile `Fin.rev i` is faulty at round `t` exactly when
tile `i` is. -/
theorem faulty_rev (t : ℕ) (i : Fin wStar.n) : wStar.faultyAt t (Fin.rev i) = wStar.faultyAt t i := by
  have h : ∀ i : Fin wStar.n, wStar.failAt (Fin.rev i) = wStar.failAt i := by decide
  simp only [World.faultyAt, h]

/-- The centre tile `centre` (index `1` of `Fin wStar.n`) is fixed by `Fin.rev`. -/
theorem rev_centre : Fin.rev centre = centre := by decide

/-- Stepping from `p` in the global direction of local direction `d` for robot `j` and then applying
the half-turn `turn` is the same as turning `p` first and then stepping in the global direction of
`d` for the reversed robot `Fin.rev j`: `turn` negates displacements (`turn_add`), reversal opposes
the global direction (`frame_rev`), and `opp` negates the displacement vector (`vec_opp`). -/
theorem turn_glob (p : Node) (j : Fin wStar.r) (d : Dir) :
    turn (p + (glob (wStar.frame j) d).vec) = turn p + (glob (wStar.frame (Fin.rev j)) d).vec := by
  rw [turn_add, frame_rev, vec_opp]

/-- Mapping an option of `Fin k` by `Fin.rev` gives `some (Fin.rev i)` exactly when the original
option is `some i`; the `none` case maps to `none`, and a `some` value maps back under the
involutive reversal. -/
theorem option_map_rev_eq {k : ℕ} {o : Option (Fin k)} {i : Fin k} :
    o.map Fin.rev = some (Fin.rev i) ↔ o = some i := by
  cases o <;> simp

/-- Mapping an option of `Fin k` by `Fin.rev` gives `none` exactly when the original option is
`none`: reversal sends every `some` value to a `some` value and preserves `none`. -/
theorem option_map_rev_none {k : ℕ} {o : Option (Fin k)} : o.map Fin.rev = none ↔ o = none := by
  cases o <;> simp

/-- Transporting the carried tile `cur` and the posed tile `here` by `e` before applying `own` for
action `A` gives the same result as applying `own` first and transporting afterwards. The
injectivity hypothesis `_he` is part of the statement but is not needed for this case analysis on
`A`, `cur` and `here`. -/
theorem own_map {k : ℕ} (e : Fin k → Fin k) (_he : Function.Injective e)
    (cur here : Option (Fin k)) (A : Action) :
    own (cur.map e) (here.map e) A = (own cur here A).map e := by
  cases A <;> cases cur <;> cases here <;> simp [own]

variable {alg : Algo}

/-- **The symmetry** of a state of `wStar`: the second robot is the turned image of the first. -/
def Sym (s : State alg wStar) : Prop :=
  (∀ j, s.1 (Fin.rev j) = s.1 j) ∧ (∀ j, s.2.robot (Fin.rev j) = turn (s.2.robot j)) ∧
  (∀ j, s.2.carry (Fin.rev j) = (s.2.carry j).map Fin.rev) ∧
  (∀ i, s.2.pos (Fin.rev i) = turn (s.2.pos i)) ∧
  (∀ j g, s.2.inbox (Fin.rev j) (opp g) = s.2.inbox j g)

section
variable {s : State alg wStar} (hs : Sym s)
include hs

/-- In a symmetric state `s` (hypothesis `hs : Sym s`, so carries are reversed under `Fin.rev`),
tile `Fin.rev i` is posed — no robot carries it — exactly when tile `i` is posed. -/
theorem posed_rev (i : Fin wStar.n) : s.2.posed (Fin.rev i) ↔ s.2.posed i := by
  constructor
  · intro h j hj
    apply h (Fin.rev j)
    rw [hs.2.2.1, hj]; rfl
  · intro h j hj
    apply h (Fin.rev j)
    have := hs.2.2.1 (Fin.rev j)
    rw [Fin.rev_rev, hj] at this
    exact (option_map_rev_eq.1 this.symm)

/-- In a symmetric state `s` (hypothesis `hs : Sym s`, so posed-ness and positions are reversed
under `Fin.rev` and `turn`), the posed tile at the turned node `turn v` is the reversal of the posed
tile at `v`: `tileAt (turn v)` is `(tileAt v).map Fin.rev`, with `none` preserved when there is no
unique posed tile at `v`. -/
theorem tileAt_turn (v : Node) : s.2.tileAt (turn v) = (s.2.tileAt v).map Fin.rev := by
  unfold Config.tileAt
  refine uniq_map Fin.revPerm fun i => ?_
  simp only [Fin.revPerm_apply, posed_rev hs, hs.2.2.2.1, turn_inj]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`, so robot positions are reversed under `Fin.rev` and `turn`), the robot at the turned node `turn v` is the reversal of the robot at `v`: `robotAt (turn v)` is `(robotAt v).map Fin.rev`, with `none` preserved when there is no unique robot at `v`. -/
theorem robotAt_turn (v : Node) : s.2.robotAt (turn v) = (s.2.robotAt v).map Fin.rev := by
  unfold Config.robotAt
  refine uniq_map Fin.revPerm fun j => ?_
  simp only [Fin.revPerm_apply, hs.2.1, turn_inj]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`, so robot positions are reversed under `Fin.rev` and `turn`), some robot stands on the turned node `turn v` exactly when some robot stands on `v`: a robot `j` at `turn v` gives `Fin.rev j` at `v`, and a robot `j` at `v` gives `Fin.rev j` at `turn v`. -/
theorem exists_robot_turn (v : Node) :
    (∃ j, s.2.robot j = turn v) ↔ ∃ j, s.2.robot j = v := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Fin.rev j, ?_⟩
    rw [hs.2.1, hj, turn_turn]
  · rintro ⟨j, hj⟩
    exact ⟨Fin.rev j, by rw [hs.2.1, hj]⟩

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), the view of the reversed robot `Fin.rev j` at round `t` equals the view of robot `j`: faultiness is invariant under `Fin.rev`, the tiles and robots seen at turned nodes are reversed by `tileAt_turn` and `robotAt_turn`, and the inbox entry for a global direction `d` of `Fin.rev j` is the entry for `opp d` of `j` by the symmetry of `inbox`. -/
theorem view_rev (t : ℕ) (j : Fin wStar.r) : view alg wStar t s (Fin.rev j) = view alg wStar t s j := by
  have hf : wStar.faultyAt t ∘ Fin.rev = wStar.faultyAt t := funext (faulty_rev t)
  unfold view
  congr 1
  · rw [hs.2.1, tileAt_turn hs, Option.map_map, hf]
  · rw [hs.2.2.1, Option.map_map, hf]
  · funext d
    rw [hs.2.1, ← turn_glob, tileAt_turn hs, Option.map_map, hf]
  · funext d
    rw [hs.2.1, ← turn_glob, robotAt_turn hs, Option.map_map]
    congr 1
    funext j'
    simp only [Function.comp_apply, hs.1, hs.2.2.1]
    cases s.2.carry j' <;> rfl
  · funext d
    rw [frame_rev, hs.2.2.2.2]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), the decision of the reversed robot `Fin.rev j` at round `t` equals the decision of robot `j`: the automaton state is the same by `hs.1` and the view is the same by `view_rev`, and `decision` applies `alg.δ` to the state and the view. -/
theorem decision_rev (t : ℕ) (j : Fin wStar.r) :
    decision alg wStar t s (Fin.rev j) = decision alg wStar t s j := by
  unfold decision
  rw [hs.1, view_rev hs]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), the pass target of the reversed robot `Fin.rev x`, using its own frame, its turned node and its decision (equal to `x`'s by `decision_rev`), is the node of the reversed robot `Fin.rev y` exactly when the pass target of `x` is the node of `y`: for a `pass` action the turned step in the reversed frame is the turned step for `x` by `turn_glob`. -/
theorem passTarget_rev (t : ℕ) (x y : Fin wStar.r) :
    passTarget (wStar.frame (Fin.rev x)) (s.2.robot (Fin.rev x))
        (decision alg wStar t s (Fin.rev x)).2.1 = some (s.2.robot (Fin.rev y)) ↔
      passTarget (wStar.frame x) (s.2.robot x) (decision alg wStar t s x).2.1 =
        some (s.2.robot y) := by
  rw [decision_rev hs, hs.2.1, hs.2.1]
  cases (decision alg wStar t s x).2.1 <;> simp [passTarget, ← turn_glob, turn_inj]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, robot `Fin.rev x` sends to `Fin.rev y` exactly when robot `x` sends to `y`: both are active under `fsync`, the pass target is preserved by `passTarget_rev`, and carrying is preserved under reversal, with `x` carrying exactly when `Fin.rev x` carries and `y` carrying nothing exactly when `Fin.rev y` carries nothing. -/
theorem sends_rev (t : ℕ) (x y : Fin wStar.r) :
    Sends alg wStar t (fsync t) s (Fin.rev x) (Fin.rev y) ↔ Sends alg wStar t (fsync t) s x y := by
  unfold Sends
  rw [passTarget_rev hs, hs.2.2.1, hs.2.2.1, option_map_rev_none, Option.isSome_map]
  rfl

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, the pass from `Fin.rev x` to `Fin.rev y` succeeds (each is the other’s only partner) exactly when the pass from `x` to `y` succeeds: `sends_rev` preserves `Sends` under reversal, and the uniqueness clauses transfer along the involution `Fin.rev`. -/
theorem transfer_rev (t : ℕ) (x y : Fin wStar.r) :
    Transfer alg wStar t (fsync t) s (Fin.rev x) (Fin.rev y) ↔ Transfer alg wStar t (fsync t) s x y := by
  unfold Transfer
  rw [sends_rev hs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x' hx' => ?_, fun y' hy' => ?_⟩
    · exact Fin.rev_inj.1 (h2 _ ((sends_rev hs t _ _).2 hx'))
    · exact Fin.rev_inj.1 (h3 _ ((sends_rev hs t _ _).2 hy'))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x' hx' => ?_, fun y' hy' => ?_⟩
    · have := h2 (Fin.rev x') ((sends_rev hs t _ _).1 (by rw [Fin.rev_rev]; exact hx'))
      rw [← this, Fin.rev_rev]
    · have := h3 (Fin.rev y') ((sends_rev hs t _ _).1 (by rw [Fin.rev_rev]; exact hy'))
      rw [← this, Fin.rev_rev]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, the tile carried by the reversed robot `Fin.rev j` after round `t` is the reversal of the tile carried by `j`: a successful incoming transfer is reversed by `transfer_rev`, an outgoing transfer is reversed likewise, and otherwise both robots are active under `fsync` and apply the same action to reversed carried and posed tiles by `own_map`. -/
theorem newCarry_rev (t : ℕ) (j : Fin wStar.r) :
    newCarry alg wStar t (fsync t) s (Fin.rev j) = (newCarry alg wStar t (fsync t) s j).map Fin.rev := by
  have hu : (uniq fun x => Transfer alg wStar t (fsync t) s x (Fin.rev j)) =
      (uniq fun x => Transfer alg wStar t (fsync t) s x j).map Fin.revPerm :=
    uniq_map Fin.revPerm fun x => by rw [Fin.revPerm_apply, transfer_rev hs]
  have he : (∃ y, Transfer alg wStar t (fsync t) s (Fin.rev j) y) ↔
      ∃ y, Transfer alg wStar t (fsync t) s j y := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Fin.rev y, (transfer_rev hs t _ _).1 (by rw [Fin.rev_rev]; exact hy)⟩
    · rintro ⟨y, hy⟩
      exact ⟨Fin.rev y, (transfer_rev hs t _ _).2 hy⟩
  unfold newCarry
  rw [hu]
  cases (uniq fun x => Transfer alg wStar t (fsync t) s x j) with
  | some x =>
    simp only [Option.map_some, Fin.revPerm_apply]
    exact hs.2.2.1 x
  | none =>
    simp only [Option.map_none]
    by_cases h : ∃ y, Transfer alg wStar t (fsync t) s j y
    · simp only [he.2 h, h, ↓reduceIte, Option.map_none]
    · have h' : ¬ ∃ y, Transfer alg wStar t (fsync t) s (Fin.rev j) y := fun h' => h (he.1 h')
      simp only [h, h', ↓reduceIte, fsync]
      rw [hs.2.2.1, hs.2.1, tileAt_turn hs, decision_rev hs, own_map _ Fin.rev_injective]

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, robot `Fin.rev j` places tile `Fin.rev i` exactly when robot `j` places tile `i`: both are active under `fsync`, the decision is the same `place` action by `decision_rev`, carrying is preserved under reversal, and there is no posed tile at the turned node exactly when there is none at `j`'s node by `tileAt_turn`. -/
theorem places_rev (t : ℕ) (j : Fin wStar.r) (i : Fin wStar.n) :
    Places alg wStar t (fsync t) s (Fin.rev j) (Fin.rev i) ↔ Places alg wStar t (fsync t) s j i := by
  unfold Places
  rw [decision_rev hs, hs.2.2.1, hs.2.1, tileAt_turn hs, option_map_rev_eq, option_map_rev_none]
  rfl

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, the node of tile `Fin.rev i` after round `t` is the turn of the node of tile `i`: a unique placing robot for `Fin.rev i` is the reversal of the unique placing robot for `i` by `places_rev`, so its node is turned, and otherwise the posed positions are reversed by `turn` in `hs`. -/
theorem newPos_rev (t : ℕ) (i : Fin wStar.n) :
    newPos alg wStar t (fsync t) s (Fin.rev i) = turn (newPos alg wStar t (fsync t) s i) := by
  have hu : (uniq fun j => Places alg wStar t (fsync t) s j (Fin.rev i)) =
      (uniq fun j => Places alg wStar t (fsync t) s j i).map Fin.revPerm :=
    uniq_map Fin.revPerm fun j => by rw [Fin.revPerm_apply, places_rev hs]
  unfold newPos
  rw [hu]
  cases (uniq fun j => Places alg wStar t (fsync t) s j i) with
  | some j =>
    simp only [Option.map_some, Fin.revPerm_apply]
    exact hs.2.1 j
  | none =>
    simp only [Option.map_none]
    exact hs.2.2.2.1 i

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), the node that the reversed robot `Fin.rev j` moves to, using its decision (equal to `j`'s by `decision_rev`), is the turn of the node that `j` moves to: for a `move` action the target is occupied exactly when the turned target is by `exists_robot_turn`, and for `stay`, `lift`, `place` and `pass` both robots stay on their nodes, which are turned images of each other. -/
theorem moveTo_rev (t : ℕ) (j : Fin wStar.r) :
    moveTo wStar s.2 (Fin.rev j) (decision alg wStar t s (Fin.rev j)).2.1 =
      turn (moveTo wStar s.2 j (decision alg wStar t s j).2.1) := by
  rw [decision_rev hs]
  cases (decision alg wStar t s j).2.1 with
  | move d =>
    simp only [moveTo]
    rw [hs.2.1, ← turn_glob]
    simp only [exists_robot_turn hs]
    split_ifs <;> rfl
  | stay => exact hs.2.1 j
  | lift => exact hs.2.1 j
  | place => exact hs.2.1 j
  | pass d => exact hs.2.1 j

/-- In a symmetric state `s` (hypothesis `hs : Sym s`), under the activation `fsync t`, the inbox entry of the reversed robot `Fin.rev j` for the opposite global direction `opp g` after round `t` equals the inbox entry of `j` for `g`: the incoming messages agree, and when there is none both robots are active under `fsync`, so both entries become `none`. -/
theorem newInbox_rev (t : ℕ) (j : Fin wStar.r) (g : Dir) :
    newInbox alg wStar t (fsync t) s (Fin.rev j) (opp g) = newInbox alg wStar t (fsync t) s j g := by
  have hi : incoming alg wStar t (fsync t) s (Fin.rev j) (opp g) = incoming alg wStar t (fsync t) s j g := by
    unfold incoming
    rw [hs.2.1, vec_opp, ← turn_add, robotAt_turn hs]
    cases s.2.robotAt (s.2.robot j + g.vec) with
    | none => rfl
    | some j' =>
      simp only [Option.map_some, fsync, ite_true]
      rw [decision_rev hs, opp_opp, frame_rev, ← glob_opp]
  unfold newInbox
  rw [hi]
  cases incoming alg wStar t (fsync t) s j g with
  | some x => rfl
  | none => rfl

theorem step_sym (t : ℕ) : Sym (step alg wStar t (fsync t) s) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => newCarry_rev hs t j, fun i => newPos_rev hs t i,
    fun j g => newInbox_rev hs t j g⟩
  · simp only [step, fsync, ite_true]
    rw [decision_rev hs]
  · simp only [step, fsync, ite_true]
    exact moveTo_rev hs t j

end

theorem init_sym (alg : Algo) : Sym (alg := alg) (fun _ => alg.q0, init alg wStar) := by
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, ?_, fun _ _ => rfl⟩
  · show ∀ j : Fin wStar.r, ((((wStar.start (Fin.rev j) : ℕ) : ℤ), (0 : ℤ)) : Node) =
      turn (((wStar.start j : ℕ) : ℤ), 0)
    decide
  · show ∀ i : Fin wStar.n, (((((Fin.rev i : Fin wStar.n) : ℕ) : ℤ), (0 : ℤ)) : Node) =
      turn (((i : ℕ) : ℤ), 0)
    decide

theorem sym_run (alg : Algo) (t : ℕ) : Sym (run alg wStar fsync t) := by
  induction t with
  | zero => exact init_sym alg
  | succ t ih => exact step_sym ih t

theorem pos_centre (alg : Algo) (t : ℕ) : (run alg wStar fsync t).2.pos centre = (1, 0) := by
  apply turn_eq_self
  rw [← (sym_run alg t).2.2.2.1, rev_centre]

theorem own_some {k : ℕ} {cur here : Option (Fin k)} {A : Action} {i : Fin k}
    (h : own cur here A = some i) : cur = some i ∨ here = some i := by
  cases A <;> simp only [own] at h <;> try exact Or.inl h
  · split_ifs at h
    · exact Or.inr h
    · exact Or.inl h
  · split_ifs at h
    exact Or.inl h

theorem newCarry_some {w : World} {t : ℕ} {a : Fin w.r → Bool} {s : State alg w} {j : Fin w.r}
    {i : Fin w.n} (h : newCarry alg w t a s j = some i) :
    (∃ x, s.2.carry x = some i) ∨ s.2.tileAt (s.2.robot j) = some i := by
  unfold newCarry at h
  cases hu : (uniq fun x => Transfer alg w t a s x j) with
  | some x =>
    rw [hu] at h
    exact Or.inl ⟨x, h⟩
  | none =>
    rw [hu] at h
    simp only at h
    split_ifs at h
    · rcases own_some h with h' | h'
      · exact Or.inl ⟨j, h'⟩
      · exact Or.inr h'
    · exact Or.inl ⟨j, h⟩

theorem tileAt_spec {c : Config n r m} {v : Node} {i : Fin n} (h : c.tileAt v = some i) :
    c.posed i ∧ c.pos i = v :=
  (uniq_eq_some.1 h).1

/-- A robot that carries the centre tile stood on the centre node at an earlier round. -/
theorem carry_centre (alg : Algo) (t : ℕ) (h : ∃ j, (run alg wStar fsync t).2.carry j = some centre) :
    ∃ t' < t, ∃ j, (run alg wStar fsync t').2.robot j = (1, 0) := by
  induction t with
  | zero =>
    obtain ⟨j, hj⟩ := h
    exact absurd hj (by simp [run, init])
  | succ t ih =>
    obtain ⟨j, hj⟩ := h
    rcases newCarry_some (s := run alg wStar fsync t) hj with hx | ht
    · obtain ⟨t', ht', j', hj'⟩ := ih hx
      exact ⟨t', Nat.lt_succ_of_lt ht', j', hj'⟩
    · refine ⟨t, Nat.lt_succ_self t, j, ?_⟩
      rw [← (tileAt_spec ht).2, pos_centre]

/-- **Theorem 1 of [Nokhanji2023Dynamic]** (p.22), on its hard world: no algorithm solves
`wStar` (the FSYNC run stays symmetric; removing the centre tile needs a collision). -/
theorem wStar_unsolvable (alg : Algo) : ¬ Solves alg wStar := by
  intro h
  obtain ⟨hcol, -, hgoal⟩ := h fsync fsync_fair
  obtain ⟨-, hrem⟩ := hgoal (by decide)
  obtain ⟨T, -, hT⟩ := hrem centre 0 (by decide)
  have hnp : ¬ (run alg wStar fsync T).2.posed centre :=
    fun hp => hT T le_rfl ⟨hp, by rw [pos_centre]⟩
  simp only [Config.posed, not_forall, not_not] at hnp
  obtain ⟨t', -, j, hj⟩ := carry_centre alg T hnp
  have h2 : (run alg wStar fsync t').2.robot (Fin.rev j) = (1, 0) := by
    rw [(sym_run alg t').2.1 j, hj, turn_centre]
  exact rev_ne j (hcol t' _ _ (h2.trans hj.symm))

/-! ### A solver on a trivial world -/

/-- The robot that never acts and never sends. -/
def idle : Algo := ⟨1, 0, (0 : Fin 1), fun q _ => (q, .stay, fun _ => none)⟩

/-- One tile, one robot on it, no fault. -/
def w0 : World := ⟨1, 1, fun _ => 0, fun _ => (false, false), fun _ => none⟩

theorem idle_step (w : World) (t : ℕ) (a : Fin w.r → Bool) :
    step idle w t a (fun _ => idle.q0, init idle w) = (fun _ => idle.q0, init idle w) := by
  have hT : ∀ x y, ¬ Transfer idle w t a (fun _ => idle.q0, init idle w) x y := by
    intro x y h
    have := h.1.2.1
    simp [decision, idle, passTarget] at this
  have hP : ∀ j i, ¬ Places idle w t a (fun _ => idle.q0, init idle w) j i := by
    intro j i h
    have := h.2.1
    simp [decision, idle] at this
  have hc : ∀ j, newCarry idle w t a (fun _ => idle.q0, init idle w) j = none := by
    intro j
    unfold newCarry
    rw [uniq_eq_none fun x => hT x j]
    have hn : ¬ ∃ y, Transfer idle w t a (fun _ => idle.q0, init idle w) j y :=
      fun ⟨y, hy⟩ => hT j y hy
    simp only [hn, ↓reduceIte]
    split_ifs <;> simp [own, decision, idle, init]
  have hp : ∀ i, newPos idle w t a (fun _ => idle.q0, init idle w) i = (init idle w).pos i := by
    intro i
    unfold newPos
    rw [uniq_eq_none fun j => hP j i]
  have hi : ∀ j g, newInbox idle w t a (fun _ => idle.q0, init idle w) j g = none := by
    intro j g
    unfold newInbox incoming
    cases (init idle w).robotAt ((init idle w).robot j + g.vec) <;>
      simp [decision, idle, init]
  have hq : ∀ j, (if a j = true then (decision idle w t (fun _ => idle.q0, init idle w) j).1
      else idle.q0) = idle.q0 := by
    intro j; split_ifs <;> rfl
  have hr : ∀ j, (if a j = true then moveTo w (init idle w) j
      (decision idle w t (fun _ => idle.q0, init idle w) j).2.1 else (init idle w).robot j) =
      (init idle w).robot j := by
    intro j; split_ifs <;> rfl
  unfold step
  simp only [hq, hr]
  congr 1
  show Config.mk _ _ _ _ = Config.mk _ _ _ _
  congr 1
  · exact funext hp
  · exact funext hc
  · funext j g; exact hi j g

theorem idle_run (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) :
    run idle w act t = (fun _ => idle.q0, init idle w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, idle_step]

theorem w0_admitted : model_line_many_no_direction.admits idle w0 :=
  ⟨le_rfl, le_rfl, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

theorem idle_solves_w0 : model_line_many_no_direction.Solves idle w0 := by
  intro act _
  simp only [idle_run]
  refine ⟨fun _ j j' _ => Subsingleton.elim (α := Fin 1) j j', fun t i j _ _ => ?_,
    fun _ => ⟨⟨0, fun t _ => ⟨?_, ?_⟩⟩, ?_⟩⟩
  · rw [Subsingleton.elim (α := Fin 1) i j]
  · intro i _
    exact ⟨fun j => by simp [init], rfl⟩
  · intro i j _ _ x hi hj
    have hi0 : (i : ℕ) = 0 := by have := i.isLt; change _ < 1 at this; omega
    have hj0 : (j : ℕ) = 0 := by have := j.isLt; change _ < 1 at this; omega
    have hi' : (0 : ℤ) ≤ x := by simpa [init, hi0] using hi
    have hj' : x ≤ 0 := by simpa [init, hj0] using hj
    have hx : x = 0 := le_antisymm hj' hi'
    refine ⟨i, by simp [World.faultyAt, w0], fun j => by simp [init], ?_⟩
    simp [init, hx, hi0]
  · intro i s h
    exact absurd h (by simp [w0])

theorem idle_fails_wStar : ¬ model_line_many_no_direction.Solves idle wStar :=
  wStar_unsolvable idle

end LineManyNoDirection

open LineManyNoDirection

/-- **Row R2 over the model** ([Nokhanji2023Dynamic] Theorem 1, p.22): no algorithm admits an
instance and solves Dynamic Line Maintenance in every instance it admits. PROVED: every
algorithm admits `wStar` and fails it under FSYNC (`wStar_unsolvable`). -/
theorem model_line_many_no_direction_optimal_time :
    Claims.hybrid_maintenance.obligation_optimal_time_line_many_no_direction
      model_line_many_no_direction model_line_many_no_direction_assumptions := by
  unfold Claims.hybrid_maintenance.obligation_optimal_time_line_many_no_direction Question Claim
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact wStar_unsolvable alg (hall wStar (wStar_admitted alg))

/-- **The lower bound "impossible" of [Nokhanji2023Dynamic] Theorem 1 (p.22)**, in the shape
proposed by audit #867 (the generator states no row for it): no algorithm solves every admitted
instance with at least two robots. -/
theorem model_line_many_no_direction_questionOn_two :
    QuestionOn model_line_many_no_direction (fun w => 2 ≤ model_line_many_no_direction.team w)
      .finite .finite .finite .finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact wStar_unsolvable alg (hall wStar (wStar_admitted alg) le_rfl)

/-- The class of `model_line_many_no_direction_questionOn_two` is inhabited. -/
theorem model_line_many_no_direction_questionOn_two_inhabited :
    QuestionOn.Inhabited model_line_many_no_direction
      (fun w => 2 ≤ model_line_many_no_direction.team w) :=
  ⟨idle, wStar, wStar_admitted idle, le_rfl⟩

end MobilityMatters.Survey.HybridMaintenance.Models
