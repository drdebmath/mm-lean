module

public import MobilityMatters.Survey.HybridMaintenance.Models.LineMany

@[expose] public section

/-!
# Hybrid Maintenance — `line_many` (Nokhanji et al. 2023, Theorem 7)

| Survey row | Theorem | Status | Source |
| --- | --- | --- | --- |
| `hybrid-maintenance/line_many` row 0 (`[Nokhanji2023Dynamic]`) | `obligation_Nokhanji2023Dynamic_line_many_0` | PROVED | `[Nokhanji2023Dynamic]` Thm 7 (p. 45) |

## Proof overview

We construct a 27-state, 0-message deterministic finite-state automaton `dlmAlgo` that solves
Dynamic Line Maintenance (`model_line_many.Solves`) for every admitted world `w` (any number of
tiles `w.n`, any number of robots `1 ≤ w.r ≤ w.n`, arbitrary distinct initial positions on `L_0`,
arbitrary per-robot vertical mirror reflections `w.mirror`, and any number `w.f < w.n` of dynamic
tile failures under every fair semi-synchronous activation schedule).

- **Phase 1 (leader election & retirement):** All robots start in `pre` on `L_0` and move
  `.right`. The unique rightmost robot `j₀` reaches `(w.n - 1, 0)` and steps `leftUp` onto
  `L_{+s₀}` (`s₀ = sgn (w.mirror j₀)`) in state `leaderSweep`, sweeping `.left` and waiting
  whenever a robot occupies `rightDown` or `leftDown`. Any `pre` robot that sees `leaderSweep`
  retires in the opposite vertical direction (`dR (w.mirror j₀)`, identical in both vertical mirror
  frames) via `L_{-s₀}` to `L_{-2s₀}` (`retired`), then moves `.right` forever without collisions.
  Once `leaderSweep` reaches `x = 0` with no `pre` robots remaining, `j₀` steps onto `(0, 0)` in
  `scanRight`.
- **Phase 2 (single-robot maintenance with bridge swaps):** Alone on `{L_0, L_{+s₀}, L_{+2s₀}}`,
  `j₀` patrols `L_0` (`scanRight` / `scanLeft`). Rightmost faulty tiles are lifted directly and
  disposed on `L_{+2s₀}`. Interior faulty tiles trigger `fetchRight` → `carryLeft` → a 12-step
  bridge swap (`swap1`..`swap12`) maintaining Basic Connectivity via `L_{+s₀}` → disposal on
  `L_{+2s₀}` → `returnDown1` / `returnDown2` / `returnLeft`.

## Declared deviations from the paper

- **Algorithm construction:** `[Nokhanji2023Dynamic]` (§4.2.4–4.2.6, Theorem 7) uses a
  multi-robot collaborative protocol with inter-robot message passing. Because `model_line_many`
  quantifies existentially over `Algo` (and does not constrain the number of states or round
  complexity beyond eventual stabilization), `dlmAlgo` uses a simpler 27-state, 0-message
  leader-election-and-retirement + single-robot bridge-swap protocol that satisfies the exact
  `model_line_many.Solves` specification (Basic Connectivity at every round, eventual
  contiguous non-faulty line on `L_0`, and permanent disposal of every faulty tile off `L_0`).
- **Not the paper's algorithm:** the row is existential, and this proves it with a different
  algorithm.  The paper's DLR protocol and its Lemma 9 (the faulty tiles end in one or two lines on
  the adjacent lattice line) are not formalised: `Solves` asks only that faulty tiles stay off `L_0`.
- **Retired robots leave:** every robot but the leader moves right on `L_{-2s₀}` for good and takes
  no further part, whereas in the paper all robots keep maintaining the line.
- **Model boundary:** All model assumptions (`model_line_many`, `model_line_many_assumptions`,
  `model_line_many_row0`) are taken verbatim from
  `MobilityMatters.Survey.HybridMaintenance.Models.LineMany` (audited in #866).
-/

namespace MobilityMatters.Survey.HybridMaintenance.RowsLineMany

open MobilityMatters.Formalization
open MobilityMatters.Survey.HybridMaintenance.Models
open MobilityMatters.Survey.HybridMaintenance.Models.Line (Node Dir Adj)
open MobilityMatters.Survey.HybridMaintenance.Models.LineMany

/-! ## Section 1: States and Algorithm -/

/-- The 27 states of `dlmAlgo`, in the order used by `Q.toFin`: the
Phase 1 states `pre`, `retireUp1`, `retireDown1`, `retired` and
`leaderSweep`; then the Phase 2 patrol, fetch, carry, bridge-swap
(`swap1` to `swap12`), disposal and return states. -/
inductive Q
  | pre
  | retireUp1
  | retireDown1
  | retired
  | leaderSweep
  | scanRight
  | scanLeft
  | fetchRight
  | carryLeft
  | swap1 | swap2 | swap3 | swap4 | swap5 | swap6
  | swap7 | swap8 | swap9 | swap10 | swap11 | swap12
  | disposeUp1 | disposeUp2 | disposePlace
  | returnDown1 | returnDown2 | returnLeft
  deriving DecidableEq, Repr

/-- The encoding of a state `q : Q` as a `Fin 27`, assigning the
constructors `0` through `26` in declaration order (`pre` is `0`,
`returnLeft` is `26`). It is the inverse of `Q.ofFin`. -/
def Q.toFin : Q → Fin 27
  | .pre => ⟨0, by decide⟩
  | .retireUp1 => ⟨1, by decide⟩
  | .retireDown1 => ⟨2, by decide⟩
  | .retired => ⟨3, by decide⟩
  | .leaderSweep => ⟨4, by decide⟩
  | .scanRight => ⟨5, by decide⟩
  | .scanLeft => ⟨6, by decide⟩
  | .fetchRight => ⟨7, by decide⟩
  | .carryLeft => ⟨8, by decide⟩
  | .swap1 => ⟨9, by decide⟩
  | .swap2 => ⟨10, by decide⟩
  | .swap3 => ⟨11, by decide⟩
  | .swap4 => ⟨12, by decide⟩
  | .swap5 => ⟨13, by decide⟩
  | .swap6 => ⟨14, by decide⟩
  | .swap7 => ⟨15, by decide⟩
  | .swap8 => ⟨16, by decide⟩
  | .swap9 => ⟨17, by decide⟩
  | .swap10 => ⟨18, by decide⟩
  | .swap11 => ⟨19, by decide⟩
  | .swap12 => ⟨20, by decide⟩
  | .disposeUp1 => ⟨21, by decide⟩
  | .disposeUp2 => ⟨22, by decide⟩
  | .disposePlace => ⟨23, by decide⟩
  | .returnDown1 => ⟨24, by decide⟩
  | .returnDown2 => ⟨25, by decide⟩
  | .returnLeft => ⟨26, by decide⟩

/-- The decoding of `i : Fin 27` as a state of `Q`, by the value of
`i.1`: values `0` through `25` give `pre` through `returnDown2`, and
every remaining value gives `returnLeft`. It is the inverse of
`Q.toFin`. -/
def Q.ofFin (i : Fin 27) : Q :=
  match i.1 with
  | 0 => .pre
  | 1 => .retireUp1
  | 2 => .retireDown1
  | 3 => .retired
  | 4 => .leaderSweep
  | 5 => .scanRight
  | 6 => .scanLeft
  | 7 => .fetchRight
  | 8 => .carryLeft
  | 9 => .swap1
  | 10 => .swap2
  | 11 => .swap3
  | 12 => .swap4
  | 13 => .swap5
  | 14 => .swap6
  | 15 => .swap7
  | 16 => .swap8
  | 17 => .swap9
  | 18 => .swap10
  | 19 => .swap11
  | 20 => .swap12
  | 21 => .disposeUp1
  | 22 => .disposeUp2
  | 23 => .disposePlace
  | 24 => .returnDown1
  | 25 => .returnDown2
  | _ => .returnLeft

/-- Decoding re-encodes to the original state: for every `q : Q`,
`Q.ofFin q.toFin = q`. -/
@[simp] theorem Q.ofFin_toFin (q : Q) : Q.ofFin q.toFin = q := by
  cases q <;> rfl

/-- Encoding re-decodes to the original index: for every `i : Fin 27`,
`(Q.ofFin i).toFin = i`. -/
@[simp] theorem Q.toFin_ofFin (i : Fin 27) : (Q.ofFin i).toFin = i := by
  fin_cases i <;> rfl

/-- Whether a state `q : Q` belongs to Phase 2 of `dlmAlgo`: this is
`False` for the five Phase 1 states `pre`, `retireUp1`, `retireDown1`,
`retired` and `leaderSweep`, and `True` for every other state. -/
def Q.isPhase2 : Q → Prop
  | .pre | .retireUp1 | .retireDown1 | .retired | .leaderSweep => False
  | _ => True

/-- Whether a neighbouring robot entry `o : Option (Fin 27 × Bool)` is
a robot in state `leaderSweep`: `true` exactly when `o = some (q, _)` with
`q = Q.leaderSweep.toFin` (the `Bool` component, whether that robot is
carrying, is ignored), and `false` when `o = none`. -/
def isSweepNbr (o : Option (Fin 27 × Bool)) : Bool :=
  match o with
  | some (q, _) => decide (q = Q.leaderSweep.toFin)
  | none => false

/-- The one-step transition of `dlmAlgo` from state `q : Q` on the
`0`-message view `v : View 27 0`, returning the next state together with
the `Action` to perform. In `pre`, a neighbouring `leaderSweep` robot
seen above sends the robot into `retireDown1` (or `retireUp1` when seen
below) if the corresponding down/up neighbour is free, the absence of a
tile to the right makes it become `leaderSweep`, and otherwise it moves
right when that neighbour is free. `retireUp1` and `retireDown1` move
upward or downward into `retired` once both neighbours in that vertical
direction are free, and `retired` moves right whenever possible.
`leaderSweep` waits while a robot is below, moves left while a tile is
to the left below, and otherwise becomes `scanRight`. `scanRight` and
`scanLeft` patrol, lifting a faulty tile (`v.here = some true`) into
`disposeUp1` at the end of the line and into `fetchRight` otherwise;
`fetchRight` carries a non-faulty tile left or a faulty tile up, and
`carryLeft` disposes, starts the bridge swap, or moves left. The twelve
`swap` states execute the fixed bridge-swap sequence of moves, lifts and
places, after which disposal and return bring the robot back to
`scanLeft`. -/
def trans (q : Q) (v : View 27 0) : Q × Action :=
  match q with
  | .pre =>
    if isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp) then
      if (v.nbrRobot .rightDown).isNone then (.retireDown1, .move .rightDown)
      else (.pre, .stay)
    else if isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown) then
      if (v.nbrRobot .rightUp).isNone then (.retireUp1, .move .rightUp)
      else (.pre, .stay)
    else if (v.nbrTile .right).isNone then
      (.leaderSweep, .move .leftUp)
    else if (v.nbrRobot .right).isNone then
      (.pre, .move .right)
    else
      (.pre, .stay)
  | .retireUp1 =>
    if (v.nbrRobot .rightUp).isNone && (v.nbrRobot .leftUp).isNone then
      (.retired, .move .rightUp)
    else (.retireUp1, .stay)
  | .retireDown1 =>
    if (v.nbrRobot .rightDown).isNone && (v.nbrRobot .leftDown).isNone then
      (.retired, .move .rightDown)
    else (.retireDown1, .stay)
  | .retired =>
    if (v.nbrRobot .right).isNone then (.retired, .move .right)
    else (.retired, .stay)
  | .leaderSweep =>
    if (v.nbrRobot .rightDown).isSome || (v.nbrRobot .leftDown).isSome then
      (.leaderSweep, .stay)
    else if (v.nbrTile .leftDown).isSome then
      (.leaderSweep, .move .left)
    else
      (.scanRight, .move .rightDown)
  | .scanRight =>
    if v.here == some true then
      if (v.nbrTile .right).isNone then (.disposeUp1, .lift)
      else (.fetchRight, .move .right)
    else if (v.nbrTile .right).isSome then
      (.scanRight, .move .right)
    else
      (.scanLeft, .stay)
  | .scanLeft =>
    if v.here == some true then
      if (v.nbrTile .right).isNone then (.disposeUp1, .lift)
      else (.fetchRight, .move .right)
    else if (v.nbrTile .left).isSome then
      (.scanLeft, .move .left)
    else
      (.scanRight, .stay)
  | .fetchRight =>
    if (v.nbrTile .right).isSome then
      (.fetchRight, .move .right)
    else if v.here == some true then
      (.disposeUp1, .lift)
    else
      (.carryLeft, .lift)
  | .carryLeft =>
    if v.carrying == some true then
      (.disposeUp1, .stay)
    else if v.here == some true then
      (.swap1, .stay)
    else if (v.nbrTile .left).isSome then
      (.carryLeft, .move .left)
    else
      (.carryLeft, .stay)
  | .swap1 => (.swap2, .move .rightUp)
  | .swap2 => (.swap3, .place)
  | .swap3 => (.swap4, .move .leftDown)
  | .swap4 => (.swap5, .lift)
  | .swap5 => (.swap6, .move .leftUp)
  | .swap6 => (.swap7, .place)
  | .swap7 => (.swap8, .move .right)
  | .swap8 => (.swap9, .lift)
  | .swap9 => (.swap10, .move .leftDown)
  | .swap10 => (.swap11, .place)
  | .swap11 => (.swap12, .move .leftUp)
  | .swap12 => (.disposeUp2, .lift)
  | .disposeUp1 => (.disposeUp2, .move .rightUp)
  | .disposeUp2 => (.disposePlace, .move .rightUp)
  | .disposePlace =>
    if v.here.isNone then (.returnDown1, .place)
    else (.disposePlace, .move .right)
  | .returnDown1 => (.returnDown2, .move .rightDown)
  | .returnDown2 => (.returnLeft, .move .leftDown)
  | .returnLeft =>
    if v.here.isSome then (.scanLeft, .stay)
    else (.returnLeft, .move .left)

/-- The `line_many` algorithm: an `Algo` with `k = 27` states and
`m = 0` messages, starting in `Q.pre.toFin`. Its transition function
`δ q v` decodes `q` with `Q.ofFin`, applies `trans` to the resulting
state and view `v`, and returns the re-encoded next state, the action
from `trans`, and no messages (`fun _ => none`). -/
def dlmAlgo : Algo where
  k := 27
  m := 0
  q0 := Q.pre.toFin
  δ q v :=
    let r := trans (Q.ofFin q) v
    (r.1.toFin, r.2, fun _ => none)

/-! ## Section 2: Lattice Geometry in Leader's Frame -/

/-- The vertical sign of a mirror flag `b : Bool`: `-1` when `b = true`
(the robot's up and down are flipped by `flipDir`) and `1` otherwise. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- The global displacement of a local direction `d : Dir` for a robot
whose mirror flag is `b : Bool`: `flipDir d` when `b = true` and `d`
itself otherwise, taken as a `Node` via `Dir.vec`. -/
def stepDir (b : Bool) (d : Dir) : Node := (if b then flipDir d else d).vec

/-- The global displacement of the local direction `rightUp` for a
robot whose mirror flag is `b : Bool`: `stepDir b .rightUp`, i.e. the
up-right step in the leader's frame. -/
def uR (b : Bool) : Node := stepDir b .rightUp
/-- The global displacement of the local direction `leftUp` for a robot whose mirror flag is `b : Bool`: `stepDir b .leftUp`, i.e. the up-left step in the leader's frame. This is `(-1, 1)` when `b = false` and `(0, -1)` when `b = true`, since `flipDir` swaps up and down. -/
def uL (b : Bool) : Node := stepDir b .leftUp
/-- The global displacement of the local direction `rightDown` for a robot whose mirror flag is `b : Bool`: `stepDir b .rightDown`, i.e. the down-right step in the leader's frame. This is `(1, -1)` when `b = false` and `(0, 1)` when `b = true`, since `flipDir` swaps up and down. -/
def dR (b : Bool) : Node := stepDir b .rightDown
/-- The global displacement of the local direction `leftDown` for a robot whose mirror flag is `b : Bool`: `stepDir b .leftDown`, i.e. the down-left step in the leader's frame. This is `(0, -1)` when `b = false` and `(-1, 1)` when `b = true`, since `flipDir` swaps up and down. -/
def dL (b : Bool) : Node := stepDir b .leftDown

/-- For any world `w`, robot `j : Fin w.r` and direction `d : Dir`, the displacement of the global direction `w.orient j d` equals `stepDir (w.mirror j) d`: orientation first flips `d` with `flipDir` when `w.mirror j` is `true`, and then takes `Dir.vec`. No hypothesis on `w`, `j` or `d` is needed. -/
theorem orient_vec (w : World) (j : Fin w.r) (d : Dir) :
    (w.orient j d).vec = stepDir (w.mirror j) d := by
  unfold World.orient stepDir
  cases w.mirror j <;> rfl

/-- For any mirror flag `b : Bool`, the global displacement of the local direction `right` is `(1, 0)`, independently of `b`: `flipDir` fixes `right`, so mirroring does not change it. -/
theorem stepDir_right (b : Bool) : stepDir b .right = (1, 0) := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the global displacement of the local direction `left` is `(-1, 0)`, independently of `b`: `flipDir` fixes `left`, so mirroring does not change it. -/
theorem stepDir_left (b : Bool) : stepDir b .left = (-1, 0) := by cases b <;> rfl

/-- For any mirror flag `b : Bool`, shifting the up-left displacement `uL b` one step right by `(1, 0)` gives the up-right displacement `uR b`: in both cases `b = false` and `b = true`. -/
theorem uL_add_right (b : Bool) : uL b + (1, 0) = uR b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, shifting the down-left displacement `dL b` one step right by `(1, 0)` gives the down-right displacement `dR b`: in both cases `b = false` and `b = true`. -/
theorem dL_add_right (b : Bool) : dL b + (1, 0) = dR b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the up-right displacement `uR b` and the down-left displacement `dL b` are opposites and sum to `(0, 0)`. -/
theorem uR_add_dL (b : Bool) : uR b + dL b = (0, 0) := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the up-left displacement `uL b` and the down-right displacement `dR b` are opposites and sum to `(0, 0)`. -/
theorem uL_add_dR (b : Bool) : uL b + dR b = (0, 0) := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the up-right displacement `uR b` differs from the up-left displacement `uL b`. -/
theorem uR_ne_uL (b : Bool) : uR b ≠ uL b := by cases b <;> decide

/-- For any mirror flag `b : Bool`, the second component of the up-right displacement `uR b` is `sgn b`: it is `1` when `b = false` and `-1` when `b = true`. -/
theorem uR_snd (b : Bool) : (uR b).2 = sgn b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the second component of the up-left displacement `uL b` is `sgn b`: it is `1` when `b = false` and `-1` when `b = true`. No hypothesis on `b` is needed. -/
theorem uL_snd (b : Bool) : (uL b).2 = sgn b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the second component of the down-right displacement `dR b` is `-sgn b`: it is `-1` when `b = false` and `1` when `b = true`. No hypothesis on `b` is needed. -/
theorem dR_snd (b : Bool) : (dR b).2 = -sgn b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, the second component of the down-left displacement `dL b` is `-sgn b`: it is `-1` when `b = false` and `1` when `b = true`. No hypothesis on `b` is needed. -/
theorem dL_snd (b : Bool) : (dL b).2 = -sgn b := by cases b <;> rfl
/-- For any mirror flag `b : Bool`, `sgn b ≠ 0`: `sgn b` is `1` when `b = false` and `-1` when `b = true`. No hypothesis on `b` is needed. -/
theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> decide

/-- For any leader mirror flag `b₀ : Bool` and robot mirror flag `b : Bool`, the retirement step chosen from `b`'s local view — `.rightDown` when `b = b₀` and `.rightUp` otherwise — has global displacement `dR b₀`, the down-right displacement in the leader's frame. The case `b ≠ b₀` uses that `flipDir` swaps up and down. No hypothesis on `b₀` or `b` is needed. -/
theorem retire_step_eq (b₀ b : Bool) :
    (if b = b₀ then stepDir b .rightDown else stepDir b .rightUp) = dR b₀ := by
  cases b₀ <;> cases b <;> rfl

/-- For any leader mirror flag `b₀ : Bool` and robot mirror flag `b : Bool`, the leftward retirement step chosen from `b`'s local view — `.leftDown` when `b = b₀` and `.leftUp` otherwise — has global displacement `dL b₀`, the down-left displacement in the leader's frame. The case `b ≠ b₀` uses that `flipDir` swaps up and down. No hypothesis on `b₀` or `b` is needed. -/
theorem retire_left_eq (b₀ b : Bool) :
    (if b = b₀ then stepDir b .leftDown else stepDir b .leftUp) = dL b₀ := by
  cases b₀ <;> cases b <;> rfl

/-- For any leader mirror flag `b₀ : Bool` and robot mirror flag `b : Bool`, the rightward sweep step chosen from `b`'s local view — `.rightUp` when `b = b₀` and `.rightDown` otherwise — has global displacement `uR b₀`, the up-right displacement in the leader's frame. The case `b ≠ b₀` uses that `flipDir` swaps up and down. No hypothesis on `b₀` or `b` is needed. -/
theorem sweep_up_eq (b₀ b : Bool) :
    (if b = b₀ then stepDir b .rightUp else stepDir b .rightDown) = uR b₀ := by
  cases b₀ <;> cases b <;> rfl

/-- For any leader mirror flag `b₀ : Bool` and robot mirror flag `b : Bool`, the leftward sweep step chosen from `b`'s local view — `.leftUp` when `b = b₀` and `.leftDown` otherwise — has global displacement `uL b₀`, the up-left displacement in the leader's frame. The case `b ≠ b₀` uses that `flipDir` swaps up and down. No hypothesis on `b₀` or `b` is needed. -/
theorem sweep_up_left_eq (b₀ b : Bool) :
    (if b = b₀ then stepDir b .leftUp else stepDir b .leftDown) = uL b₀ := by
  cases b₀ <;> cases b <;> rfl

/-- For any mirror flag `b : Bool`, any node `p : Node` and any local direction `d : Dir`, the node `p + stepDir b d` is adjacent to `p`: the witnessing direction is `flipDir d` when `b = true` and `d` itself otherwise. No hypothesis on `b`, `p` or `d` is needed. -/
theorem adj_stepDir (b : Bool) (p : Node) (d : Dir) : Adj p (p + stepDir b d) :=
  ⟨if b then flipDir d else d, rfl⟩

/-- For any mirror flag `b : Bool` and any `x : ℤ`, the node `(x, 0) + uL b` — the up-left neighbour of `(x, 0)` in the leader's frame — is adjacent to `(x - 1, 0)`, the node on `L_0` one step to its left. The witnessing direction is `flipDir .rightUp` when `b = true` and `.rightUp` otherwise. No hypothesis on `b` or `x` is needed. -/
theorem adj_bridge_left (b : Bool) (x : ℤ) : Adj (x - 1, 0) ((x, 0) + uL b) := by
  refine ⟨if b then flipDir .rightUp else .rightUp, ?_⟩
  cases b <;> ext <;> simp [uL, stepDir, flipDir, Line.Dir.vec] <;> omega

/-- For any mirror flag `b : Bool` and any `x : ℤ`, the up-right neighbour `(x, 0) + uR b` is adjacent to the up-left neighbour `(x, 0) + uL b`, by a single `.right` step: `uR b = uL b + (1, 0)`. No hypothesis on `b` or `x` is needed. -/
theorem adj_bridge_mid (b : Bool) (x : ℤ) : Adj ((x, 0) + uL b) ((x, 0) + uR b) := by
  refine ⟨.right, ?_⟩
  cases b <;> ext <;> simp [uL, uR, stepDir, flipDir, Line.Dir.vec]

/-- For any mirror flag `b : Bool` and any `x : ℤ`, the node `(x + 1, 0)` on `L_0` is adjacent to the up-right neighbour `(x, 0) + uR b`. The witnessing direction is `flipDir .rightDown` when `b = true` and `.rightDown` otherwise. No hypothesis on `b` or `x` is needed. -/
theorem adj_bridge_right (b : Bool) (x : ℤ) : Adj ((x, 0) + uR b) (x + 1, 0) := by
  refine ⟨if b then flipDir .rightDown else .rightDown, ?_⟩
  cases b <;> ext <;> simp [uR, stepDir, flipDir, Line.Dir.vec]

/-- Addition of nodes `a b c : Node` is associative: `(a + b) + c = a + (b + c)`, componentwise in the two integer coordinates. No hypothesis is needed. -/
theorem node_add_assoc (a b c : Node) : a + b + c = a + (b + c) := by
  ext <;> simp [Prod.fst_add, Prod.snd_add] <;> omega

/-! ## Section 3: Configuration and Step Helpers -/

/-- Faultiness of a tile is monotone in time. If `h : t₁ ≤ t₂` and tile `i : Fin w.n` is faulty at `t₁` (`w.faultyAt t₁ i = true`), then it is also faulty at `t₂` (`w.faultyAt t₂ i = true`): once a tile has failed, it stays failed. -/
theorem faultyAt_mono (w : World) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin w.n)
    (hf : w.faultyAt t₁ i = true) : w.faultyAt t₂ i = true := by
  unfold World.faultyAt at hf ⊢
  cases hfi : w.failAt i with
  | none => rw [hfi] at hf; cases hf
  | some s =>
    rw [hfi] at hf
    simp only [decide_eq_true_eq] at hf ⊢
    omega

/-- The `here` field of robot `j`'s view at time `t` in state `s` is the fault status at `t` of the tile at `j`'s own node: `(view dlmAlgo w t s j).here = (s.2.tileAt (s.2.robot j)).map (w.faultyAt t)`, so it is `some (w.faultyAt t i)` when `j` stands on tile `i` and `none` when there is no tile there. No hypothesis is needed. -/
theorem view_here (w : World) (t : ℕ) (s : State dlmAlgo w) (j : Fin w.r) :
    (view dlmAlgo w t s j).here = (s.2.tileAt (s.2.robot j)).map (w.faultyAt t) := rfl

/-- The `carrying` field of robot `j`'s view at time `t` in state `s` is the fault status at `t` of the tile `j` carries: `(view dlmAlgo w t s j).carrying = (s.2.carry j).map (w.faultyAt t)`, so it is `some (w.faultyAt t i)` when `j` carries tile `i` and `none` when `j` carries nothing. No hypothesis is needed. -/
theorem view_carrying (w : World) (t : ℕ) (s : State dlmAlgo w) (j : Fin w.r) :
    (view dlmAlgo w t s j).carrying = (s.2.carry j).map (w.faultyAt t) := rfl

/-- The `nbrTile` field of robot `j`'s view at time `t` in state `s`, in local direction `d : Dir`, is the fault status at `t` of the tile at the neighbouring node `s.2.robot j + stepDir (w.mirror j) d`: `(view dlmAlgo w t s j).nbrTile d = (s.2.tileAt (s.2.robot j + stepDir (w.mirror j) d)).map (w.faultyAt t)`, with `none` when there is no tile at that neighbour. No hypothesis is needed. -/
theorem view_nbrTile (w : World) (t : ℕ) (s : State dlmAlgo w) (j : Fin w.r) (d : Dir) :
    (view dlmAlgo w t s j).nbrTile d =
      (s.2.tileAt (s.2.robot j + stepDir (w.mirror j) d)).map (w.faultyAt t) := by
  simp only [view, orient_vec]

/-- The `nbrRobot` field of robot `j`'s view at time `t` in state `s`, in local direction `d : Dir`, reports the robot `j'` at the neighbouring node `s.2.robot j + stepDir (w.mirror j) d`, if any, together with `j'`'s state `s.1 j'` and whether `j'` is carrying a tile: `(view dlmAlgo w t s j).nbrRobot d = (s.2.robotAt (s.2.robot j + stepDir (w.mirror j) d)).map (fun j' => (s.1 j', (s.2.carry j').isSome))`. No hypothesis is needed. -/
theorem view_nbrRobot (w : World) (t : ℕ) (s : State dlmAlgo w) (j : Fin w.r) (d : Dir) :
    (view dlmAlgo w t s j).nbrRobot d =
      (s.2.robotAt (s.2.robot j + stepDir (w.mirror j) d)).map
        (fun j' => (s.1 j', (s.2.carry j').isSome)) := by
  simp only [view, orient_vec]

/-- `TilesInj c` says that posed tiles of configuration `c` occupy distinct nodes: for any tiles `i₁ i₂ : Fin n`, if both are posed (`c.posed i₁` and `c.posed i₂`) and they are at the same node (`c.pos i₁ = c.pos i₂`), then `i₁ = i₂`. Carried tiles are not constrained by this condition, since `posed` means no robot carries the tile. -/
def TilesInj {n r m : ℕ} (c : Config n r m) : Prop :=
  ∀ i₁ i₂, c.posed i₁ → c.posed i₂ → c.pos i₁ = c.pos i₂ → i₁ = i₂

instance {n r m : ℕ} (c : Config n r m) (i : Fin n) : Decidable (c.posed i) :=
  inferInstanceAs (Decidable (∀ j, c.carry j ≠ some i))

/-- Under collision-freeness `hcol : Collisionless c` (no two robots occupy the same node), `c.robotAt v = some j` holds exactly when robot `j` is at node `v` (`c.robot j = v`). The hypothesis `hcol` is needed for the backward direction, so that the robot found at `v` is uniquely `j`. -/
theorem robotAt_eq_some_iff {n r m : ℕ} {c : Config n r m} (hcol : Collisionless c)
    (v : Node) (j : Fin r) : c.robotAt v = some j ↔ c.robot j = v := by
  unfold Config.robotAt
  constructor
  · intro h
    have hp := List.find?_some h
    simpa using hp
  · intro h
    cases hf : (List.finRange r).find? (fun j' => decide (c.robot j' = v)) with
    | none =>
      have := List.find?_eq_none.mp hf j (List.mem_finRange j)
      simp [h] at this
    | some j' =>
      have hp : c.robot j' = v := by simpa using List.find?_some hf
      have : j' = j := hcol j' j (hp.trans h.symm)
      subst this
      rfl

/-- Under collision-freeness `hcol : Collisionless c`, no robot is at node `v` (`c.robotAt v = none`) exactly when every robot `j` is away from `v` (`∀ j, c.robot j ≠ v`). The hypothesis `hcol` is used via `robotAt_eq_some_iff`. -/
theorem robotAt_eq_none_iff {n r m : ℕ} {c : Config n r m} (hcol : Collisionless c) (v : Node) :
    c.robotAt v = none ↔ ∀ j, c.robot j ≠ v := by
  constructor
  · intro h j hj
    have := (robotAt_eq_some_iff hcol v j).2 hj
    rw [h] at this
    cases this
  · intro h
    unfold Config.robotAt
    rw [List.find?_eq_none]
    intro j _
    simp [h j]

/-- Under `hinj : TilesInj c` (posed tiles occupy distinct nodes), `c.tileAt v = some i` holds exactly when tile `i` is posed (`c.posed i`, i.e. no robot carries it) and at node `v` (`c.pos i = v`). The hypothesis `hinj` is needed for the backward direction, so that the posed tile found at `v` is uniquely `i`. -/
theorem tileAt_eq_some_iff {n r m : ℕ} {c : Config n r m} (hinj : TilesInj c)
    (v : Node) (i : Fin n) : c.tileAt v = some i ↔ c.posed i ∧ c.pos i = v := by
  unfold Config.tileAt
  constructor
  · intro h
    have hp := List.find?_some h
    simpa [Config.posed] using hp
  · intro ⟨hp, hpos⟩
    cases hf : (List.finRange n).find? (fun i' => decide ((∀ j, c.carry j ≠ some i') ∧ c.pos i' = v)) with
    | none =>
      have := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp [Config.posed] at hp
      simp [hp, hpos] at this
    | some i' =>
      have h' : c.posed i' ∧ c.pos i' = v := by simpa [Config.posed] using List.find?_some hf
      have : i' = i := hinj i' i h'.1 hp (h'.2.trans hpos.symm)
      subst this
      rfl

/-- Under `hinj : TilesInj c`, no posed tile is at node `v` (`c.tileAt v = none`) exactly when every posed tile `i` is away from `v` (`∀ i, c.posed i → c.pos i ≠ v`). The hypothesis `hinj` is used via `tileAt_eq_some_iff`. -/
theorem tileAt_eq_none_iff {n r m : ℕ} {c : Config n r m} (hinj : TilesInj c) (v : Node) :
    c.tileAt v = none ↔ ∀ i, c.posed i → c.pos i ≠ v := by
  constructor
  · intro h i hp hpos
    have := (tileAt_eq_some_iff hinj v i).2 ⟨hp, hpos⟩
    rw [h] at this
    cases this
  · intro h
    unfold Config.tileAt
    rw [List.find?_eq_none]
    intro i _
    simp only [decide_eq_true_eq, not_and]
    intro hp
    exact h i hp

/-- If only robot `j₀` can carry a tile, i.e. `hnl : ∀ j, j ≠ j₀ → c.carry j = none`, then tile `i` is posed (`c.posed i`, no robot carries it) exactly when `j₀` does not carry it: `c.carry j₀ ≠ some i`. The hypothesis `hnl` handles every robot other than `j₀`. -/
theorem posed_iff_of_only_leader {n r m : ℕ} {c : Config n r m} (j₀ : Fin r)
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (i : Fin n) :
    c.posed i ↔ c.carry j₀ ≠ some i := by
  unfold Config.posed
  constructor
  · intro h; exact h j₀
  · intro h j
    by_cases hj : j = j₀
    · subst hj; exact h
    · rw [hnl j hj]; simp

theorem loc_eq_pos_of_posed {n r m : ℕ} {c : Config n r m} {i : Fin n} (hp : c.posed i) :
    c.loc i = c.pos i := by
  unfold Config.loc
  have hc : c.carrierOf i = none := by
    unfold Config.carrierOf
    rw [List.find?_eq_none]
    intro j _
    simp [hp j]
  rw [hc]

theorem loc_eq_robot_of_carry {n r m : ℕ} {c : Config n r m} {j₀ : Fin r}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) {i : Fin n} (hc : c.carry j₀ = some i) :
    c.loc i = c.robot j₀ := by
  unfold Config.loc
  have hcar : c.carrierOf i = some j₀ := by
    unfold Config.carrierOf
    cases hf : (List.finRange r).find? (fun j => decide (c.carry j = some i)) with
    | none =>
      have := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
      simp [hc] at this
    | some j' =>
      have hp : c.carry j' = some i := by simpa using List.find?_some hf
      by_cases hj : j' = j₀
      · subst hj; rfl
      · rw [hnl j' hj] at hp; cases hp
  rw [hcar]

theorem foldl_eq_id {α β : Type} (f : α → β → α) (l : List β)
    (hid : ∀ c y, y ∈ l → f c y = c) (c : α) : l.foldl f c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, hid c a (List.mem_cons_self ..)]
    exact ih (fun c' y hy => hid c' y (List.mem_cons_of_mem a hy)) c

theorem foldl_eq_single {α β : Type} (f : α → β → α) (l : List β) (x : β)
    (hnd : l.Nodup) (hx : x ∈ l) (hother : ∀ c y, y ∈ l → y ≠ x → f c y = c) (c : α) :
    l.foldl f c = f c x := by
  induction l generalizing c with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    by_cases hax : a = x
    · subst hax
      exact foldl_eq_id f l (fun c' y hy => hother c' y (List.mem_cons_of_mem a hy)
        (fun h => hnd.1 (h ▸ hy))) (f c a)
    · rw [hother c a (List.mem_cons_self ..) hax]
      exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm hax) hx)
        (fun c' y hy => hother c' y (List.mem_cons_of_mem a hy)) c

theorem nonLeader_no_tileAct (q : Q) (v : View 27 0)
    (hq : q = .pre ∨ q = .retireUp1 ∨ q = .retireDown1 ∨ q = .retired)
    (w : World) (c : Config w.n w.r dlmAlgo.m) (j : Fin w.r) :
    tileAct w c j (trans q v).2 = c := by
  rcases hq with rfl | rfl | rfl | rfl
  · unfold trans
    by_cases h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = true
    · simp only [h1, ↓reduceIte]; by_cases h2 : (v.nbrRobot .rightDown).isNone = true <;> simp [h2, tileAct]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = true
      · simp only [h2, ↓reduceIte]; by_cases h3 : (v.nbrRobot .rightUp).isNone = true <;> simp [h3, tileAct]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (v.nbrTile .right).isNone = true
        · simp [h3, tileAct]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (v.nbrRobot .right).isNone = true <;> simp [h4, tileAct]
  · unfold trans
    by_cases h1 : ((v.nbrRobot .rightUp).isNone && (v.nbrRobot .leftUp).isNone) = true <;> simp [h1, tileAct]
  · unfold trans
    by_cases h1 : ((v.nbrRobot .rightDown).isNone && (v.nbrRobot .leftDown).isNone) = true <;> simp [h1, tileAct]
  · unfold trans
    by_cases h1 : (v.nbrRobot .right).isNone = true <;> simp [h1, tileAct]

theorem tilePhase_only_leader (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ)
    (s : State dlmAlgo w) (j₀ : Fin w.r)
    (hnl : ∀ j, j ≠ j₀ → Q.ofFin (s.1 j) = .pre ∨ Q.ofFin (s.1 j) = .retireUp1 ∨
      Q.ofFin (s.1 j) = .retireDown1 ∨ Q.ofFin (s.1 j) = .retired) :
    tilePhase dlmAlgo w act t s =
      if act t j₀ then tileAct w s.2 j₀ (decision dlmAlgo w t s j₀).2.1 else s.2 := by
  unfold tilePhase
  rw [foldl_eq_single _ _ j₀ (List.nodup_finRange w.r) (List.mem_finRange j₀)]
  · rfl
  · intro c y _ hy
    unfold tileStep
    split_ifs with hact
    · exact nonLeader_no_tileAct (Q.ofFin (s.1 y)) (view dlmAlgo w t s y) (hnl y hy) w c y
    · rfl

/-! ## Section 4: Global Invariant -/

def TileLayout (w : World) (t : ℕ) (b₀ : Bool) (c : Config w.n w.r dlmAlgo.m)
    (L : ℕ) (hole : Option ℕ) (extra : Node → Prop) : Prop :=
  TilesInj c ∧
  (∀ i, c.posed i →
    ((∃ x : ℕ, x < L ∧ hole ≠ some x ∧ c.pos i = ((x : ℤ), 0)) ∨
     (extra (c.pos i) ∧ (c.pos i).2 = sgn b₀) ∨
     ((c.pos i).2 = 2 * sgn b₀ ∧ w.faultyAt t i = true))) ∧
  (∀ x : ℕ, x < L → hole ≠ some x → ∃ i, c.posed i ∧ c.pos i = ((x : ℤ), 0))

theorem TileLayout.mono_time {w : World} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t₁ b₀ c L hole extra) :
    TileLayout w t₂ b₀ c L hole extra := by
  refine ⟨h.1, fun i hp => ?_, h.2.2⟩
  rcases h.2.1 i hp with h1 | h2 | ⟨hy, hf⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hy, faultyAt_mono w ht i hf⟩)

theorem TileLayout.with_robot_inbox {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t b₀ c L hole extra) (rob : Fin w.r → Node)
    (inb : Fin w.r → Dir → Option (Fin 0)) :
    TileLayout w t b₀ { c with robot := rob, inbox := inb } L hole extra := h

theorem TileLayout.tileAt_L0_some {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t b₀ c L hole extra) {x : ℕ} (hx : x < L) (hh : hole ≠ some x) :
    ∃ i, c.tileAt ((x : ℤ), 0) = some i ∧ c.posed i ∧ c.pos i = ((x : ℤ), 0) := by
  obtain ⟨i, hp, hpos⟩ := h.2.2 x hx hh
  exact ⟨i, (tileAt_eq_some_iff h.1 _ i).2 ⟨hp, hpos⟩, hp, hpos⟩

theorem TileLayout.tileAt_L0_none_of_ge {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t b₀ c L hole extra) {x : ℤ} (hx : x < 0 ∨ (L : ℤ) ≤ x) :
    c.tileAt (x, 0) = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  have hs := sgn_ne_zero b₀
  rcases h.2.1 i hp with ⟨x', hx', _, hpi⟩ | ⟨_, hy⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi
    have := congrArg Prod.fst hpi
    simp at this
    omega
  · rw [hpos] at hy; simp at hy; exact hs hy.symm
  · rw [hpos] at hy; simp at hy; omega

theorem TileLayout.tileAt_L0_hole_none {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L x : ℕ} {extra : Node → Prop}
    (h : TileLayout w t b₀ c L (some x) extra) :
    c.tileAt ((x : ℤ), 0) = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  have hs := sgn_ne_zero b₀
  rcases h.2.1 i hp with ⟨x', _, hne, hpi⟩ | ⟨_, hy⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi
    have := congrArg Prod.fst hpi
    simp at this
    exact hne (congrArg some (by omega))
  · rw [hpos] at hy; simp at hy; exact hs hy.symm
  · rw [hpos] at hy; simp at hy; omega

theorem TileLayout.tileAt_extra_none {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t b₀ c L hole extra) {p : Node} (hp2 : p.2 = sgn b₀) (hne : ¬ extra p) :
    c.tileAt p = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  have hs := sgn_ne_zero b₀
  rcases h.2.1 i hp with ⟨_, _, _, hpi⟩ | ⟨he, _⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi; have := congrArg Prod.snd hpi; simp at this; omega
  · rw [hpos] at he; exact hne he
  · rw [hpos] at hy; omega

def NonLeaderInv (w : World) (j₀ : Fin w.r) (st : State dlmAlgo w) : Prop :=
  ∀ j, j ≠ j₀ →
    st.2.carry j = none ∧
    ((Q.ofFin (st.1 j) = .pre ∧ (st.2.robot j).2 = 0 ∧ 0 ≤ (st.2.robot j).1 ∧ (st.2.robot j).1 < w.n ∧
        (Q.ofFin (st.1 j₀) = .pre → (st.2.robot j).1 < (st.2.robot j₀).1) ∧
        (∀ x : ℕ, Q.ofFin (st.1 j₀) = .leaderSweep →
          st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) → (st.2.robot j).1 ≤ (x : ℤ)) ∧
        ¬ (Q.ofFin (st.1 j₀)).isPhase2) ∨
     (Q.ofFin (st.1 j) = .retireDown1 ∧ w.mirror j = w.mirror j₀ ∧ (st.2.robot j).2 = -sgn (w.mirror j₀)) ∨
     (Q.ofFin (st.1 j) = .retireUp1 ∧ w.mirror j ≠ w.mirror j₀ ∧ (st.2.robot j).2 = -sgn (w.mirror j₀)) ∨
     (Q.ofFin (st.1 j) = .retired ∧ (st.2.robot j).2 = -2 * sgn (w.mirror j₀)))

def LeaderInvAt (w : World) (t : ℕ) (j₀ : Fin w.r) (st : State dlmAlgo w) (L : ℕ) : Q → Prop
  | .pre =>
      L = w.n ∧ TileLayout w t (w.mirror j₀) st.2 w.n none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < w.n ∧ st.2.robot j₀ = ((x : ℤ), 0)
  | .leaderSweep =>
      L = w.n ∧ TileLayout w t (w.mirror j₀) st.2 w.n none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < w.n ∧ st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀)
  | .scanRight | .scanLeft =>
      1 ≤ L ∧ TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0)
  | .fetchRight =>
      2 ≤ L ∧ TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      (∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0)) ∧
      (∃ xf : ℕ, xf + 1 < L ∧ ∃ i, st.2.posed i ∧ st.2.pos i = ((xf : ℤ), 0) ∧ w.faultyAt t i = true)
  | .carryLeft =>
      1 ≤ L ∧ TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ (∃ R, st.2.carry j₀ = some R) ∧
      (∃ x : ℕ, x ≤ L ∧ st.2.robot j₀ = ((x : ℤ), 0)) ∧
      (∃ xf : ℕ, xf < L ∧ (xf : ℤ) ≤ (st.2.robot j₀).1 ∧
        ∃ i, st.2.posed i ∧ st.2.pos i = ((xf : ℤ), 0) ∧ w.faultyAt t i = true)
  | .swap1 =>
      1 ≤ L ∧ TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ (∃ R, st.2.carry j₀ = some R) ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧
      ∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true
  | .swap2 =>
      1 ≤ L ∧ TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ (∃ R, st.2.carry j₀ = some R) ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uR (w.mirror j₀) ∧
      ∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true
  | .swap3 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uR (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L none (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true)
  | .swap4 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧
      TileLayout w t (w.mirror j₀) st.2 L none (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true)
  | .swap5 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x) (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.carry j₀ = some F ∧ w.faultyAt t F = true)
  | .swap6 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x) (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.carry j₀ = some F ∧ w.faultyAt t F = true)
  | .swap7 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x)
        (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀) ∨ p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .swap8 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uR (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x)
        (fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀) ∨ p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ R, st.2.posed R ∧ st.2.pos R = ((x : ℤ), 0) + uR (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .swap9 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uR (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x) (fun p => p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ R, st.2.carry j₀ = some R) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .swap10 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧
      TileLayout w t (w.mirror j₀) st.2 L (some x) (fun p => p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ R, st.2.carry j₀ = some R) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .swap11 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧
      TileLayout w t (w.mirror j₀) st.2 L none (fun p => p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .swap12 =>
      1 ≤ L ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, x < L ∧ st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) ∧
      TileLayout w t (w.mirror j₀) st.2 L none (fun p => p = ((x : ℤ), 0) + uL (w.mirror j₀)) ∧
      (∃ F, st.2.posed F ∧ st.2.pos F = ((x : ℤ), 0) + uL (w.mirror j₀) ∧ w.faultyAt t F = true)
  | .disposeUp1 =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧
      (∃ F, st.2.carry j₀ = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0)
  | .disposeUp2 =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧
      (∃ F, st.2.carry j₀ = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀)
  | .disposePlace =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧
      (∃ F, st.2.carry j₀ = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀)
  | .returnDown1 =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀)
  | .returnDown2 =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uR (w.mirror j₀)
  | .returnLeft =>
      TileLayout w t (w.mirror j₀) st.2 L none (fun _ => False) ∧ st.2.carry j₀ = none ∧
      ∃ x : ℤ, (1 ≤ L → 0 ≤ x) ∧ st.2.robot j₀ = (x, 0)
  | .retireUp1 | .retireDown1 | .retired => False

def LeaderInv (w : World) (t : ℕ) (j₀ : Fin w.r) (st : State dlmAlgo w) : Prop :=
  ∃ L : ℕ, LeaderInvAt w t j₀ st L (Q.ofFin (st.1 j₀))

def Inv (w : World) (t : ℕ) (j₀ : Fin w.r) (st : State dlmAlgo w) : Prop :=
  Collisionless st.2 ∧ NonLeaderInv w j₀ st ∧ LeaderInv w t j₀ st

/-! ## Section 5: TileLayout Mutation Lemmas -/

theorem tileAct_lift_eq {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hc : c.carry j₀ = none) (ht : c.tileAt (c.robot j₀) = some i₀) :
    tileAct w c j₀ .lift = { c with carry := Function.update c.carry j₀ (some i₀) } := by
  simp [tileAct, hc, ht]

theorem tileAct_place_eq {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hc : c.carry j₀ = some i₀) (ht : c.tileAt (c.robot j₀) = none) :
    tileAct w c j₀ .place =
      { c with carry := Function.update c.carry j₀ none, pos := Function.update c.pos i₀ (c.robot j₀) } := by
  simp [tileAct, hc, ht]

theorem posed_lift_iff {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = none)
    (ht : c.tileAt (c.robot j₀) = some i₀) (i : Fin w.n) :
    (tileAct w c j₀ .lift).posed i ↔ c.posed i ∧ i ≠ i₀ := by
  rw [tileAct_lift_eq hc ht]
  have hnl' : ∀ j, j ≠ j₀ → Function.update c.carry j₀ (some i₀) j = none := fun j hj => by
    rw [Function.update_of_ne hj]; exact hnl j hj
  rw [posed_iff_of_only_leader j₀ hnl' i, posed_iff_of_only_leader j₀ hnl i]
  simp [hc, eq_comm]

theorem tilesInj_lift {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = none)
    (ht : c.tileAt (c.robot j₀) = some i₀) (hinj : TilesInj c) :
    TilesInj (tileAct w c j₀ .lift) := by
  intro i₁ i₂ hp₁ hp₂ hpos
  rw [posed_lift_iff hnl hc ht] at hp₁ hp₂
  rw [tileAct_lift_eq hc ht] at hpos
  exact hinj i₁ i₂ hp₁.1 hp₂.1 hpos

theorem posed_place_iff {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = some i₀)
    (ht : c.tileAt (c.robot j₀) = none) (i : Fin w.n) :
    (tileAct w c j₀ .place).posed i ↔ c.posed i ∨ i = i₀ := by
  rw [tileAct_place_eq hc ht]
  have hnl' : ∀ j, j ≠ j₀ → Function.update c.carry j₀ none j = none := fun j hj => by
    rw [Function.update_of_ne hj]; exact hnl j hj
  rw [posed_iff_of_only_leader j₀ hnl' i, posed_iff_of_only_leader j₀ hnl i]
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, hc, Option.some.injEq,
    true_iff]
  by_cases hi : i = i₀
  · exact Or.inr hi
  · exact Or.inl (Ne.symm hi)

theorem tilesInj_place {w : World} {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = some i₀)
    (ht : c.tileAt (c.robot j₀) = none) (hinj : TilesInj c) :
    TilesInj (tileAct w c j₀ .place) := by
  have hnone := (tileAt_eq_none_iff hinj (c.robot j₀)).1 ht
  intro i₁ i₂ hp₁ hp₂ hpos
  rw [posed_place_iff hnl hc ht] at hp₁ hp₂
  rw [tileAct_place_eq hc ht] at hpos
  dsimp only at hpos
  by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
  · exact h1.trans h2.symm
  · subst h1
    rw [Function.update_self, Function.update_of_ne h2] at hpos
    rcases hp₂ with hp₂ | h2'
    · exact False.elim (hnone i₂ hp₂ hpos.symm)
    · exact False.elim (h2 h2')
  · subst h2
    rw [Function.update_of_ne h1, Function.update_self] at hpos
    rcases hp₁ with hp₁ | h1'
    · exact False.elim (hnone i₁ hp₁ hpos)
    · exact False.elim (h1 h1')
  · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hpos
    rcases hp₁ with hp₁ | h1'
    · rcases hp₂ with hp₂ | h2'
      · exact hinj i₁ i₂ hp₁ hp₂ hpos
      · exact False.elim (h2 h2')
    · exact False.elim (h1 h1')

theorem TileLayout.lift_L0_right {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L : ℕ} {i₀ : Fin w.n}
    (hL : 1 ≤ L) (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = none)
    (hrob : c.robot j₀ = (((L - 1 : ℕ) : ℤ), 0))
    (hlay : TileLayout w t b₀ c L none (fun _ => False))
    (ht : c.tileAt (c.robot j₀) = some i₀) :
    TileLayout w t b₀ (tileAct w c j₀ .lift) (L - 1) none (fun _ => False) := by
  have hti := (tileAt_eq_some_iff hlay.1 _ i₀).1 ht
  refine ⟨tilesInj_lift hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_lift_iff hnl hc ht] at hp
    rw [tileAct_lift_eq hc ht]
    dsimp only
    rcases hlay.2.1 i hp.1 with ⟨x, hx, _, hpos⟩ | ⟨hf, _⟩ | h3
    · refine Or.inl ⟨x, ?_, by simp, hpos⟩
      by_contra hge
      have hx' : x = L - 1 := by omega
      subst hx'
      have heq : i = i₀ := hlay.1 i i₀ hp.1 hti.1 (hpos.trans (hrob.symm.trans hti.2.symm))
      exact hp.2 heq
    · exact False.elim hf
    · exact Or.inr (Or.inr h3)
  · intro x hx _
    obtain ⟨i, hp, hpos⟩ := hlay.2.2 x (by omega) (by simp)
    refine ⟨i, (posed_lift_iff hnl hc ht i).2 ⟨hp, ?_⟩, ?_⟩
    · intro hEq
      subst hEq
      have := hpos.symm.trans (hti.2.trans hrob)
      have := congrArg Prod.fst this
      simp at this
      omega
    · rw [tileAct_lift_eq hc ht]; exact hpos

theorem TileLayout.lift_L0_hole {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L x : ℕ} {extra : Node → Prop} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = none)
    (hrob : c.robot j₀ = ((x : ℤ), 0))
    (hlay : TileLayout w t b₀ c L none extra)
    (ht : c.tileAt (c.robot j₀) = some i₀) :
    TileLayout w t b₀ (tileAct w c j₀ .lift) L (some x) extra := by
  have hti := (tileAt_eq_some_iff hlay.1 _ i₀).1 ht
  refine ⟨tilesInj_lift hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_lift_iff hnl hc ht] at hp
    rw [tileAct_lift_eq hc ht]
    dsimp only
    rcases hlay.2.1 i hp.1 with ⟨x', hx', _, hpos⟩ | h2 | h3
    · refine Or.inl ⟨x', hx', ?_, hpos⟩
      intro hEq
      have hxEq : x = x' := Option.some.inj hEq
      subst hxEq
      exact hp.2 (hlay.1 i i₀ hp.1 hti.1 (hpos.trans (hrob.symm.trans hti.2.symm)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro x' hx' hne
    obtain ⟨i, hp, hpos⟩ := hlay.2.2 x' hx' (by simp)
    refine ⟨i, (posed_lift_iff hnl hc ht i).2 ⟨hp, ?_⟩, ?_⟩
    · intro hEq
      subst hEq
      have := hpos.symm.trans (hti.2.trans hrob)
      have := congrArg Prod.fst this
      simp at this
      exact hne (congrArg some (by omega))
    · rw [tileAct_lift_eq hc ht]; exact hpos

theorem TileLayout.lift_extra {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L : ℕ} {hole : Option ℕ} {extra extra' : Node → Prop}
    {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = none)
    (hlay : TileLayout w t b₀ c L hole extra)
    (ht : c.tileAt (c.robot j₀) = some i₀)
    (hrob2 : (c.robot j₀).2 = sgn b₀)
    (hex : ∀ p, extra p → p ≠ c.robot j₀ → extra' p) :
    TileLayout w t b₀ (tileAct w c j₀ .lift) L hole extra' := by
  have hti := (tileAt_eq_some_iff hlay.1 _ i₀).1 ht
  refine ⟨tilesInj_lift hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_lift_iff hnl hc ht] at hp
    rw [tileAct_lift_eq hc ht]
    dsimp only
    rcases hlay.2.1 i hp.1 with h1 | ⟨he, hy⟩ | h3
    · exact Or.inl h1
    · refine Or.inr (Or.inl ⟨hex (c.pos i) he ?_, hy⟩)
      intro hEq
      exact hp.2 (hlay.1 i i₀ hp.1 hti.1 (hEq.trans hti.2.symm))
    · exact Or.inr (Or.inr h3)
  · intro x' hx' hne
    obtain ⟨i, hp, hpos⟩ := hlay.2.2 x' hx' hne
    refine ⟨i, (posed_lift_iff hnl hc ht i).2 ⟨hp, ?_⟩, ?_⟩
    · intro hEq
      subst hEq
      have := hpos.symm.trans hti.2
      have := congrArg Prod.snd this
      simp at this
      exact sgn_ne_zero b₀ (hrob2.symm.trans this.symm)
    · rw [tileAct_lift_eq hc ht]; exact hpos

theorem TileLayout.place_extra {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L : ℕ} {hole : Option ℕ} {extra extra' : Node → Prop}
    {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = some i₀)
    (hlay : TileLayout w t b₀ c L hole extra)
    (ht : c.tileAt (c.robot j₀) = none)
    (hrob2 : (c.robot j₀).2 = sgn b₀)
    (hex1 : ∀ p, extra p → extra' p) (hex2 : extra' (c.robot j₀)) :
    TileLayout w t b₀ (tileAct w c j₀ .place) L hole extra' := by
  refine ⟨tilesInj_place hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_place_iff hnl hc ht] at hp
    rw [tileAct_place_eq hc ht]
    dsimp only
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact Or.inr (Or.inl ⟨hex2, hrob2⟩)
    · rw [Function.update_of_ne hi]
      rcases hp with hp | hEq
      · rcases hlay.2.1 i hp with h1 | ⟨he, hy⟩ | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨hex1 _ he, hy⟩)
        · exact Or.inr (Or.inr h3)
      · exact False.elim (hi hEq)
  · intro x' hx' hne
    obtain ⟨i, hp, hpos⟩ := hlay.2.2 x' hx' hne
    have hi : i ≠ i₀ := by
      intro hEq; subst hEq
      exact hp j₀ hc
    refine ⟨i, (posed_place_iff hnl hc ht i).2 (Or.inl hp), ?_⟩
    rw [tileAct_place_eq hc ht]; dsimp only
    rw [Function.update_of_ne hi]; exact hpos

theorem TileLayout.place_L0_hole {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L x : ℕ} {extra : Node → Prop} {i₀ : Fin w.n}
    (hx : x < L) (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = some i₀)
    (hrob : c.robot j₀ = ((x : ℤ), 0))
    (hlay : TileLayout w t b₀ c L (some x) extra)
    (ht : c.tileAt (c.robot j₀) = none) :
    TileLayout w t b₀ (tileAct w c j₀ .place) L none extra := by
  refine ⟨tilesInj_place hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_place_iff hnl hc ht] at hp
    rw [tileAct_place_eq hc ht]
    dsimp only
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      exact Or.inl ⟨x, hx, by simp, hrob⟩
    · rw [Function.update_of_ne hi]
      rcases hp with hp | hEq
      · rcases hlay.2.1 i hp with ⟨x', hx', _, hpos⟩ | h2 | h3
        · exact Or.inl ⟨x', hx', by simp, hpos⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · exact False.elim (hi hEq)
  · intro x' hx' _
    by_cases hxx : x' = x
    · subst hxx
      refine ⟨i₀, (posed_place_iff hnl hc ht i₀).2 (Or.inr rfl), ?_⟩
      rw [tileAct_place_eq hc ht]; dsimp only; rw [Function.update_self]; exact hrob
    · obtain ⟨i, hp, hpos⟩ := hlay.2.2 x' hx' (fun h => hxx (Option.some.inj h).symm)
      have hi : i ≠ i₀ := fun hEq => hp j₀ (hEq ▸ hc)
      refine ⟨i, (posed_place_iff hnl hc ht i).2 (Or.inl hp), ?_⟩
      rw [tileAct_place_eq hc ht]; dsimp only; rw [Function.update_of_ne hi]; exact hpos

theorem TileLayout.place_disposed {w : World} {t : ℕ} {b₀ : Bool}
    {c : Config w.n w.r dlmAlgo.m} {j₀ : Fin w.r} {L : ℕ} {i₀ : Fin w.n}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hc : c.carry j₀ = some i₀)
    (hlay : TileLayout w t b₀ c L none (fun _ => False))
    (ht : c.tileAt (c.robot j₀) = none)
    (hrob2 : (c.robot j₀).2 = 2 * sgn b₀) (hf : w.faultyAt t i₀ = true) :
    TileLayout w t b₀ (tileAct w c j₀ .place) L none (fun _ => False) := by
  refine ⟨tilesInj_place hnl hc ht hlay.1, ?_, ?_⟩
  · intro i hp
    rw [posed_place_iff hnl hc ht] at hp
    rw [tileAct_place_eq hc ht]
    dsimp only
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]; exact Or.inr (Or.inr ⟨hrob2, hf⟩)
    · rw [Function.update_of_ne hi]
      rcases hp with hp | hEq
      · exact hlay.2.1 i hp
      · exact False.elim (hi hEq)
  · intro x' hx' hne
    obtain ⟨i, hp, hpos⟩ := hlay.2.2 x' hx' hne
    have hi : i ≠ i₀ := fun hEq => hp j₀ (hEq ▸ hc)
    refine ⟨i, (posed_place_iff hnl hc ht i).2 (Or.inl hp), ?_⟩
    rw [tileAct_place_eq hc ht]; dsimp only; rw [Function.update_of_ne hi]; exact hpos

/-! ## Section 6: Initial Invariant and Leader Existence -/

theorem exists_leader (w : World) (h1 : 1 ≤ w.r) (hinj : Function.Injective w.start) :
    ∃ j₀ : Fin w.r, ∀ j, j ≠ j₀ → (w.start j : ℕ) < (w.start j₀ : ℕ) := by
  have hne : (Finset.univ : Finset (Fin w.r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin w.r => (w.start j : ℕ)) hne
  refine ⟨j₀, fun j hj => ?_⟩
  have hle : (w.start j : ℕ) ≤ (w.start j₀ : ℕ) := hmax j (Finset.mem_univ j)
  have hne' : (w.start j : ℕ) ≠ (w.start j₀ : ℕ) := fun h => hj (hinj (Fin.ext h))
  omega

theorem inv_init (w : World) (act : ℕ → Fin w.r → Bool)
    (hinj : Function.Injective w.start) (j₀ : Fin w.r)
    (hlead : ∀ j, j ≠ j₀ → (w.start j : ℕ) < (w.start j₀ : ℕ)) :
    Inv w 0 j₀ (run dlmAlgo w act 0) := by
  have hcol : Collisionless (init dlmAlgo w) := by
    intro j₁ j₂ h
    have := congrArg Prod.fst h
    simp only [init] at this
    exact hinj (Fin.ext (by omega))
  have hlay : TileLayout w 0 (w.mirror j₀) (init dlmAlgo w) w.n none (fun _ => False) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ _ _ h
      have := congrArg Prod.fst h
      simp only [init] at this
      exact Fin.ext (by omega)
    · intro i _
      exact Or.inl ⟨i.1, i.isLt, by simp, rfl⟩
    · intro x hx _
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      intro j; simp [init]
  refine ⟨hcol, ?_, ?_⟩
  · intro j hj
    refine ⟨rfl, Or.inl ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [run, dlmAlgo]
    · simp [run, init]
    · simp only [run, init]; exact_mod_cast (w.start j).isLt
    · intro _
      simp only [run, init]
      exact_mod_cast hlead j hj
    · intro x hq; simp [run, dlmAlgo] at hq
    · simp [run, dlmAlgo, Q.isPhase2]
  · unfold LeaderInv
    refine ⟨w.n, ?_⟩
    dsimp only [run, dlmAlgo, Q.ofFin_toFin, LeaderInvAt]
    exact ⟨rfl, hlay, rfl, (w.start j₀).1, (w.start j₀).isLt, rfl⟩

/-! ## Section 7: Step Preservation -/

theorem inv_nonLeader_carry {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) : ∀ j, j ≠ j₀ → st.2.carry j = none :=
  fun j hj => (hinv.2.1 j hj).1

theorem inv_nonLeader_states {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) :
    ∀ j, j ≠ j₀ → Q.ofFin (st.1 j) = .pre ∨ Q.ofFin (st.1 j) = .retireUp1 ∨
      Q.ofFin (st.1 j) = .retireDown1 ∨ Q.ofFin (st.1 j) = .retired := by
  intro j hj
  rcases (hinv.2.1 j hj).2 with h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inr h.1))

theorem inv_nonLeader_ne_sweep {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) {j : Fin w.r} (hj : j ≠ j₀) :
    Q.ofFin (st.1 j) ≠ .leaderSweep := by
  rcases inv_nonLeader_states hinv j hj with h | h | h | h <;> rw [h] <;> decide

theorem inv_tilePhase {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st) :
    tilePhase dlmAlgo w act t st =
      if act t j₀ then tileAct w st.2 j₀ (decision dlmAlgo w t st j₀).2.1 else st.2 :=
  tilePhase_only_leader w act t st j₀ (inv_nonLeader_states hinv)

theorem isSweepNbr_iff {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) (j : Fin w.r) (d : Dir) :
    isSweepNbr ((view dlmAlgo w t st j).nbrRobot d) = true ↔
      Q.ofFin (st.1 j₀) = .leaderSweep ∧ st.2.robot j₀ = st.2.robot j + stepDir (w.mirror j) d := by
  rw [view_nbrRobot]; unfold isSweepNbr
  cases hr : st.2.robotAt (st.2.robot j + stepDir (w.mirror j) d) with
  | none =>
    simp only [Option.map_none, Bool.false_eq_true, false_iff, not_and]
    intro _ hpos
    have := (robotAt_eq_some_iff hinv.1 _ j₀).2 hpos
    rw [hr] at this; cases this
  | some j' =>
    have hpos' := (robotAt_eq_some_iff hinv.1 _ j').1 hr
    simp only [Option.map_some, decide_eq_true_eq]
    constructor
    · intro hq
      have hq' : Q.ofFin (st.1 j') = .leaderSweep := by rw [hq, Q.ofFin_toFin]
      by_cases hjj : j' = j₀
      · subst hjj; exact ⟨hq', hpos'⟩
      · exact False.elim (inv_nonLeader_ne_sweep hinv hjj hq')
    · rintro ⟨hq₀, hpos₀⟩
      have hjj : j' = j₀ := hinv.1 j' j₀ (hpos'.trans hpos₀.symm)
      subst hjj
      rw [← hq₀]
      exact (Q.toFin_ofFin (st.1 j')).symm

theorem isSweepNbr_eq_false_of_ne {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) (hq : Q.ofFin (st.1 j₀) ≠ .leaderSweep) (j : Fin w.r) (d : Dir) :
    isSweepNbr ((view dlmAlgo w t st j).nbrRobot d) = false := by
  rw [Bool.eq_false_iff]; intro h; exact hq ((isSweepNbr_iff hinv j d).1 h).1

theorem nonLeader_pre_sees_sweep {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) {j : Fin w.r} (hj : j ≠ j₀) (hpre : Q.ofFin (st.1 j) = .pre)
    (hy : (st.2.robot j).2 = 0) :
    (isSweepNbr ((view dlmAlgo w t st j).nbrRobot .rightUp) ||
      isSweepNbr ((view dlmAlgo w t st j).nbrRobot .leftUp)) = true ↔
      (Q.ofFin (st.1 j₀) = .leaderSweep ∧ w.mirror j = w.mirror j₀ ∧
        ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) ∧
          ((st.2.robot j).1 = (x : ℤ) ∨ (st.2.robot j).1 = (x : ℤ) - 1)) := by
  rw [Bool.or_eq_true, isSweepNbr_iff hinv, isSweepNbr_iff hinv]
  constructor
  · intro h
    have hq₀ : Q.ofFin (st.1 j₀) = .leaderSweep := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    obtain ⟨L, hL⟩ := hinv.2.2
    rw [hq₀] at hL
    obtain ⟨_, _, _, x, _, hrob₀⟩ := hL
    have hs := sgn_ne_zero (w.mirror j₀)
    rcases h with ⟨_, heq⟩ | ⟨_, heq⟩
    · have hy2 : (st.2.robot j₀).2 = (st.2.robot j + stepDir (w.mirror j) .rightUp).2 :=
        congrArg Prod.snd heq
      rw [hrob₀] at hy2
      simp only [Prod.snd_add, uL_snd, hy, zero_add] at hy2
      have hm : w.mirror j = w.mirror j₀ := by
        cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
          simp [h1, h2, sgn, stepDir, flipDir, Line.Dir.vec] at hy2 ⊢
      refine ⟨hq₀, hm, x, hrob₀, Or.inr ?_⟩
      rw [hrob₀, hm] at heq
      have hx1 := congrArg Prod.fst heq
      cases h2 : w.mirror j₀ <;> simp [h2, uL, stepDir, flipDir, Line.Dir.vec] at hx1 <;> omega
    · have hy2 : (st.2.robot j₀).2 = (st.2.robot j + stepDir (w.mirror j) .leftUp).2 :=
        congrArg Prod.snd heq
      rw [hrob₀] at hy2
      simp only [Prod.snd_add, uL_snd, hy, zero_add] at hy2
      have hm : w.mirror j = w.mirror j₀ := by
        cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
          simp [h1, h2, sgn, stepDir, flipDir, Line.Dir.vec] at hy2 ⊢
      refine ⟨hq₀, hm, x, hrob₀, Or.inl ?_⟩
      rw [hrob₀, hm] at heq
      have hx1 := congrArg Prod.fst heq
      cases h2 : w.mirror j₀ <;> simp [h2, uL, stepDir, flipDir, Line.Dir.vec] at hx1 <;> omega
  · rintro ⟨hq₀, hm, x, hrob₀, hx | hx⟩
    · refine Or.inr ⟨hq₀, ?_⟩
      rw [hrob₀, hm]
      cases h2 : w.mirror j₀ <;> ext <;>
        simp [h2, uL, stepDir, flipDir, Line.Dir.vec, hx, hy]
    · refine Or.inl ⟨hq₀, ?_⟩
      rw [hrob₀, hm]
      cases h2 : w.mirror j₀ <;> ext <;>
        simp [h2, uL, stepDir, flipDir, Line.Dir.vec, hx, hy] <;> omega

theorem nonLeader_pre_sees_sweep_down {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) {j : Fin w.r} (hj : j ≠ j₀) (hpre : Q.ofFin (st.1 j) = .pre)
    (hy : (st.2.robot j).2 = 0) :
    (isSweepNbr ((view dlmAlgo w t st j).nbrRobot .rightDown) ||
      isSweepNbr ((view dlmAlgo w t st j).nbrRobot .leftDown)) = true ↔
      (Q.ofFin (st.1 j₀) = .leaderSweep ∧ w.mirror j ≠ w.mirror j₀ ∧
        ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) ∧
          ((st.2.robot j).1 = (x : ℤ) ∨ (st.2.robot j).1 = (x : ℤ) - 1)) := by
  rw [Bool.or_eq_true, isSweepNbr_iff hinv, isSweepNbr_iff hinv]
  constructor
  · intro h
    have hq₀ : Q.ofFin (st.1 j₀) = .leaderSweep := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    obtain ⟨L, hL⟩ := hinv.2.2
    rw [hq₀] at hL
    obtain ⟨_, _, _, x, _, hrob₀⟩ := hL
    rcases h with ⟨_, heq⟩ | ⟨_, heq⟩
    · have hy2 : (st.2.robot j₀).2 = (st.2.robot j + stepDir (w.mirror j) .rightDown).2 :=
        congrArg Prod.snd heq
      rw [hrob₀] at hy2
      simp only [Prod.snd_add, uL_snd, hy, zero_add] at hy2
      have hm : w.mirror j ≠ w.mirror j₀ := by
        cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
          simp [h1, h2, sgn, stepDir, flipDir, Line.Dir.vec] at hy2 ⊢
      refine ⟨hq₀, hm, x, hrob₀, Or.inr ?_⟩
      rw [hrob₀] at heq
      have hx1 := congrArg Prod.fst heq
      cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
        simp [h1, h2, uL, stepDir, flipDir, Line.Dir.vec] at hm hx1 <;> omega
    · have hy2 : (st.2.robot j₀).2 = (st.2.robot j + stepDir (w.mirror j) .leftDown).2 :=
        congrArg Prod.snd heq
      rw [hrob₀] at hy2
      simp only [Prod.snd_add, uL_snd, hy, zero_add] at hy2
      have hm : w.mirror j ≠ w.mirror j₀ := by
        cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
          simp [h1, h2, sgn, stepDir, flipDir, Line.Dir.vec] at hy2 ⊢
      refine ⟨hq₀, hm, x, hrob₀, Or.inl ?_⟩
      rw [hrob₀] at heq
      have hx1 := congrArg Prod.fst heq
      cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
        simp [h1, h2, uL, stepDir, flipDir, Line.Dir.vec] at hm hx1 <;> omega
  · rintro ⟨hq₀, hm, x, hrob₀, hx | hx⟩
    · refine Or.inr ⟨hq₀, ?_⟩
      rw [hrob₀]
      cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
        simp [h1, h2] at hm <;> ext <;>
        simp [h1, h2, uL, stepDir, flipDir, Line.Dir.vec, hx, hy]
    · refine Or.inl ⟨hq₀, ?_⟩
      rw [hrob₀]
      cases h1 : w.mirror j <;> cases h2 : w.mirror j₀ <;>
        simp [h1, h2] at hm <;> ext <;>
        simp [h1, h2, uL, stepDir, flipDir, Line.Dir.vec, hx, hy] <;> omega

/-- Summary of what a non-leader `j ≠ j₀` does in one step (whether active or not). -/
inductive NonLeaderMove (w : World) (j₀ : Fin w.r) (st : State dlmAlgo w) (j : Fin w.r)
    (q' : Q) (p' : Node) : Prop
  | stay : q' = Q.ofFin (st.1 j) → p' = st.2.robot j → NonLeaderMove w j₀ st j q' p'
  | preRight :
      Q.ofFin (st.1 j) = .pre → q' = .pre →
      p' = st.2.robot j + (1, 0) →
      st.2.robotAt (st.2.robot j + (1, 0)) = none →
      (st.2.robot j).1 + 1 < w.n →
      (Q.ofFin (st.1 j₀) = .pre → (st.2.robot j).1 + 1 < (st.2.robot j₀).1) →
      (∀ x : ℕ, Q.ofFin (st.1 j₀) = .leaderSweep →
        st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) → (st.2.robot j).1 + 2 ≤ (x : ℤ)) →
      NonLeaderMove w j₀ st j q' p'
  | preRetire :
      Q.ofFin (st.1 j) = .pre →
      q' = (if w.mirror j = w.mirror j₀ then .retireDown1 else .retireUp1) →
      p' = st.2.robot j + dR (w.mirror j₀) →
      st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none →
      NonLeaderMove w j₀ st j q' p'
  | retireTo2 :
      (Q.ofFin (st.1 j) = .retireDown1 ∨ Q.ofFin (st.1 j) = .retireUp1) →
      q' = .retired →
      p' = st.2.robot j + dR (w.mirror j₀) →
      st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none →
      st.2.robotAt (st.2.robot j + dL (w.mirror j₀)) = none →
      NonLeaderMove w j₀ st j q' p'
  | retiredRight :
      Q.ofFin (st.1 j) = .retired → q' = .retired →
      p' = st.2.robot j + (1, 0) →
      st.2.robotAt (st.2.robot j + (1, 0)) = none →
      NonLeaderMove w j₀ st j q' p'

theorem moveTo_of_none {w : World} {c : Config w.n w.r dlmAlgo.m} {j : Fin w.r} {d : Dir}
    (h : c.robotAt (c.robot j + stepDir (w.mirror j) d) = none) :
    moveTo w c j (.move d) = c.robot j + stepDir (w.mirror j) d := by
  simp [moveTo, orient_vec, h]

theorem nonLeader_step_move {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st) {j : Fin w.r} (hj : j ≠ j₀) :
    NonLeaderMove w j₀ st j
      (Q.ofFin (statePhase dlmAlgo w act t st j))
      (movePhase dlmAlgo w act t st j) := by
  unfold statePhase movePhase
  by_cases hact : act t j = true
  · simp only [hact, ↓reduceIte, decision, dlmAlgo, Q.ofFin_toFin]
    let v : View 27 0 := view dlmAlgo w t st j
    change NonLeaderMove w j₀ st j (trans (Q.ofFin (st.1 j)) v).1
      (moveTo w st.2 j (trans (Q.ofFin (st.1 j)) v).2)
    have hv_rob : ∀ d, v.nbrRobot d = (st.2.robotAt (st.2.robot j + stepDir (w.mirror j) d)).map
        (fun j' => (st.1 j', (st.2.carry j').isSome)) := fun d => view_nbrRobot w t st j d
    have hv_tile : ∀ d, v.nbrTile d = (st.2.tileAt (st.2.robot j + stepDir (w.mirror j) d)).map
        (w.faultyAt t) := fun d => view_nbrTile w t st j d
    rcases (hinv.2.1 j hj).2 with
      ⟨hpre, hy, hx0, hxn, hltp, hles, hnp2⟩ |
      ⟨hrd, hm, hy⟩ | ⟨hru, hm, hy⟩ | ⟨hret, hy⟩
    · rw [hpre]; dsimp only [trans]
      by_cases hsu : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = true
      · rw [if_pos hsu]
        have ⟨_, hm, _, _, _⟩ := (nonLeader_pre_sees_sweep hinv hj hpre hy).1 hsu
        by_cases hfree : (v.nbrRobot .rightDown).isNone = true
        · rw [if_pos hfree]
          have hnone : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none := by
            rw [hv_rob, hm] at hfree
            cases hr : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) with
            | none => rfl
            | some _ => unfold dR at hr; rw [hr] at hfree; simp [Option.map_some, Option.isNone] at hfree
          refine NonLeaderMove.preRetire hpre (by simp [hm]) ?_ hnone
          dsimp only; rw [moveTo_of_none (by rw [hm]; exact hnone), hm]; rfl
        · rw [if_neg hfree]
          exact NonLeaderMove.stay hpre.symm rfl
      · rw [if_neg hsu]
        by_cases hsd : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = true
        · rw [if_pos hsd]
          have ⟨_, hm, _, _, _⟩ := (nonLeader_pre_sees_sweep_down hinv hj hpre hy).1 hsd
          have hdir : stepDir (w.mirror j) .rightUp = dR (w.mirror j₀) := by
            have := retire_step_eq (w.mirror j₀) (w.mirror j)
            simp [hm] at this; exact this
          by_cases hfree : (v.nbrRobot .rightUp).isNone = true
          · rw [if_pos hfree]
            have hnone : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none := by
              rw [hv_rob, hdir] at hfree
              cases hr : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) with
              | none => rfl
              | some _ => rw [hr] at hfree; simp [Option.map_some, Option.isNone] at hfree
            refine NonLeaderMove.preRetire hpre (by simp [hm]) ?_ hnone
            dsimp only; rw [moveTo_of_none (by rw [hdir]; exact hnone), hdir]
          · rw [if_neg hfree]
            exact NonLeaderMove.stay hpre.symm rfl
        · rw [if_neg hsd]
          have hnotSw : ∀ x : ℕ, Q.ofFin (st.1 j₀) = .leaderSweep →
              st.2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) → (st.2.robot j).1 + 2 ≤ (x : ℤ) := by
            intro x hq₀ hrob₀
            have hle := hles x hq₀ hrob₀
            by_contra hlt
            have hcases : (st.2.robot j).1 = (x : ℤ) ∨ (st.2.robot j).1 = (x : ℤ) - 1 := by omega
            by_cases hm : w.mirror j = w.mirror j₀
            · exact hsu ((nonLeader_pre_sees_sweep hinv hj hpre hy).2 ⟨hq₀, hm, x, hrob₀, hcases⟩)
            · exact hsd ((nonLeader_pre_sees_sweep_down hinv hj hpre hy).2 ⟨hq₀, hm, x, hrob₀, hcases⟩)
          have hq0_cases : Q.ofFin (st.1 j₀) = .pre ∨ Q.ofFin (st.1 j₀) = .leaderSweep := by
            obtain ⟨L, hL⟩ := hinv.2.2
            cases hq : Q.ofFin (st.1 j₀) <;> simp [hq, Q.isPhase2, LeaderInvAt] at hnp2 hL ⊢
          have hlay_n : TileLayout w t (w.mirror j₀) st.2 w.n none (fun _ => False) := by
            obtain ⟨L, hL⟩ := hinv.2.2
            rcases hq0_cases with hq | hq <;> rw [hq] at hL <;> exact hL.2.1
          have hx1n : (st.2.robot j).1 + 1 < w.n := by
            obtain ⟨L, hL⟩ := hinv.2.2
            rcases hq0_cases with hq | hq
            · rw [hq] at hL; obtain ⟨_, _, _, x₀, hx₀, hrob₀⟩ := hL
              have := hltp hq; rw [hrob₀] at this; simp at this; omega
            · rw [hq] at hL; obtain ⟨_, _, _, x₀, hx₀, hrob₀⟩ := hL
              have := hnotSw x₀ hq hrob₀; omega
          have htileR : (v.nbrTile .right).isNone = false := by
            rw [hv_tile, stepDir_right]
            have hp : st.2.robot j + (1, 0) = (((((st.2.robot j).1 + 1).toNat : ℤ), 0) : Node) := by
              ext <;> simp [hy] <;> omega
            obtain ⟨i, hti, _, _⟩ := hlay_n.tileAt_L0_some (x := ((st.2.robot j).1 + 1).toNat)
              (by omega) (by simp)
            rw [hp, hti]; rfl
          rw [if_neg (by rw [htileR]; decide)]
          by_cases hfree : (v.nbrRobot .right).isNone = true
          · rw [if_pos hfree]
            have hnone : st.2.robotAt (st.2.robot j + (1, 0)) = none := by
              rw [hv_rob, stepDir_right] at hfree
              cases hr : st.2.robotAt (st.2.robot j + (1, 0)) with
              | none => rfl
              | some _ => rw [hr] at hfree; simp [Option.map_some, Option.isNone] at hfree
            refine NonLeaderMove.preRight hpre rfl ?_ hnone hx1n ?_ hnotSw
            · dsimp only; rw [moveTo_of_none (by rw [stepDir_right]; exact hnone), stepDir_right]
            · intro hq₀
              have hlt := hltp hq₀
              by_contra hge
              have heq1 : (st.2.robot j).1 + 1 = (st.2.robot j₀).1 := by omega
              obtain ⟨L, hL⟩ := hinv.2.2; rw [hq₀] at hL
              obtain ⟨_, _, _, x₀, _, hrob₀⟩ := hL
              rw [hrob₀] at heq1; simp at heq1
              have hpos0 : st.2.robot j₀ = st.2.robot j + (1, 0) := by
                rw [hrob₀]; ext <;> simp [hy, heq1]
              exact (robotAt_eq_none_iff hinv.1 _).1 hnone j₀ hpos0
          · rw [if_neg hfree]
            exact NonLeaderMove.stay hpre.symm rfl
    · -- retireDown1
      rw [hrd]; dsimp only [trans]
      by_cases hfree : ((v.nbrRobot .rightDown).isNone && (v.nbrRobot .leftDown).isNone) = true
      · rw [if_pos hfree]
        rw [Bool.and_eq_true] at hfree
        have hnoneR : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none := by
          have hf := hfree.1; rw [hv_rob, hm] at hf
          cases hr : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) with
          | none => rfl | some _ => unfold dR at hr; rw [hr] at hf; simp [Option.map_some, Option.isNone] at hf
        have hnoneL : st.2.robotAt (st.2.robot j + dL (w.mirror j₀)) = none := by
          have hf := hfree.2; rw [hv_rob, hm] at hf
          cases hr : st.2.robotAt (st.2.robot j + dL (w.mirror j₀)) with
          | none => rfl | some _ => unfold dL at hr; rw [hr] at hf; simp [Option.map_some, Option.isNone] at hf
        refine NonLeaderMove.retireTo2 (Or.inl hrd) rfl ?_ hnoneR hnoneL
        dsimp only; rw [moveTo_of_none (by rw [hm]; exact hnoneR), hm]; rfl
      · rw [if_neg hfree]
        exact NonLeaderMove.stay hrd.symm rfl
    · -- retireUp1
      rw [hru]; dsimp only [trans]
      have hdirR : stepDir (w.mirror j) .rightUp = dR (w.mirror j₀) := by
        have := retire_step_eq (w.mirror j₀) (w.mirror j); simp [hm] at this; exact this
      have hdirL : stepDir (w.mirror j) .leftUp = dL (w.mirror j₀) := by
        have := retire_left_eq (w.mirror j₀) (w.mirror j); simp [hm] at this; exact this
      by_cases hfree : ((v.nbrRobot .rightUp).isNone && (v.nbrRobot .leftUp).isNone) = true
      · rw [if_pos hfree]
        rw [Bool.and_eq_true] at hfree
        have hnoneR : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) = none := by
          have hf := hfree.1; rw [hv_rob, hdirR] at hf
          cases hr : st.2.robotAt (st.2.robot j + dR (w.mirror j₀)) with
          | none => rfl | some _ => rw [hr] at hf; simp [Option.map_some, Option.isNone] at hf
        have hnoneL : st.2.robotAt (st.2.robot j + dL (w.mirror j₀)) = none := by
          have hf := hfree.2; rw [hv_rob, hdirL] at hf
          cases hr : st.2.robotAt (st.2.robot j + dL (w.mirror j₀)) with
          | none => rfl | some _ => rw [hr] at hf; simp [Option.map_some, Option.isNone] at hf
        refine NonLeaderMove.retireTo2 (Or.inr hru) rfl ?_ hnoneR hnoneL
        dsimp only; rw [moveTo_of_none (by rw [hdirR]; exact hnoneR), hdirR]
      · rw [if_neg hfree]
        exact NonLeaderMove.stay hru.symm rfl
    · -- retired
      rw [hret]; dsimp only [trans]
      by_cases hfree : (v.nbrRobot .right).isNone = true
      · rw [if_pos hfree]
        have hnone : st.2.robotAt (st.2.robot j + (1, 0)) = none := by
          rw [hv_rob, stepDir_right] at hfree
          cases hr : st.2.robotAt (st.2.robot j + (1, 0)) with
          | none => rfl | some _ => rw [hr] at hfree; simp [Option.map_some, Option.isNone] at hfree
        refine NonLeaderMove.retiredRight hret rfl ?_ hnone
        dsimp only; rw [moveTo_of_none (by rw [stepDir_right]; exact hnone), stepDir_right]
      · rw [if_neg hfree]
        exact NonLeaderMove.stay hret.symm rfl
  · simp only [hact, Bool.false_eq_true, ↓reduceIte]
    exact NonLeaderMove.stay rfl rfl

theorem stepDir_ne_zero (b : Bool) (d : Dir) : stepDir b d ≠ (0, 0) := by
  cases b <;> cases d <;> decide

theorem node_add_stepDir_ne (b : Bool) (p : Node) (d : Dir) : p + stepDir b d ≠ p := by
  intro h; apply stepDir_ne_zero b d
  ext <;> [have h1 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h] <;> simp at h1 <;> omega

theorem leader_target_free {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) {p : Node} (hne : p ≠ st.2.robot j₀)
    (hp : p.2 = sgn (w.mirror j₀) ∨ p.2 = 2 * sgn (w.mirror j₀) ∨
      (p.2 = 0 ∧ ((Q.ofFin (st.1 j₀)).isPhase2 ∨
        (Q.ofFin (st.1 j₀) = .pre ∧ (st.2.robot j₀).1 < p.1)))) :
    st.2.robotAt p = none := by
  rw [robotAt_eq_none_iff hinv.1]
  intro j hjp
  by_cases hj : j = j₀
  · subst hj; exact hne hjp.symm
  · have hs := sgn_ne_zero (w.mirror j₀)
    rcases (hinv.2.1 j hj).2 with ⟨_, hy, _, _, hlt, _, hnp2⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, hy⟩
    · rw [hjp] at hy
      rcases hp with h1 | h2 | ⟨_, h3 | ⟨hq, hlt'⟩⟩
      · omega
      · omega
      · exact hnp2 h3
      · have := hlt hq; rw [hjp] at this; omega
    · rw [hjp] at hy; rcases hp with h1 | h2 | ⟨h3, _⟩ <;> omega
    · rw [hjp] at hy; rcases hp with h1 | h2 | ⟨h3, _⟩ <;> omega
    · rw [hjp] at hy; rcases hp with h1 | h2 | ⟨h3, _⟩ <;> omega

theorem LeaderInv.mono_congr {w : World} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {j₀ : Fin w.r}
    {st₁ st₂ : State dlmAlgo w}
    (hq : st₂.1 j₀ = st₁.1 j₀) (hpos : st₂.2.pos = st₁.2.pos)
    (hcar : st₂.2.carry = st₁.2.carry) (hrob : st₂.2.robot j₀ = st₁.2.robot j₀)
    (h : LeaderInv w t₁ j₀ st₁) : LeaderInv w t₂ j₀ st₂ := by
  have hlay : ∀ {L hole extra}, TileLayout w t₁ (w.mirror j₀) st₁.2 L hole extra →
      TileLayout w t₂ (w.mirror j₀) st₂.2 L hole extra := by
    intro L hole extra hl
    have hl' := hl.mono_time ht
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hp₁ hp₂ hpeq
      have hp₁' : st₁.2.posed i₁ := fun j => by rw [← hcar]; exact hp₁ j
      have hp₂' : st₁.2.posed i₂ := fun j => by rw [← hcar]; exact hp₂ j
      exact hl'.1 i₁ i₂ hp₁' hp₂' (by rw [← hpos]; exact hpeq)
    · intro i hp
      have hp' : st₁.2.posed i := fun j => by rw [← hcar]; exact hp j
      rw [hpos]; exact hl'.2.1 i hp'
    · intro x hx hh
      obtain ⟨i, hp, hpeq⟩ := hl'.2.2 x hx hh
      exact ⟨i, fun j => by rw [hcar]; exact hp j, by rw [hpos]; exact hpeq⟩
  have hposed : ∀ {i}, st₁.2.posed i → st₂.2.posed i := fun hp j => by rw [hcar]; exact hp j
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  rw [hq]
  generalize Q.ofFin (st₁.1 j₀) = q1 at hL ⊢
  cases q1 with
  | pre =>
    rcases hL with ⟨rfl, hl, hc, x, hx, hr⟩
    exact ⟨rfl, hlay hl, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr⟩
  | retireUp1 => exact hL
  | retireDown1 => exact hL
  | retired => exact hL
  | leaderSweep =>
    rcases hL with ⟨rfl, hl, hc, x, hx, hr⟩
    exact ⟨rfl, hlay hl, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr⟩
  | scanRight =>
    rcases hL with ⟨h1, hl, hc, x, hx, hr⟩
    exact ⟨h1, hlay hl, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr⟩
  | scanLeft =>
    rcases hL with ⟨h1, hl, hc, x, hx, hr⟩
    exact ⟨h1, hlay hl, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr⟩
  | fetchRight =>
    rcases hL with ⟨h2, hl, hc, ⟨x, hx, hr⟩, ⟨xf, hxf, i, hp, hpi, hfi⟩⟩
    exact ⟨h2, hlay hl, by rw [hcar]; exact hc, ⟨x, hx, by rw [hrob]; exact hr⟩,
      ⟨xf, hxf, i, hposed hp, by rw [hpos]; exact hpi, faultyAt_mono w ht i hfi⟩⟩
  | carryLeft =>
    rcases hL with ⟨h1, hl, ⟨R, hc⟩, ⟨x, hx, hr⟩, ⟨xf, hxf, hle, i, hp, hpi, hfi⟩⟩
    exact ⟨h1, hlay hl, ⟨R, by rw [hcar]; exact hc⟩, ⟨x, hx, by rw [hrob]; exact hr⟩,
      ⟨xf, hxf, by rw [hrob]; exact hle, i, hposed hp, by rw [hpos]; exact hpi, faultyAt_mono w ht i hfi⟩⟩
  | swap1 =>
    rcases hL with ⟨h1, hl, ⟨R, hc⟩, x, hx, hr, F, hp, hpi, hfi⟩
    exact ⟨h1, hlay hl, ⟨R, by rw [hcar]; exact hc⟩, x, hx, by rw [hrob]; exact hr,
      F, hposed hp, by rw [hpos]; exact hpi, faultyAt_mono w ht F hfi⟩
  | swap2 =>
    rcases hL with ⟨h1, hl, ⟨R, hc⟩, x, hx, hr, F, hp, hpi, hfi⟩
    exact ⟨h1, hlay hl, ⟨R, by rw [hcar]; exact hc⟩, x, hx, by rw [hrob]; exact hr,
      F, hposed hp, by rw [hpos]; exact hpi, faultyAt_mono w ht F hfi⟩
  | swap3 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap4 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap5 =>
    rcases hL with ⟨h1, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hcF, hfi⟩⟩
    exact ⟨h1, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, by rw [hcar]; exact hcF, faultyAt_mono w ht F hfi⟩⟩
  | swap6 =>
    rcases hL with ⟨h1, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hcF, hfi⟩⟩
    exact ⟨h1, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, by rw [hcar]; exact hcF, faultyAt_mono w ht F hfi⟩⟩
  | swap7 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap8 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, hposed hpR, by rw [hpos]; exact hposR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap9 =>
    rcases hL with ⟨h1, x, hx, hr, hl, ⟨R, hcR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, by rw [hcar]; exact hcR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap10 =>
    rcases hL with ⟨h1, x, hx, hr, hl, ⟨R, hcR⟩, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨R, by rw [hcar]; exact hcR⟩,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap11 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | swap12 =>
    rcases hL with ⟨h1, hc, x, hx, hr, hl, ⟨F, hpF, hposF, hfi⟩⟩
    exact ⟨h1, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr, hlay hl,
      ⟨F, hposed hpF, by rw [hpos]; exact hposF, faultyAt_mono w ht F hfi⟩⟩
  | disposeUp1 =>
    rcases hL with ⟨hl, ⟨F, hcF, hfi⟩, x, hr⟩
    exact ⟨hlay hl, ⟨F, by rw [hcar]; exact hcF, faultyAt_mono w ht F hfi⟩, x, by rw [hrob]; exact hr⟩
  | disposeUp2 =>
    rcases hL with ⟨hl, ⟨F, hcF, hfi⟩, x, hr⟩
    exact ⟨hlay hl, ⟨F, by rw [hcar]; exact hcF, faultyAt_mono w ht F hfi⟩, x, by rw [hrob]; exact hr⟩
  | disposePlace =>
    rcases hL with ⟨hl, ⟨F, hcF, hfi⟩, x, hr⟩
    exact ⟨hlay hl, ⟨F, by rw [hcar]; exact hcF, faultyAt_mono w ht F hfi⟩, x, by rw [hrob]; exact hr⟩
  | returnDown1 =>
    rcases hL with ⟨hl, hc, x, hr⟩
    exact ⟨hlay hl, by rw [hcar]; exact hc, x, by rw [hrob]; exact hr⟩
  | returnDown2 =>
    rcases hL with ⟨hl, hc, x, hr⟩
    exact ⟨hlay hl, by rw [hcar]; exact hc, x, by rw [hrob]; exact hr⟩
  | returnLeft =>
    rcases hL with ⟨hl, hc, x, hx, hr⟩
    exact ⟨hlay hl, by rw [hcar]; exact hc, x, hx, by rw [hrob]; exact hr⟩

/-- Summary of the leader's next state and position (for collisionlessness and non-leader invariant). -/
def LeaderNextProp (w : World) (j₀ : Fin w.r) (st : State dlmAlgo w) (q₀' : Q) (p₀' : Node) : Prop :=
  let q₀ := Q.ofFin (st.1 j₀)
  let b₀ := w.mirror j₀
  (q₀ = .pre →
    (q₀' = .pre ∧ p₀'.2 = 0 ∧ (st.2.robot j₀).1 ≤ p₀'.1) ∨
    (q₀' = .leaderSweep ∧ ∃ x : ℕ, x < w.n ∧ st.2.robot j₀ = ((x : ℤ), 0) ∧ p₀' = ((x : ℤ), 0) + uL b₀)) ∧
  (q₀ = .leaderSweep →
    ∃ x : ℕ, st.2.robot j₀ = ((x : ℤ), 0) + uL b₀ ∧
      ((q₀' = .leaderSweep ∧ p₀' = ((x : ℤ), 0) + uL b₀) ∨
       (q₀' = .leaderSweep ∧ 1 ≤ x ∧ p₀' = (((x - 1 : ℕ) : ℤ), 0) + uL b₀ ∧
          st.2.robotAt ((x : ℤ), 0) = none ∧ st.2.robotAt (((x - 1 : ℕ) : ℤ), 0) = none) ∨
       (q₀' = .scanRight ∧ x = 0 ∧ p₀' = (0, 0) ∧ st.2.robotAt (0, 0) = none))) ∧
  (q₀.isPhase2 → q₀'.isPhase2 ∧ (p₀'.2 = 0 ∨ p₀'.2 = sgn b₀ ∨ p₀'.2 = 2 * sgn b₀))

theorem leader_y_of_phase2 {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (h : LeaderInv w t j₀ st) (hp2 : (Q.ofFin (st.1 j₀)).isPhase2) :
    (st.2.robot j₀).2 = 0 ∨ (st.2.robot j₀).2 = sgn (w.mirror j₀) ∨
      (st.2.robot j₀).2 = 2 * sgn (w.mirror j₀) := by
  obtain ⟨L, hL⟩ := h
  cases hq : Q.ofFin (st.1 j₀) <;> rw [hq] at hL hp2 <;> simp [Q.isPhase2] at hp2
  · rcases hL with ⟨_, _, _, x, _, hr⟩; left; rw [hr]
  · rcases hL with ⟨_, _, _, x, _, hr⟩; left; rw [hr]
  · rcases hL with ⟨_, _, _, ⟨x, _, hr⟩, _⟩; left; rw [hr]
  · rcases hL with ⟨_, _, _, ⟨x, _, hr⟩, _⟩; left; rw [hr]
  · rcases hL with ⟨_, _, _, x, _, hr, _⟩; left; rw [hr]
  · rcases hL with ⟨_, _, _, x, _, hr, _⟩; right; left; rw [hr]; simp [uR_snd]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; right; left; rw [hr]; simp [uR_snd]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; left; rw [hr]
  · rcases hL with ⟨_, x, _, hr, _⟩; left; rw [hr]
  · rcases hL with ⟨_, x, _, hr, _⟩; right; left; rw [hr]; simp [uL_snd]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; right; left; rw [hr]; simp [uL_snd]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; right; left; rw [hr]; simp [uR_snd]
  · rcases hL with ⟨_, x, _, hr, _⟩; right; left; rw [hr]; simp [uR_snd]
  · rcases hL with ⟨_, x, _, hr, _⟩; left; rw [hr]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; left; rw [hr]
  · rcases hL with ⟨_, _, x, _, hr, _⟩; right; left; rw [hr]; simp [uL_snd]
  · rcases hL with ⟨_, _, x, hr⟩; left; rw [hr]
  · rcases hL with ⟨_, _, x, hr⟩; right; left; rw [hr]; simp [uL_snd]
  · rcases hL with ⟨_, _, x, hr⟩; right; right; rw [hr]; simp [uL_snd, uR_snd]; omega
  · rcases hL with ⟨_, _, x, hr⟩; right; right; rw [hr]; simp [uL_snd, uR_snd]; omega
  · rcases hL with ⟨_, _, x, hr⟩; right; left; rw [hr]; simp [uR_snd]
  · rcases hL with ⟨_, _, x, _, hr⟩; left; rw [hr]

theorem leader_step_and_next {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st) :
    LeaderInv w (t + 1) j₀ (step dlmAlgo w act t st) ∧
    LeaderNextProp w j₀ st
      (Q.ofFin (statePhase dlmAlgo w act t st j₀))
      (movePhase dlmAlgo w act t st j₀) := by
  have hnlc := inv_nonLeader_carry hinv
  have htp := inv_tilePhase (act := act) hinv
  by_cases hact : act t j₀ = true
  · -- Leader is active
    have hst_q : Q.ofFin (statePhase dlmAlgo w act t st j₀) =
        (trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀)).1 := by
      simp [statePhase, hact, decision, dlmAlgo]
    have hst_p : movePhase dlmAlgo w act t st j₀ =
        moveTo w st.2 j₀ (trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀)).2 := by
      simp [movePhase, hact, decision, dlmAlgo]
    have hst_dec : (decision dlmAlgo w t st j₀).2.1 =
        (trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀)).2 := by
      simp [decision, dlmAlgo]
    obtain ⟨L, hL⟩ := hinv.2.2
    have hL' : _ := hL
    cases hq0 : Q.ofFin (st.1 j₀)
    · -- pre
      rw [hq0] at hL'; rcases hL' with ⟨rfl, hlay, hcar, x, hx, hrob⟩
      have hnsu : (isSweepNbr ((view dlmAlgo w t st j₀).nbrRobot .rightUp) ||
          isSweepNbr ((view dlmAlgo w t st j₀).nbrRobot .leftUp)) = false := by
        simp [isSweepNbr_eq_false_of_ne hinv (by rw [hq0]; decide)]
      have hnsd : (isSweepNbr ((view dlmAlgo w t st j₀).nbrRobot .rightDown) ||
          isSweepNbr ((view dlmAlgo w t st j₀).nbrRobot .leftDown)) = false := by
        simp [isSweepNbr_eq_false_of_ne hinv (by rw [hq0]; decide)]
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if ((view dlmAlgo w t st j₀).nbrTile .right).isNone then (.leaderSweep, .move .leftUp)
          else if ((view dlmAlgo w t st j₀).nbrRobot .right).isNone then (.pre, .move .right)
          else (.pre, .stay) := by
        rw [hq0]
        let v : View 27 0 := view dlmAlgo w t st j₀
        change trans .pre v = _
        dsimp only [trans]
        have h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = false := hnsu
        have h2 : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = false := hnsd
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]; rfl
      by_cases hlast : x + 1 < w.n
      · -- Tile to the right exists, and no robot to the right
        have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = false := by
          rw [view_nbrTile, stepDir_right, hrob]
          have hp : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
          rw [hp]
          obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp)
          rw [hti]; rfl
        have hfreeR : st.2.robotAt (st.2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
          refine leader_target_free hinv (node_add_stepDir_ne _ _ _) ?_
          right; right; rw [stepDir_right, hrob]; exact ⟨by simp, Or.inr ⟨hq0, by simp⟩⟩
        have hrrR : ((view dlmAlgo w t st j₀).nbrRobot .right).isNone = true := by
          rw [view_nbrRobot, hfreeR]; rfl
        rw [htrR, hrrR] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        have hmov := moveTo_of_none hfreeR
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold LeaderInv; refine ⟨w.n, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hst_dec, tileAct, htp, if_pos hact]
          rw [hmov]
          refine ⟨trivial, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x + 1, hlast, ?_⟩
          rw [hrob, stepDir_right]; ext <;> simp
        · intro _; left
          rw [hst_q, hst_p, htr]; dsimp only; rw [hmov, hrob, stepDir_right]; simp
        · intro h; rw [hq0] at h; cases h
        · intro h; rw [hq0] at h; cases h
      · -- At rightmost tile x = w.n - 1: become leaderSweep and move leftUp
        have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = true := by
          rw [view_nbrTile, stepDir_right, hrob]
          have hp : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [hp, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        rw [htrR] at htr; simp only [↓reduceIte] at htr
        have hfreeU : st.2.robotAt (st.2.robot j₀ + stepDir (w.mirror j₀) .leftUp) = none := by
          refine leader_target_free hinv (node_add_stepDir_ne _ _ _) ?_
          left; rw [hrob]; change (((x : ℤ), 0) + uL (w.mirror j₀)).2 = _; simp [uL_snd]
        have hmov := moveTo_of_none hfreeU
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold LeaderInv; refine ⟨w.n, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hst_dec, tileAct, htp, if_pos hact]
          rw [hmov]
          exact ⟨trivial, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x, hx, by rw [hrob]; rfl⟩
        · intro _; right
          rw [hst_q, hst_p, htr]; dsimp only; rw [hmov]
          exact ⟨rfl, x, hx, hrob, by rw [hrob]; rfl⟩
        · intro h; rw [hq0] at h; cases h
        · intro h; rw [hq0] at h; cases h
    · rw [hq0] at hL'; cases hL'
    · rw [hq0] at hL'; cases hL'
    · rw [hq0] at hL'; cases hL'
    · -- leaderSweep
      rw [hq0] at hL'; rcases hL' with ⟨rfl, hlay, hcar, x, hx, hrob⟩
      have hposR : st.2.robot j₀ + stepDir (w.mirror j₀) .rightDown = ((x : ℤ), 0) := by
        rw [hrob]; change ((x : ℤ), 0) + uL (w.mirror j₀) + dR (w.mirror j₀) = _
        rw [node_add_assoc, uL_add_dR]; ext <;> simp
      have hposL : st.2.robot j₀ + stepDir (w.mirror j₀) .leftDown = ((x : ℤ) - 1, 0) := by
        rw [hrob]; change ((x : ℤ), 0) + uL (w.mirror j₀) + dL (w.mirror j₀) = _
        cases h : w.mirror j₀ <;> ext <;> simp [h, uL, dL, stepDir, flipDir, Line.Dir.vec] <;> omega
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if ((view dlmAlgo w t st j₀).nbrRobot .rightDown).isSome ||
             ((view dlmAlgo w t st j₀).nbrRobot .leftDown).isSome then (.leaderSweep, .stay)
          else if ((view dlmAlgo w t st j₀).nbrTile .leftDown).isSome then (.leaderSweep, .move .left)
          else (.scanRight, .move .rightDown) := by
        rw [hq0]; rfl
      by_cases hwait : (((view dlmAlgo w t st j₀).nbrRobot .rightDown).isSome ||
          ((view dlmAlgo w t st j₀).nbrRobot .leftDown).isSome) = true
      · rw [hwait] at htr; simp only [↓reduceIte] at htr
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨w.n, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
          exact ⟨trivial, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x, hx, hrob⟩
        · intro h; rw [hq0] at h; cases h
        · intro _; refine ⟨x, hrob, Or.inl ⟨?_, ?_⟩⟩
          · rw [hst_q, htr]
          · rw [hst_p, htr]; exact hrob
        · intro h; rw [hq0] at h; cases h
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hwait
        have hnoneR : st.2.robotAt ((x : ℤ), 0) = none := by
          have h1 := hwait.1; rw [view_nbrRobot, hposR] at h1
          cases hr : st.2.robotAt ((x : ℤ), 0) with | none => rfl | some _ => rw [hr] at h1; simp at h1
        have hnoneL : st.2.robotAt ((x : ℤ) - 1, 0) = none := by
          have h2 := hwait.2; rw [view_nbrRobot, hposL] at h2
          cases hr : st.2.robotAt ((x : ℤ) - 1, 0) with | none => rfl | some _ => rw [hr] at h2; simp at h2
        have hwf : (((view dlmAlgo w t st j₀).nbrRobot .rightDown).isSome ||
            ((view dlmAlgo w t st j₀).nbrRobot .leftDown).isSome) = false := by
          rw [Bool.or_eq_false_iff]; exact hwait
        rw [hwf] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        by_cases hx0 : 1 ≤ x
        · -- Move left on L_{+s}
          have htl : ((view dlmAlgo w t st j₀).nbrTile .leftDown).isSome = true := by
            rw [view_nbrTile, hposL]
            have hp : (((x : ℤ) - 1, 0) : Node) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
            rw [hp]
            obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
            rw [hti]; rfl
          rw [htl] at htr; simp only [↓reduceIte] at htr
          have hfreeL : st.2.robotAt (st.2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
            refine leader_target_free hinv (node_add_stepDir_ne _ _ _) ?_
            left; rw [hrob, stepDir_left]; simp [uL_snd]
          have hmov := moveTo_of_none hfreeL
          have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .left =
              (((x - 1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) := by
            rw [hrob, stepDir_left]; ext <;> simp <;> omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨w.n, ?_⟩
            simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hnewp, hst_dec, tileAct, htp, if_pos hact]
            exact ⟨trivial, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x - 1, by omega, rfl⟩
          · intro h; rw [hq0] at h; cases h
          · intro _
            refine ⟨x, hrob, Or.inr (Or.inl ⟨?_, hx0, ?_, hnoneR, ?_⟩)⟩
            · rw [hst_q, htr]
            · rw [hst_p, htr, hmov, hnewp]
            · have hp : ((((x - 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) - 1, 0) := by ext <;> simp <;> omega
              rw [hp]; exact hnoneL
          · intro h; rw [hq0] at h; cases h
        · -- x = 0: move rightDown to (0, 0) and enter scanRight!
          have hxEq : x = 0 := by omega
          subst hxEq
          have htl : ((view dlmAlgo w t st j₀).nbrTile .leftDown).isSome = false := by
            rw [view_nbrTile, hposL, hlay.tileAt_L0_none_of_ge (Or.inl (by omega))]; rfl
          rw [htl] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          have hfreeD : st.2.robotAt (st.2.robot j₀ + stepDir (w.mirror j₀) .rightDown) = none := by
            rw [hposR]; simpa using hnoneR
          have hmov := moveTo_of_none hfreeD
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨w.n, ?_⟩
            simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hposR, hst_dec, tileAct, htp, if_pos hact]
            exact ⟨by omega, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, 0, hx, rfl⟩
          · intro h; rw [hq0] at h; cases h
          · intro _
            refine ⟨0, hrob, Or.inr (Or.inr ⟨?_, rfl, ?_, by simpa using hnoneR⟩)⟩
            · rw [hst_q, htr]
            · rw [hst_p, htr, hmov, hposR]; rfl
          · intro h; rw [hq0] at h; cases h
    -- Phase 2 states: helper to finish each case cleanly
    all_goals
      have hnext_from_inv : ∀ (hq' : (Q.ofFin (statePhase dlmAlgo w act t st j₀)).isPhase2)
          (hlinv : LeaderInv w (t + 1) j₀ (step dlmAlgo w act t st)),
          LeaderInv w (t + 1) j₀ (step dlmAlgo w act t st) ∧
          LeaderNextProp w j₀ st
            (Q.ofFin (statePhase dlmAlgo w act t st j₀))
            (movePhase dlmAlgo w act t st j₀) := fun hq' hlinv =>
        ⟨hlinv,
          ⟨fun h => (by rw [hq0] at h; cases h),
           fun h => (by rw [hq0] at h; cases h),
           fun _ => ⟨hq', leader_y_of_phase2 hlinv hq'⟩⟩⟩
      have hfree_p2 : ∀ (d : Dir),
          ((st.2.robot j₀ + stepDir (w.mirror j₀) d).2 = 0 ∨
           (st.2.robot j₀ + stepDir (w.mirror j₀) d).2 = sgn (w.mirror j₀) ∨
           (st.2.robot j₀ + stepDir (w.mirror j₀) d).2 = 2 * sgn (w.mirror j₀)) →
          moveTo w st.2 j₀ (.move d) = st.2.robot j₀ + stepDir (w.mirror j₀) d := by
        intro d hy
        apply moveTo_of_none
        refine leader_target_free hinv (node_add_stepDir_ne _ _ _) ?_
        rcases hy with h0 | h1 | h2
        · exact Or.inr (Or.inr ⟨h0, Or.inl (by rw [hq0]; trivial)⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    · -- scanRight
      rw [hq0] at hL'; rcases hL' with ⟨h1, hlay, hcar, x, hx, hrob⟩
      obtain ⟨i₀, hti₀, hpi₀, hposi₀⟩ := hlay.tileAt_L0_some hx (by simp)
      have hhere : (view dlmAlgo w t st j₀).here = some (w.faultyAt t i₀) := by
        rw [view_here, hrob, hti₀]; rfl
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if (view dlmAlgo w t st j₀).here == some true then
            if ((view dlmAlgo w t st j₀).nbrTile .right).isNone then (.disposeUp1, .lift)
            else (.fetchRight, .move .right)
          else if ((view dlmAlgo w t st j₀).nbrTile .right).isSome then (.scanRight, .move .right)
          else (.scanLeft, .stay) := by rw [hq0]; rfl
      by_cases hf : w.faultyAt t i₀ = true
      · have hhb : ((view dlmAlgo w t st j₀).here == some true) = true := by rw [hhere, hf]; rfl
        rw [hhb] at htr; simp only [↓reduceIte] at htr
        by_cases hlast : x + 1 < L
        · have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = false := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp); rw [hti]; rfl
          rw [htrR] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          have hmov := hfree_p2 .right (Or.inl (by rw [hrob, stepDir_right]; simp))
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
          refine ⟨by omega, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
            ⟨x + 1, hlast, by rw [hrob, stepDir_right]; ext <;> simp⟩,
            ⟨x, hlast, i₀, hpi₀, hposi₀, faultyAt_mono w (Nat.le_succ t) i₀ hf⟩⟩
        · have hxEq : x = L - 1 := by omega
          have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = true := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hp, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          rw [htrR] at htr; simp only [↓reduceIte] at htr
          have hti' : st.2.tileAt (st.2.robot j₀) = some i₀ := by rw [hrob]; exact hti₀
          have hlay' := hlay.lift_L0_right h1 hnlc hcar (by rw [hrob, hxEq]) hti'
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L - 1, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, htp, if_pos hact]
          refine ⟨(hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
            ⟨i₀, ?_, faultyAt_mono w (Nat.le_succ t) i₀ hf⟩, x, hrob⟩
          rw [tileAct_lift_eq hcar hti']; simp
      · have hhb : ((view dlmAlgo w t st j₀).here == some true) = false := by
          rw [hhere]; cases h : w.faultyAt t i₀ <;> simp [h] at hf ⊢
        rw [hhb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        by_cases hlast : x + 1 < L
        · have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isSome = true := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp); rw [hti]; rfl
          rw [htrR] at htr; simp only [↓reduceIte] at htr
          have hmov := hfree_p2 .right (Or.inl (by rw [hrob, stepDir_right]; simp))
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
          exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
            x + 1, hlast, by rw [hrob, stepDir_right]; ext <;> simp⟩
        · have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isSome = false := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hp, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          rw [htrR] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
          exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x, hx, hrob⟩
    · -- scanLeft
      rw [hq0] at hL'; rcases hL' with ⟨h1, hlay, hcar, x, hx, hrob⟩
      obtain ⟨i₀, hti₀, hpi₀, hposi₀⟩ := hlay.tileAt_L0_some hx (by simp)
      have hhere : (view dlmAlgo w t st j₀).here = some (w.faultyAt t i₀) := by
        rw [view_here, hrob, hti₀]; rfl
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if (view dlmAlgo w t st j₀).here == some true then
            if ((view dlmAlgo w t st j₀).nbrTile .right).isNone then (.disposeUp1, .lift)
            else (.fetchRight, .move .right)
          else if ((view dlmAlgo w t st j₀).nbrTile .left).isSome then (.scanLeft, .move .left)
          else (.scanRight, .stay) := by rw [hq0]; rfl
      by_cases hf : w.faultyAt t i₀ = true
      · have hhb : ((view dlmAlgo w t st j₀).here == some true) = true := by rw [hhere, hf]; rfl
        rw [hhb] at htr; simp only [↓reduceIte] at htr
        by_cases hlast : x + 1 < L
        · have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = false := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp); rw [hti]; rfl
          rw [htrR] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          have hmov := hfree_p2 .right (Or.inl (by rw [hrob, stepDir_right]; simp))
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
          refine ⟨by omega, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
            ⟨x + 1, hlast, by rw [hrob, stepDir_right]; ext <;> simp⟩,
            ⟨x, hlast, i₀, hpi₀, hposi₀, faultyAt_mono w (Nat.le_succ t) i₀ hf⟩⟩
        · have hxEq : x = L - 1 := by omega
          have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isNone = true := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hp, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          rw [htrR] at htr; simp only [↓reduceIte] at htr
          have hti' : st.2.tileAt (st.2.robot j₀) = some i₀ := by rw [hrob]; exact hti₀
          have hlay' := hlay.lift_L0_right h1 hnlc hcar (by rw [hrob, hxEq]) hti'
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L - 1, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, htp, if_pos hact]
          refine ⟨(hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
            ⟨i₀, ?_, faultyAt_mono w (Nat.le_succ t) i₀ hf⟩, x, hrob⟩
          rw [tileAct_lift_eq hcar hti']; simp
      · have hhb : ((view dlmAlgo w t st j₀).here == some true) = false := by
          rw [hhere]; cases h : w.faultyAt t i₀ <;> simp [h] at hf ⊢
        rw [hhb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        by_cases hx0 : 1 ≤ x
        · have htrL : ((view dlmAlgo w t st j₀).nbrTile .left).isSome = true := by
            rw [view_nbrTile, stepDir_left, hrob]
            have hp : (((x : ℤ), 0) : Node) + (-1, 0) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
            rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
            rw [hti]; rfl
          rw [htrL] at htr; simp only [↓reduceIte] at htr
          have hmov := hfree_p2 .left (Or.inl (by rw [hrob, stepDir_left]; simp))
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
          exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
            x - 1, by omega, by rw [hrob, stepDir_left]; ext <;> simp <;> omega⟩
        · have htrL : ((view dlmAlgo w t st j₀).nbrTile .left).isSome = false := by
            rw [view_nbrTile, stepDir_left, hrob]
            have hp : (((x : ℤ), 0) : Node) + (-1, 0) = ((x : ℤ) - 1, 0) := by ext <;> simp <;> omega
            rw [hp, hlay.tileAt_L0_none_of_ge (Or.inl (by omega))]; rfl
          rw [htrL] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
          exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x, hx, hrob⟩
    · -- fetchRight
      rw [hq0] at hL'; rcases hL' with ⟨h2, hlay, hcar, ⟨x, hx, hrob⟩, ⟨xf, hxf, i_f, hp_f, hpos_f, hf_f⟩⟩
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if ((view dlmAlgo w t st j₀).nbrTile .right).isSome then (.fetchRight, .move .right)
          else if (view dlmAlgo w t st j₀).here == some true then (.disposeUp1, .lift)
          else (.carryLeft, .lift) := by rw [hq0]; rfl
      by_cases hlast : x + 1 < L
      · have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isSome = true := by
          rw [view_nbrTile, stepDir_right, hrob]
          have hp : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
          rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp); rw [hti]; rfl
        rw [htrR] at htr; simp only [↓reduceIte] at htr
        have hmov := hfree_p2 .right (Or.inl (by rw [hrob, stepDir_right]; simp))
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
        exact ⟨h2, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
          ⟨x + 1, hlast, by rw [hrob, stepDir_right]; ext <;> simp⟩,
          ⟨xf, hxf, i_f, hp_f, hpos_f, faultyAt_mono w (Nat.le_succ t) i_f hf_f⟩⟩
      · have hxEq : x = L - 1 := by omega
        have htrR : ((view dlmAlgo w t st j₀).nbrTile .right).isSome = false := by
          rw [view_nbrTile, stepDir_right, hrob]
          have hp : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [hp, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        rw [htrR] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        obtain ⟨i₀, hti₀, hpi₀, hposi₀⟩ := hlay.tileAt_L0_some hx (by simp)
        have hti' : st.2.tileAt (st.2.robot j₀) = some i₀ := by rw [hrob]; exact hti₀
        have hhere : (view dlmAlgo w t st j₀).here = some (w.faultyAt t i₀) := by
          rw [view_here, hti']; rfl
        have hlay' := hlay.lift_L0_right (by omega) hnlc hcar (by rw [hrob, hxEq]) hti'
        by_cases hf : w.faultyAt t i₀ = true
        · have hhb : ((view dlmAlgo w t st j₀).here == some true) = true := by rw [hhere, hf]; rfl
          rw [hhb] at htr; simp only [↓reduceIte] at htr
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L - 1, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, htp, if_pos hact]
          refine ⟨(hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
            ⟨i₀, ?_, faultyAt_mono w (Nat.le_succ t) i₀ hf⟩, x, hrob⟩
          rw [tileAct_lift_eq hcar hti']; simp
        · have hhb : ((view dlmAlgo w t st j₀).here == some true) = false := by
            rw [hhere]; cases h : w.faultyAt t i₀ <;> simp [h] at hf ⊢
          rw [hhb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L - 1, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, htp, if_pos hact]
          refine ⟨by omega, (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
            ⟨i₀, by rw [tileAct_lift_eq hcar hti']; simp⟩,
            ⟨x, by omega, hrob⟩,
            ⟨xf, by omega, by rw [hrob]; simp; omega, i_f, ?_, ?_,
              faultyAt_mono w (Nat.le_succ t) i_f hf_f⟩⟩
          · have hne : i_f ≠ i₀ := by
              intro hEq; subst hEq; have := hpos_f.symm.trans hposi₀
              have := congrArg Prod.fst this; simp at this; omega
            exact (posed_lift_iff hnlc hcar hti' i_f).2 ⟨hp_f, hne⟩
          · rw [tileAct_lift_eq hcar hti']; exact hpos_f
    · -- carryLeft
      rw [hq0] at hL'; rcases hL' with ⟨h1, hlay, ⟨R, hcar⟩, ⟨x, hx, hrob⟩, ⟨xf, hxf, hle, i_f, hp_f, hpos_f, hf_f⟩⟩
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if (view dlmAlgo w t st j₀).carrying == some true then (.disposeUp1, .stay)
          else if (view dlmAlgo w t st j₀).here == some true then (.swap1, .stay)
          else if ((view dlmAlgo w t st j₀).nbrTile .left).isSome then (.carryLeft, .move .left)
          else (.carryLeft, .stay) := by rw [hq0]; rfl
      have hcv : (view dlmAlgo w t st j₀).carrying = some (w.faultyAt t R) := by
        rw [view_carrying, hcar]; rfl
      by_cases hfc : w.faultyAt t R = true
      · have hcb : ((view dlmAlgo w t st j₀).carrying == some true) = true := by rw [hcv, hfc]; rfl
        rw [hcb] at htr; simp only [↓reduceIte] at htr
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
        exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
          ⟨R, hcar, faultyAt_mono w (Nat.le_succ t) R hfc⟩, x, hrob⟩
      · have hcb : ((view dlmAlgo w t st j₀).carrying == some true) = false := by
          rw [hcv]; cases h : w.faultyAt t R <;> simp [h] at hfc ⊢
        rw [hcb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        by_cases hheref : ((view dlmAlgo w t st j₀).here == some true) = true
        · rw [hheref] at htr; simp only [↓reduceIte] at htr
          rw [view_here] at hheref
          cases hti : st.2.tileAt (st.2.robot j₀) with
          | none => rw [hti] at hheref; simp at hheref
          | some F =>
            rw [hti] at hheref; simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hheref
            have hF := (tileAt_eq_some_iff hlay.1 _ F).1 hti
            have hxlt : x < L := by
              by_contra hge
              have := hlay.tileAt_L0_none_of_ge (x := (x : ℤ)) (Or.inr (by omega))
              rw [← hrob] at this; rw [this] at hti; cases hti
            refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
            simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
            exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, ⟨R, hcar⟩,
              x, hxlt, hrob, F, hF.1, hF.2.trans hrob, faultyAt_mono w (Nat.le_succ t) F hheref⟩
        · rw [Bool.not_eq_true] at hheref
          rw [hheref] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
          -- Since xf ≤ x and here is not faulty, xf < x, so x ≥ 1 and left tile exists!
          have hxflt : xf < x := by
            rw [hrob] at hle; simp at hle
            by_contra hge
            have heq : xf = x := by omega
            subst heq
            have hti : st.2.tileAt (st.2.robot j₀) = some i_f := by
              rw [tileAt_eq_some_iff hlay.1]; exact ⟨hp_f, hpos_f.trans hrob.symm⟩
            rw [view_here, hti, Option.map_some, hf_f] at hheref; simp at hheref
          have htrL : ((view dlmAlgo w t st j₀).nbrTile .left).isSome = true := by
            rw [view_nbrTile, stepDir_left, hrob]
            have hp : (((x : ℤ), 0) : Node) + (-1, 0) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
            rw [hp]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
            rw [hti]; rfl
          rw [htrL] at htr; simp only [↓reduceIte] at htr
          have hmov := hfree_p2 .left (Or.inl (by rw [hrob, stepDir_left]; simp))
          refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
          simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
          refine ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, ⟨R, hcar⟩,
            ⟨x - 1, by omega, by rw [hrob, stepDir_left]; ext <;> simp <;> omega⟩,
            ⟨xf, hxf, by rw [hrob, stepDir_left]; simp; omega, i_f, hp_f, hpos_f,
              faultyAt_mono w (Nat.le_succ t) i_f hf_f⟩⟩
    · -- swap1
      rw [hq0] at hL'; rcases hL' with ⟨h1, hlay, ⟨R, hcar⟩, x, hx, hrob, F, hpF, hposF, hfF⟩
      have hmov := hfree_p2 .rightUp (Or.inr (Or.inl (by rw [hrob]; change (((x : ℤ), 0) + uR _).2 = _; simp [uR_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, tileAct, htp, if_pos hact]
      exact ⟨h1, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, ⟨R, hcar⟩,
        x, hx, by rw [hrob]; rfl, F, hpF, hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩
    · -- swap2
      rw [hq0] at hL'; rcases hL' with ⟨h1, hlay, ⟨R, hcar⟩, x, hx, hrob, F, hpF, hposF, hfF⟩
      have hrob2 : (st.2.robot j₀).2 = sgn (w.mirror j₀) := by rw [hrob]; simp [uR_snd]
      have htn : st.2.tileAt (st.2.robot j₀) = none := hlay.tileAt_extra_none hrob2 (by simp)
      have hlay' := hlay.place_extra (extra' := fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀))
        hnlc hcar htn hrob2 (fun _ h => False.elim h) hrob
      have hRF : F ≠ R := fun hEq => hpF j₀ (hEq ▸ hcar)
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨h1, by rw [tileAct_place_eq hcar htn]; simp, x, hx, hrob,
        (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, (posed_place_iff hnlc hcar htn R).2 (Or.inr rfl),
          by rw [tileAct_place_eq hcar htn]; simp [hrob]⟩,
        ⟨F, (posed_place_iff hnlc hcar htn F).2 (Or.inl hpF),
          by rw [tileAct_place_eq hcar htn]; dsimp only; rw [Function.update_of_ne hRF]; exact hposF,
          faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap3
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .leftDown = ((x : ℤ), 0) := by
        rw [hrob]; change ((x : ℤ), 0) + uR _ + dL _ = _; rw [node_add_assoc, uR_add_dL]; ext <;> simp
      have hmov := hfree_p2 .leftDown (Or.inl (by rw [hnewp]))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨h1, hcar, x, hx, rfl, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap4
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have hti : st.2.tileAt (st.2.robot j₀) = some F := by
        rw [tileAt_eq_some_iff hlay.1]; exact ⟨hpF, hposF.trans hrob.symm⟩
      have hlay' := hlay.lift_L0_hole hnlc hcar hrob hti
      have hRF : R ≠ F := by
        intro hEq; subst hEq; have := hposR.symm.trans hposF
        have := congrArg Prod.snd this; simp [uR_snd] at this; exact sgn_ne_zero _ this
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨h1, x, hx, hrob, (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, (posed_lift_iff hnlc hcar hti R).2 ⟨hpR, hRF⟩, by rw [tileAct_lift_eq hcar hti]; exact hposR⟩,
        ⟨F, by rw [tileAct_lift_eq hcar hti]; simp, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap5
      rw [hq0] at hL'; rcases hL' with ⟨h1, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hcar, hfF⟩⟩
      have hmov := hfree_p2 .leftUp (Or.inr (Or.inl (by rw [hrob]; change (((x : ℤ), 0) + uL _).2 = _; simp [uL_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, tileAct, htp, if_pos hact]
      exact ⟨h1, x, hx, by rw [hrob]; rfl, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, hpR, hposR⟩, ⟨F, hcar, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap6
      rw [hq0] at hL'; rcases hL' with ⟨h1, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hcar, hfF⟩⟩
      have hrob2 : (st.2.robot j₀).2 = sgn (w.mirror j₀) := by rw [hrob]; simp [uL_snd]
      have hneUR : st.2.robot j₀ ≠ ((x : ℤ), 0) + uR (w.mirror j₀) := by
        rw [hrob]; intro h; exact uR_ne_uL _ (by simpa [add_left_inj] using h.symm)
      have htn : st.2.tileAt (st.2.robot j₀) = none := hlay.tileAt_extra_none hrob2 hneUR
      have hlay' := hlay.place_extra
        (extra' := fun p => p = ((x : ℤ), 0) + uR (w.mirror j₀) ∨ p = ((x : ℤ), 0) + uL (w.mirror j₀))
        hnlc hcar htn hrob2 (fun _ h => Or.inl h) (Or.inr hrob)
      have hRF : R ≠ F := fun hEq => hpR j₀ (hEq ▸ hcar)
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨h1, by rw [tileAct_place_eq hcar htn]; simp, x, hx, hrob,
        (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, (posed_place_iff hnlc hcar htn R).2 (Or.inl hpR),
          by rw [tileAct_place_eq hcar htn]; dsimp only; rw [Function.update_of_ne hRF]; exact hposR⟩,
        ⟨F, (posed_place_iff hnlc hcar htn F).2 (Or.inr rfl),
          by rw [tileAct_place_eq hcar htn]; simp [hrob], faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap7
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .right = ((x : ℤ), 0) + uR (w.mirror j₀) := by
        rw [hrob, stepDir_right, node_add_assoc, uL_add_right]
      have hmov := hfree_p2 .right (Or.inr (Or.inl (by rw [hnewp]; simp [uR_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨h1, hcar, x, hx, rfl, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap8
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have hti : st.2.tileAt (st.2.robot j₀) = some R := by
        rw [tileAt_eq_some_iff hlay.1]; exact ⟨hpR, hposR.trans hrob.symm⟩
      have hrob2 : (st.2.robot j₀).2 = sgn (w.mirror j₀) := by rw [hrob]; simp [uR_snd]
      have hlay' := hlay.lift_extra hnlc hcar hti hrob2 (fun p hp hne => by
        rcases hp with hp | hp
        · exact False.elim (hne (hp.trans hrob.symm))
        · exact hp)
      have hFR : F ≠ R := by
        intro hEq; subst hEq; exact uR_ne_uL _ (by simpa [add_left_inj] using hposR.symm.trans hposF)
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨h1, x, hx, hrob, (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, by rw [tileAct_lift_eq hcar hti]; simp⟩,
        ⟨F, (posed_lift_iff hnlc hcar hti F).2 ⟨hpF, hFR⟩,
          by rw [tileAct_lift_eq hcar hti]; exact hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap9
      rw [hq0] at hL'; rcases hL' with ⟨h1, x, hx, hrob, hlay, ⟨R, hcar⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .leftDown = ((x : ℤ), 0) := by
        rw [hrob]; change ((x : ℤ), 0) + uR _ + dL _ = _; rw [node_add_assoc, uR_add_dL]; ext <;> simp
      have hmov := hfree_p2 .leftDown (Or.inl (by rw [hnewp]))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨h1, x, hx, rfl, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨R, hcar⟩, ⟨F, hpF, hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap10
      rw [hq0] at hL'; rcases hL' with ⟨h1, x, hx, hrob, hlay, ⟨R, hcar⟩, ⟨F, hpF, hposF, hfF⟩⟩
      have htn : st.2.tileAt (st.2.robot j₀) = none := by rw [hrob]; exact hlay.tileAt_L0_hole_none
      have hlay' := hlay.place_L0_hole hx hnlc hcar hrob htn
      have hFR : F ≠ R := fun hEq => hpF j₀ (hEq ▸ hcar)
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨h1, by rw [tileAct_place_eq hcar htn]; simp, x, hx, hrob,
        (hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨F, (posed_place_iff hnlc hcar htn F).2 (Or.inl hpF),
          by rw [tileAct_place_eq hcar htn]; dsimp only; rw [Function.update_of_ne hFR]; exact hposF,
          faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap11
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨F, hpF, hposF, hfF⟩⟩
      have hmov := hfree_p2 .leftUp (Or.inr (Or.inl (by rw [hrob]; change (((x : ℤ), 0) + uL _).2 = _; simp [uL_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, tileAct, htp, if_pos hact]
      exact ⟨h1, hcar, x, hx, by rw [hrob]; rfl, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨F, hpF, hposF, faultyAt_mono w (Nat.le_succ t) F hfF⟩⟩
    · -- swap12
      rw [hq0] at hL'; rcases hL' with ⟨h1, hcar, x, hx, hrob, hlay, ⟨F, hpF, hposF, hfF⟩⟩
      have hti : st.2.tileAt (st.2.robot j₀) = some F := by
        rw [tileAt_eq_some_iff hlay.1]; exact ⟨hpF, hposF.trans hrob.symm⟩
      have hrob2 : (st.2.robot j₀).2 = sgn (w.mirror j₀) := by rw [hrob]; simp [uL_snd]
      have hlay' := hlay.lift_extra hnlc hcar hti hrob2 (fun p hp hne => hne (hp.trans hrob.symm))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, moveTo, htp, if_pos hact]
      refine ⟨(hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨F, by rw [tileAct_lift_eq hcar hti]; simp, faultyAt_mono w (Nat.le_succ t) F hfF⟩, x, hrob⟩
    · -- disposeUp1
      rw [hq0] at hL'; rcases hL' with ⟨hlay, ⟨F, hcar, hfF⟩, x, hrob⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .rightUp = (((x + 1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) := by
        rw [hrob]; change ((x : ℤ), 0) + uR _ = _
        rw [← uL_add_right]; ext <;> simp <;> omega
      have hmov := hfree_p2 .rightUp (Or.inr (Or.inl (by rw [hnewp]; simp [uL_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨F, hcar, faultyAt_mono w (Nat.le_succ t) F hfF⟩, x + 1, rfl⟩
    · -- disposeUp2
      rw [hq0] at hL'; rcases hL' with ⟨hlay, ⟨F, hcar, hfF⟩, x, hrob⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .rightUp =
          ((x : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) := by rw [hrob]; rfl
      have hmov := hfree_p2 .rightUp (Or.inr (Or.inr (by rw [hnewp]; simp [uL_snd, uR_snd]; omega)))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
        ⟨F, hcar, faultyAt_mono w (Nat.le_succ t) F hfF⟩, x, rfl⟩
    · -- disposePlace
      rw [hq0] at hL'; rcases hL' with ⟨hlay, ⟨F, hcar, hfF⟩, x, hrob⟩
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if (view dlmAlgo w t st j₀).here.isNone then (.returnDown1, .place)
          else (.disposePlace, .move .right) := by rw [hq0]; rfl
      by_cases htn : st.2.tileAt (st.2.robot j₀) = none
      · have hhb : (view dlmAlgo w t st j₀).here.isNone = true := by rw [view_here, htn]; rfl
        rw [hhb] at htr; simp only [↓reduceIte] at htr
        have hrob2 : (st.2.robot j₀).2 = 2 * sgn (w.mirror j₀) := by
          rw [hrob]; simp [uL_snd, uR_snd]; omega
        have hlay' := hlay.place_disposed hnlc hcar htn hrob2 hfF
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, htp, if_pos hact]
        exact ⟨(hlay'.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
          by rw [tileAct_place_eq hcar htn]; simp, x, hrob⟩
      · have hhb : (view dlmAlgo w t st j₀).here.isNone = false := by
          rw [view_here]; cases h : st.2.tileAt (st.2.robot j₀) with
          | none => exact False.elim (htn h) | some _ => rfl
        rw [hhb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .right =
            (((x + 1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) := by
          rw [hrob, stepDir_right]; ext <;> simp <;> omega
        have hmov := hfree_p2 .right (Or.inr (Or.inr (by rw [hnewp]; simp [uL_snd, uR_snd]; omega)))
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hnewp, hst_dec, tileAct, htp, if_pos hact]
        exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _,
          ⟨F, hcar, faultyAt_mono w (Nat.le_succ t) F hfF⟩, x + 1, rfl⟩
    · -- returnDown1
      rw [hq0] at hL'; rcases hL' with ⟨hlay, hcar, x, hrob⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .rightDown =
          ((x : ℤ), 0) + uR (w.mirror j₀) := by
        rw [hrob]; change ((x : ℤ), 0) + uL _ + uR _ + dR _ = _
        cases h : w.mirror j₀ <;> ext <;> simp [h, uL, uR, dR, stepDir, flipDir, Line.Dir.vec] <;> omega
      have hmov := hfree_p2 .rightDown (Or.inr (Or.inl (by rw [hnewp]; simp [uR_snd])))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, x, rfl⟩
    · -- returnDown2
      rw [hq0] at hL'; rcases hL' with ⟨hlay, hcar, x, hrob⟩
      have hnewp : st.2.robot j₀ + stepDir (w.mirror j₀) .leftDown = ((x : ℤ), 0) := by
        rw [hrob]; change ((x : ℤ), 0) + uR _ + dL _ = _; rw [node_add_assoc, uR_add_dL]; ext <;> simp
      have hmov := hfree_p2 .leftDown (Or.inl (by rw [hnewp]))
      refine hnext_from_inv (by rw [hst_q, hq0]; trivial) ⟨L, ?_⟩
      simp only [LeaderInvAt, step, hst_q, hst_p, hst_dec, hq0, trans, hmov, hnewp, tileAct, htp, if_pos hact]
      exact ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar, (x : ℤ), fun _ => by omega, rfl⟩
    · -- returnLeft
      rw [hq0] at hL'; rcases hL' with ⟨hlay, hcar, x, hx0, hrob⟩
      have htr : trans (Q.ofFin (st.1 j₀)) (view dlmAlgo w t st j₀) =
          if (view dlmAlgo w t st j₀).here.isSome then (.scanLeft, .stay)
          else (.returnLeft, .move .left) := by rw [hq0]; rfl
      by_cases hxL : 0 ≤ x ∧ x < (L : ℤ)
      · obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x.toNat) (by omega) (by simp)
        have hpx : (((x.toNat : ℤ), 0) : Node) = (x, 0) := by ext <;> simp <;> omega
        rw [hpx] at hti
        have hhb : (view dlmAlgo w t st j₀).here.isSome = true := by rw [view_here, hrob, hti]; rfl
        rw [hhb] at htr; simp only [↓reduceIte] at htr
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, moveTo, hst_dec, tileAct, htp, if_pos hact]
        exact ⟨by omega, (hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
          x.toNat, by omega, by rw [hrob, hpx]⟩
      · have hhb : (view dlmAlgo w t st j₀).here.isSome = false := by
          rw [view_here, hrob, hlay.tileAt_L0_none_of_ge (by omega)]; rfl
        rw [hhb] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        have hmov := hfree_p2 .left (Or.inl (by rw [hrob, stepDir_left]; simp))
        refine hnext_from_inv (by rw [hst_q, htr]; trivial) ⟨L, ?_⟩
        simp only [LeaderInvAt, step, hst_q, htr, hst_p, hmov, hst_dec, tileAct, htp, if_pos hact]
        refine ⟨(hlay.mono_time (Nat.le_succ t)).with_robot_inbox _ _, hcar,
          x - 1, fun h1 => ?_, by rw [hrob, stepDir_left]; ext <;> simp <;> omega⟩
        have := hx0 h1; omega
  · -- Leader is NOT active
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LeaderInv.mono_congr (Nat.le_succ t) ?_ ?_ ?_ ?_ hinv.2.2
      · simp [step, statePhase, hact]
      · simp [step, htp, hact]
      · simp [step, htp, hact]
      · simp [step, movePhase, hact]
    · intro hq
      left
      simp only [statePhase, movePhase, hact, Bool.false_eq_true, ↓reduceIte, hq, le_refl, and_true, true_and]
      obtain ⟨L, hL⟩ := hinv.2.2; rw [hq] at hL; obtain ⟨_, _, _, x, _, hr⟩ := hL; rw [hr]
    · intro hq
      obtain ⟨L, hL⟩ := hinv.2.2; rw [hq] at hL; obtain ⟨_, _, _, x, _, hr⟩ := hL
      refine ⟨x, hr, Or.inl ⟨?_, ?_⟩⟩
      · simp [statePhase, hact, hq]
      · simp [movePhase, hact, hr]
    · intro hp2
      refine ⟨by simp [statePhase, hact, hp2], ?_⟩
      simp only [movePhase, hact, Bool.false_eq_true, ↓reduceIte]
      exact leader_y_of_phase2 hinv.2.2 hp2

theorem nonLeader_next_y {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) {j : Fin w.r} (hj : j ≠ j₀) {q' : Q} {p' : Node}
    (hm : NonLeaderMove w j₀ st j q' p') :
    (q' = .pre ∧ p'.2 = 0) ∨
    ((q' = .retireDown1 ∨ q' = .retireUp1) ∧ p'.2 = -sgn (w.mirror j₀)) ∨
    (q' = .retired ∧ p'.2 = -2 * sgn (w.mirror j₀)) := by
  have hnl := (hinv.2.1 j hj).2
  cases hm with
  | stay hq hp =>
    rw [hq, hp]
    rcases hnl with ⟨h1, hy, _⟩ | ⟨h1, _, hy⟩ | ⟨h1, _, hy⟩ | ⟨h1, hy⟩
    · exact Or.inl ⟨h1, hy⟩
    · exact Or.inr (Or.inl ⟨Or.inl h1, hy⟩)
    · exact Or.inr (Or.inl ⟨Or.inr h1, hy⟩)
    · exact Or.inr (Or.inr ⟨h1, hy⟩)
  | preRight hpre hq hp _ _ _ _ =>
    rcases hnl with ⟨_, hy, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨hq, by rw [hp]; simp [hy]⟩
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
  | preRetire hpre hq hp _ =>
    rcases hnl with ⟨_, hy, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · refine Or.inr (Or.inl ⟨?_, by rw [hp]; simp [hy, dR_snd]⟩)
      by_cases hm' : w.mirror j = w.mirror j₀ <;> simp [hq, hm']
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
  | retireTo2 hr1 hq hp _ _ =>
    rcases hnl with ⟨h1, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h1, _⟩
    · rcases hr1 with h | h <;> rw [h1] at h <;> cases h
    · exact Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy, dR_snd]; omega⟩)
    · exact Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy, dR_snd]; omega⟩)
    · rcases hr1 with h | h <;> rw [h1] at h <;> cases h
  | retiredRight hret hq hp _ =>
    rcases hnl with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hy⟩
    · rw [hret] at h1; cases h1
    · rw [hret] at h1; cases h1
    · rw [hret] at h1; cases h1
    · exact Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy]⟩)

theorem collisionless_step {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st)
    (hlnext : LeaderNextProp w j₀ st
      (Q.ofFin (statePhase dlmAlgo w act t st j₀))
      (movePhase dlmAlgo w act t st j₀)) :
    Collisionless (step dlmAlgo w act t st).2 := by
  have hs := sgn_ne_zero (w.mirror j₀)
  intro j₁ j₂ heq
  change movePhase dlmAlgo w act t st j₁ = movePhase dlmAlgo w act t st j₂ at heq
  by_contra hne
  -- Helper: leader j₀ cannot collide with a non-leader j
  have hlj : ∀ j, j ≠ j₀ → movePhase dlmAlgo w act t st j₀ ≠ movePhase dlmAlgo w act t st j := by
    intro j hj hcol
    have hmj := nonLeader_step_move (act := act) hinv hj
    have hyj := nonLeader_next_y hinv hj hmj
    obtain ⟨L, hL⟩ := hinv.2.2
    cases hq0 : Q.ofFin (st.1 j₀)
    · -- leader was pre
      rcases hlnext.1 hq0 with ⟨_, hy0, hle0⟩ | ⟨_, x₀, _, _, hp0⟩
      · rcases hyj with ⟨hqj, hyj0⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩
        · cases hmj with
          | stay hq hp =>
            have hprej : Q.ofFin (st.1 j) = .pre := hq.symm.trans hqj
            rcases (hinv.2.1 j hj).2 with ⟨_, _, _, _, hlt, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · have := hlt hq0; rw [hcol, hp] at hle0; omega
            · rw [hprej] at h1; cases h1
            · rw [hprej] at h1; cases h1
            · rw [hprej] at h1; cases h1
          | preRight _ _ hp _ _ hlt1 _ =>
            have := hlt1 hq0; rw [hcol, hp] at hle0; simp at hle0; omega
          | preRetire _ hq _ _ => by_cases hm : w.mirror j = w.mirror j₀ <;> simp [hm, hqj] at hq
          | retireTo2 _ hq _ _ _ => rw [hqj] at hq; cases hq
          | retiredRight _ hq _ _ => rw [hqj] at hq; cases hq
        · rw [← hcol] at hyj1; omega
        · rw [← hcol] at hyj2; omega
      · have hy0 : (movePhase dlmAlgo w act t st j₀).2 = sgn (w.mirror j₀) := by rw [hp0]; simp [uL_snd]
        rw [hcol] at hy0
        rcases hyj with ⟨_, hyj0⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩ <;> omega
    · rw [hq0] at hL; cases hL
    · rw [hq0] at hL; cases hL
    · rw [hq0] at hL; cases hL
    · -- leader was leaderSweep
      obtain ⟨x₀, hrob0, ⟨_, hp0⟩ | ⟨_, _, hp0, _, _⟩ | ⟨_, rfl, hp0, hnone0⟩⟩ := hlnext.2.1 hq0
      · have hy0 : (movePhase dlmAlgo w act t st j₀).2 = sgn (w.mirror j₀) := by rw [hp0]; simp [uL_snd]
        rw [hcol] at hy0
        rcases hyj with ⟨_, hyj0⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩ <;> omega
      · have hy0 : (movePhase dlmAlgo w act t st j₀).2 = sgn (w.mirror j₀) := by rw [hp0]; simp [uL_snd]
        rw [hcol] at hy0
        rcases hyj with ⟨_, hyj0⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩ <;> omega
      · -- leader moved to (0, 0) where robotAt (0, 0) = none, and x₀ = 0 so NO pre robot existed!
        rw [hp0] at hcol
        rcases hyj with ⟨hqj, hyj0⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩
        · have hprej : Q.ofFin (st.1 j) = .pre := by
            cases hmj with
            | stay hq _ => exact hq.symm.trans hqj
            | preRight h _ _ _ _ _ _ => exact h
            | preRetire h _ _ _ => exact h
            | retireTo2 _ hq _ _ _ => rw [hqj] at hq; cases hq
            | retiredRight _ hq _ _ => rw [hqj] at hq; cases hq
          rcases (hinv.2.1 j hj).2 with ⟨_, hy, hx0, _, _, hles, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · have hle := hles 0 hq0 hrob0
            have hposj : st.2.robot j = (0, 0) := by ext <;> [omega; exact hy]
            exact (robotAt_eq_none_iff hinv.1 _).1 hnone0 j hposj
          · rw [hprej] at h1; cases h1
          · rw [hprej] at h1; cases h1
          · rw [hprej] at h1; cases h1
        · rw [← hcol] at hyj1; simp at hyj1; exact hs (by omega)
        · rw [← hcol] at hyj2; simp at hyj2; omega
    all_goals
      have hp2 : (Q.ofFin (st.1 j₀)).isPhase2 := by rw [hq0]; trivial
      obtain ⟨_, hy0⟩ := hlnext.2.2 hp2
      rw [hcol] at hy0
      rcases hyj with ⟨hqj, _⟩ | ⟨_, hyj1⟩ | ⟨_, hyj2⟩
      · have hprej : Q.ofFin (st.1 j) = .pre := by
          cases hmj with
          | stay hq _ => exact hq.symm.trans hqj
          | preRight h _ _ _ _ _ _ => exact h
          | preRetire h _ _ _ => exact h
          | retireTo2 _ hq _ _ _ => rw [hqj] at hq; cases hq
          | retiredRight _ hq _ _ => rw [hqj] at hq; cases hq
        rcases (hinv.2.1 j hj).2 with ⟨_, _, _, _, _, _, hnp2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hnp2 hp2
        · rw [hprej] at h1; cases h1
        · rw [hprej] at h1; cases h1
        · rw [hprej] at h1; cases h1
      · rcases hy0 with h0 | h1 | h2 <;> omega
      · rcases hy0 with h0 | h1 | h2 <;> omega
  by_cases hj1 : j₁ = j₀
  · subst hj1; exact hlj j₂ (Ne.symm hne) heq
  by_cases hj2 : j₂ = j₀
  · subst hj2; exact hlj j₁ hne heq.symm
  -- Both j₁ and j₂ are non-leaders!
  have hm1 := nonLeader_step_move (act := act) hinv hj1
  have hm2 := nonLeader_step_move (act := act) hinv hj2
  have hneq : st.2.robot j₁ ≠ st.2.robot j₂ := fun h => hne (hinv.1 j₁ j₂ h)
  have hy_of : ∀ j, j ≠ j₀ →
      (Q.ofFin (st.1 j) = .pre → (st.2.robot j).2 = 0) ∧
      ((Q.ofFin (st.1 j) = .retireDown1 ∨ Q.ofFin (st.1 j) = .retireUp1) → (st.2.robot j).2 = -sgn (w.mirror j₀)) ∧
      (Q.ofFin (st.1 j) = .retired → (st.2.robot j).2 = -2 * sgn (w.mirror j₀)) := by
    intro j hj
    rcases (hinv.2.1 j hj).2 with ⟨h, hy, _⟩ | ⟨h, _, hy⟩ | ⟨h, _, hy⟩ | ⟨h, hy⟩
    · exact ⟨fun _ => hy, fun hr => (by rcases hr with hr | hr <;> rw [h] at hr <;> cases hr), fun hr => (by rw [h] at hr; cases hr)⟩
    · exact ⟨fun hr => (by rw [h] at hr; cases hr), fun _ => hy, fun hr => (by rw [h] at hr; cases hr)⟩
    · exact ⟨fun hr => (by rw [h] at hr; cases hr), fun _ => hy, fun hr => (by rw [h] at hr; cases hr)⟩
    · exact ⟨fun hr => (by rw [h] at hr; cases hr), fun hr => (by rcases hr with hr | hr <;> rw [h] at hr <;> cases hr), fun _ => hy⟩
  cases hm1 with
  | stay _ hp1 =>
    cases hm2 with
    | stay _ hp2 => exact hneq (hp1.symm.trans (heq.trans hp2))
    | preRight _ _ hp2 hnone2 _ _ _ =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone2 j₁ (hp1.symm.trans (heq.trans hp2))
    | preRetire _ _ hp2 hnone2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone2 j₁ (hp1.symm.trans (heq.trans hp2))
    | retireTo2 _ _ hp2 hnoneR2 _ =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnoneR2 j₁ (hp1.symm.trans (heq.trans hp2))
    | retiredRight _ _ hp2 hnone2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone2 j₁ (hp1.symm.trans (heq.trans hp2))
  | preRight hpre1 _ hp1 hnone1 _ _ _ =>
    have hy1 : (movePhase dlmAlgo w act t st j₁).2 = 0 := by rw [hp1]; simp [(hy_of j₁ hj1).1 hpre1]
    cases hm2 with
    | stay _ hp2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone1 j₂ (hp2.symm.trans (heq.symm.trans hp1))
    | preRight _ _ hp2 _ _ _ _ =>
      have := hp1.symm.trans (heq.trans hp2)
      exact hneq (by ext <;> [have := congrArg Prod.fst this; have := congrArg Prod.snd this] <;> simp at this <;> omega)
    | preRetire hpre2 _ hp2 _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2, dR_snd]
      rw [heq] at hy1; omega
    | retireTo2 hr2 _ hp2 _ _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -2 * sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).2.1 hr2, dR_snd]; omega
      rw [heq] at hy1; omega
    | retiredRight hret2 _ hp2 _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -2 * sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).2.2 hret2]
      rw [heq] at hy1; omega
  | preRetire hpre1 _ hp1 hnone1 =>
    have hy1 : (movePhase dlmAlgo w act t st j₁).2 = -sgn (w.mirror j₀) := by
      rw [hp1]; simp [(hy_of j₁ hj1).1 hpre1, dR_snd]
    cases hm2 with
    | stay _ hp2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone1 j₂ (hp2.symm.trans (heq.symm.trans hp1))
    | preRight hpre2 _ hp2 _ _ _ _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = 0 := by rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2]
      rw [heq] at hy1; omega
    | preRetire _ _ hp2 _ =>
      have := hp1.symm.trans (heq.trans hp2)
      exact hneq (by ext <;> [have := congrArg Prod.fst this; have := congrArg Prod.snd this] <;> simp at this <;> omega)
    | retireTo2 hr2 _ hp2 _ _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -2 * sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).2.1 hr2, dR_snd]; omega
      rw [heq] at hy1; omega
    | retiredRight hret2 _ hp2 _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -2 * sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).2.2 hret2]
      rw [heq] at hy1; omega
  | retireTo2 hr1 _ hp1 hnoneR1 hnoneL1 =>
    have hy1 : (movePhase dlmAlgo w act t st j₁).2 = -2 * sgn (w.mirror j₀) := by
      rw [hp1]; simp [(hy_of j₁ hj1).2.1 hr1, dR_snd]; omega
    cases hm2 with
    | stay _ hp2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnoneR1 j₂ (hp2.symm.trans (heq.symm.trans hp1))
    | preRight hpre2 _ hp2 _ _ _ _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = 0 := by rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2]
      rw [heq] at hy1; omega
    | preRetire hpre2 _ hp2 _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2, dR_snd]
      rw [heq] at hy1; omega
    | retireTo2 _ _ hp2 _ _ =>
      have := hp1.symm.trans (heq.trans hp2)
      exact hneq (by ext <;> [have := congrArg Prod.fst this; have := congrArg Prod.snd this] <;> simp at this <;> omega)
    | retiredRight _ _ hp2 _ =>
      have hpos : st.2.robot j₂ = st.2.robot j₁ + dL (w.mirror j₀) := by
        have h12 := hp1.symm.trans (heq.trans hp2)
        rw [← dL_add_right (w.mirror j₀), ← node_add_assoc] at h12
        ext
        · have hf := congrArg Prod.fst h12
          change (st.2.robot j₁ + dL (w.mirror j₀)).1 + 1 = (st.2.robot j₂).1 + 1 at hf; omega
        · have hs := congrArg Prod.snd h12
          change (st.2.robot j₁ + dL (w.mirror j₀)).2 + 0 = (st.2.robot j₂).2 + 0 at hs; omega
      exact (robotAt_eq_none_iff hinv.1 _).1 hnoneL1 j₂ hpos
  | retiredRight hret1 _ hp1 hnone1 =>
    have hy1 : (movePhase dlmAlgo w act t st j₁).2 = -2 * sgn (w.mirror j₀) := by
      rw [hp1]; simp [(hy_of j₁ hj1).2.2 hret1]
    cases hm2 with
    | stay _ hp2 =>
      exact (robotAt_eq_none_iff hinv.1 _).1 hnone1 j₂ (hp2.symm.trans (heq.symm.trans hp1))
    | preRight hpre2 _ hp2 _ _ _ _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = 0 := by rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2]
      rw [heq] at hy1; omega
    | preRetire hpre2 _ hp2 _ =>
      have hy2 : (movePhase dlmAlgo w act t st j₂).2 = -sgn (w.mirror j₀) := by
        rw [hp2]; simp [(hy_of j₂ hj2).1 hpre2, dR_snd]
      rw [heq] at hy1; omega
    | retireTo2 _ _ hp2 _ hnoneL2 =>
      have hpos : st.2.robot j₁ = st.2.robot j₂ + dL (w.mirror j₀) := by
        have h12 := hp2.symm.trans (heq.symm.trans hp1)
        rw [← dL_add_right (w.mirror j₀), ← node_add_assoc] at h12
        ext
        · have hf := congrArg Prod.fst h12
          change (st.2.robot j₂ + dL (w.mirror j₀)).1 + 1 = (st.2.robot j₁).1 + 1 at hf; omega
        · have hs := congrArg Prod.snd h12
          change (st.2.robot j₂ + dL (w.mirror j₀)).2 + 0 = (st.2.robot j₁).2 + 0 at hs; omega
      exact (robotAt_eq_none_iff hinv.1 _).1 hnoneL2 j₁ hpos
    | retiredRight _ _ hp2 _ =>
      have := hp1.symm.trans (heq.trans hp2)
      exact hneq (by ext <;> [have := congrArg Prod.fst this; have := congrArg Prod.snd this] <;> simp at this <;> omega)

theorem nonLeader_step {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st)
    (hlnext : LeaderNextProp w j₀ st
      (Q.ofFin (statePhase dlmAlgo w act t st j₀))
      (movePhase dlmAlgo w act t st j₀)) :
    NonLeaderInv w j₀ (step dlmAlgo w act t st) := by
  have htp := inv_tilePhase (act := act) hinv
  intro j hj
  have hcar' : (step dlmAlgo w act t st).2.carry j = none := by
    change (tilePhase dlmAlgo w act t st).carry j = none
    rw [htp]
    split_ifs
    · cases hact : (decision dlmAlgo w t st j₀).2.1 with
      | stay => exact (hinv.2.1 j hj).1
      | move _ => exact (hinv.2.1 j hj).1
      | lift =>
        unfold tileAct
        cases st.2.carry j₀ <;> cases st.2.tileAt (st.2.robot j₀) <;>
          simp [Function.update_of_ne hj, (hinv.2.1 j hj).1]
      | place =>
        unfold tileAct
        cases st.2.carry j₀ <;> cases st.2.tileAt (st.2.robot j₀) <;>
          simp [Function.update_of_ne hj, (hinv.2.1 j hj).1]
      | pass d =>
        have hnp : ∀ q v, (trans q v).2 ≠ .pass d := by
          intro q v
          cases q <;> dsimp only [trans]
          all_goals
            try (intro h; cases h)
            try (split_ifs <;> intro h <;> cases h)
        exact False.elim (hnp _ _ hact)
    · exact (hinv.2.1 j hj).1
  refine ⟨hcar', ?_⟩
  have hmj := nonLeader_step_move (act := act) hinv hj
  have hnl := (hinv.2.1 j hj).2
  dsimp only [step]
  cases hmj with
  | stay hq hp =>
    rw [hq, hp]
    rcases hnl with ⟨hpre, hy, hx0, hxn, hltp, hles, hnp2⟩ | ⟨hrd, hm, hy⟩ | ⟨hru, hm, hy⟩ | ⟨hret, hy⟩
    · left
      refine ⟨hpre, hy, hx0, hxn, ?_, ?_, ?_⟩
      · intro hq0'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨_, _, hle0⟩ | ⟨hsw, _⟩
          · have := hltp hq0; omega
          · rw [hq0'] at hsw; cases hsw
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · rcases hlnext.2.1 hq0 with ⟨_, _, ⟨hsw, _⟩ | ⟨hsw, _⟩ | ⟨hsc, _⟩⟩
          · rw [hq0'] at hsw; cases hsw
          · rw [hq0'] at hsw; cases hsw
          · rw [hq0'] at hsc; cases hsc
        all_goals
          have hp2 : (Q.ofFin (st.1 j₀)).isPhase2 := by rw [hq0]; trivial
          exact False.elim (hnp2 hp2)
      · intro x' hq0' hrob0'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨hpr, _⟩ | ⟨_, x, _, hrob0, hp0⟩
          · rw [hq0'] at hpr; cases hpr
          · have hlt := hltp hq0; rw [hrob0] at hlt; simp at hlt
            have hxEq : x = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0')
              simp at this; omega
            omega
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨x, hrob0, ⟨_, hp0⟩ | ⟨_, hx1, hp0, hnoneR, hnoneL⟩ | ⟨hsc, _⟩⟩ := hlnext.2.1 hq0
          · have hxEq : x = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0'); simp at this; omega
            rw [← hxEq]; exact hles x hq0 hrob0
          · have hle := hles x hq0 hrob0
            have hxEq : x - 1 = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0'); simp at this; omega
            have hne : (st.2.robot j).1 ≠ (x : ℤ) := by
              intro hEq
              have hposj : st.2.robot j = ((x : ℤ), 0) := by ext <;> [exact hEq; exact hy]
              exact (robotAt_eq_none_iff hinv.1 _).1 hnoneR j hposj
            omega
          · rw [hq0'] at hsc; cases hsc
        all_goals
          have hp2 : (Q.ofFin (st.1 j₀)).isPhase2 := by rw [hq0]; trivial
          exact False.elim (hnp2 hp2)
      · intro hp2'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨hpr, _⟩ | ⟨hsw, _⟩
          · rw [hpr] at hp2'; exact hp2'
          · rw [hsw] at hp2'; exact hp2'
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨x, hrob0, ⟨hsw, _⟩ | ⟨hsw, _⟩ | ⟨_, rfl, _, hnone0⟩⟩ := hlnext.2.1 hq0
          · rw [hsw] at hp2'; exact hp2'
          · rw [hsw] at hp2'; exact hp2'
          · have hle := hles 0 hq0 hrob0
            have hposj : st.2.robot j = (0, 0) := by ext <;> [omega; exact hy]
            exact (robotAt_eq_none_iff hinv.1 _).1 hnone0 j hposj
        all_goals
          exact hnp2 (by rw [hq0]; trivial)
    · exact Or.inr (Or.inl ⟨hrd, hm, hy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hru, hm, hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hret, hy⟩))
  | preRight hpre hq hp hnone hx1n hlt1 hle2 =>
    rcases hnl with ⟨_, hy, hx0, _, _, hles, hnp2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · left
      refine ⟨hq, by rw [hp]; simp [hy], by rw [hp]; simp; omega, by rw [hp]; simp; omega, ?_, ?_, ?_⟩
      · intro hq0'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨_, _, hle0⟩ | ⟨hsw, _⟩
          · have := hlt1 hq0; rw [hp]; simp; omega
          · rw [hq0'] at hsw; cases hsw
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · rcases hlnext.2.1 hq0 with ⟨_, _, ⟨hsw, _⟩ | ⟨hsw, _⟩ | ⟨hsc, _⟩⟩
          · rw [hq0'] at hsw; cases hsw
          · rw [hq0'] at hsw; cases hsw
          · rw [hq0'] at hsc; cases hsc
        all_goals exact False.elim (hnp2 (by rw [hq0]; trivial))
      · intro x' hq0' hrob0'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨hpr, _⟩ | ⟨_, x, _, hrob0, hp0⟩
          · rw [hq0'] at hpr; cases hpr
          · have hlt := hlt1 hq0; rw [hrob0] at hlt; simp at hlt
            have hxEq : x = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0'); simp at this; omega
            rw [hp]; simp; omega
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨x, hrob0, ⟨_, hp0⟩ | ⟨_, hx1, hp0, _, _⟩ | ⟨hsc, _⟩⟩ := hlnext.2.1 hq0
          · have hxEq : x = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0'); simp at this; omega
            have := hle2 x hq0 hrob0; rw [hp]; simp; omega
          · have hxEq : x - 1 = x' := by
              have := congrArg Prod.fst (hp0.symm.trans hrob0'); simp at this; omega
            have := hle2 x hq0 hrob0; rw [hp]; simp; omega
          · rw [hq0'] at hsc; cases hsc
        all_goals exact False.elim (hnp2 (by rw [hq0]; trivial))
      · intro hp2'
        cases hq0 : Q.ofFin (st.1 j₀)
        · rcases hlnext.1 hq0 with ⟨hpr, _⟩ | ⟨hsw, _⟩
          · rw [hpr] at hp2'; exact hp2'
          · rw [hsw] at hp2'; exact hp2'
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨L, hL⟩ := hinv.2.2; rw [hq0] at hL; cases hL
        · obtain ⟨x, hrob0, ⟨hsw, _⟩ | ⟨hsw, _⟩ | ⟨_, rfl, _, hnone0⟩⟩ := hlnext.2.1 hq0
          · rw [hsw] at hp2'; exact hp2'
          · rw [hsw] at hp2'; exact hp2'
          · have hle := hles 0 hq0 hrob0
            have hposj : st.2.robot j = (0, 0) := by ext <;> [omega; exact hy]
            exact (robotAt_eq_none_iff hinv.1 _).1 hnone0 j hposj
        all_goals exact hnp2 (by rw [hq0]; trivial)
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
  | preRetire hpre hq hp _ =>
    rcases hnl with ⟨_, hy, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · by_cases hm : w.mirror j = w.mirror j₀
      · exact Or.inr (Or.inl ⟨by simp [hm] at hq; exact hq, hm, by rw [hp]; simp [hy, dR_snd]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [hm] at hq; exact hq, hm, by rw [hp]; simp [hy, dR_snd]⟩))
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
    · rw [hpre] at h1; cases h1
  | retireTo2 hr1 hq hp _ _ =>
    rcases hnl with ⟨h1, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h1, _⟩
    · rcases hr1 with h | h <;> rw [h1] at h <;> cases h
    · exact Or.inr (Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy, dR_snd]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy, dR_snd]; omega⟩))
    · rcases hr1 with h | h <;> rw [h1] at h <;> cases h
  | retiredRight hret hq hp _ =>
    rcases hnl with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hy⟩
    · rw [hret] at h1; cases h1
    · rw [hret] at h1; cases h1
    · rw [hret] at h1; cases h1
    · exact Or.inr (Or.inr (Or.inr ⟨hq, by rw [hp]; simp [hy]⟩))

theorem inv_step {w : World} {act : ℕ → Fin w.r → Bool} {t : ℕ} {j₀ : Fin w.r}
    {st : State dlmAlgo w} (hinv : Inv w t j₀ st) :
    Inv w (t + 1) j₀ (step dlmAlgo w act t st) := by
  obtain ⟨hl', hlnext⟩ := leader_step_and_next (act := act) hinv
  exact ⟨collisionless_step hinv hlnext, nonLeader_step hinv hlnext, hl'⟩

theorem inv_run (w : World) (act : ℕ → Fin w.r → Bool)
    (hinj : Function.Injective w.start) (j₀ : Fin w.r)
    (hlead : ∀ j, j ≠ j₀ → (w.start j : ℕ) < (w.start j₀ : ℕ)) (t : ℕ) :
    Inv w t j₀ (run dlmAlgo w act t) := by
  induction t with
  | zero => exact inv_init w act hinj j₀ hlead
  | succ t ih => exact inv_step ih

/-! ## Section 8: Basic Connectivity -/

theorem path_L0_segment (P : Node → Prop) (a b : ℕ)
    (hP : ∀ x : ℕ, min a b ≤ x → x ≤ max a b → P ((x : ℤ), 0)) :
    Relation.ReflTransGen (fun u v => P u ∧ P v ∧ Adj u v) ((a : ℤ), 0) ((b : ℤ), 0) := by
  have hsymm : ∀ u v, (P u ∧ P v ∧ Adj u v) → (P v ∧ P u ∧ Adj v u) :=
    fun _ _ h => ⟨h.2.1, h.1, adj_symm h.2.2⟩
  have hup : ∀ (u v : ℕ), u ≤ v → (∀ x, u ≤ x → x ≤ v → P ((x : ℤ), 0)) →
      Relation.ReflTransGen (fun u v => P u ∧ P v ∧ Adj u v) ((u : ℤ), 0) ((v : ℤ), 0) := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => intro _; exact Relation.ReflTransGen.refl
    | succ v hv ih =>
      intro hPv
      have hadj : Adj ((v : ℤ), 0) (((v + 1 : ℕ) : ℤ), 0) :=
        ⟨.right, by ext <;> simp [Line.Dir.vec]⟩
      exact Relation.ReflTransGen.tail (ih (fun x h1 h2 => hPv x h1 (by omega)))
        ⟨hPv v hv (by omega), hPv (v + 1) (by omega) le_rfl, hadj⟩
  rcases le_total a b with hab | hba
  · exact hup a b hab (fun x h1 h2 => hP x (by omega) (by omega))
  · exact rtg_symm hsymm (hup b a hba (fun x h1 h2 => hP x (by omega) (by omega)))

theorem inv_connected {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) : Connected w t st.2 := by
  set c := st.2
  set b₀ := w.mirror j₀
  have hnlc := inv_nonLeader_carry hinv
  let R := fun u v => c.occupied u ∧ c.occupied v ∧ Adj u v
  have hsymm : ∀ u v, R u v → R v u := fun _ _ h => ⟨h.2.1, h.1, adj_symm h.2.2⟩
  -- Helper: if all nodes in L0[0..L) are occupied, any two nodes in L0[0..L) are connected
  have hL0_conn : ∀ (L : ℕ), (∀ x : ℕ, x < L → c.occupied ((x : ℤ), 0)) →
      ∀ a b : ℕ, a < L → b < L → Relation.ReflTransGen R ((a : ℤ), 0) ((b : ℤ), 0) :=
    fun L hocc a b ha hb => path_L0 c.occupied hocc a b ha hb
  -- Helper: connect a non-faulty tile i to some anchor node `anc`
  -- Case 1: clean layout (no hole, no extra, no carried non-faulty tile)
  have hclean : ∀ (L : ℕ), TileLayout w t b₀ c L none (fun _ => False) →
      (∀ F, c.carry j₀ = some F → w.faultyAt t F = true) →
      Connected w t c := by
    intro L hlay hcarf i j hfi hfj
    have hpi : c.posed i := by
      rw [posed_iff_of_only_leader j₀ hnlc]; intro hc; rw [hcarf i hc] at hfi; cases hfi
    have hpj : c.posed j := by
      rw [posed_iff_of_only_leader j₀ hnlc]; intro hc; rw [hcarf j hc] at hfj; cases hfj
    rw [loc_eq_pos_of_posed hpi, loc_eq_pos_of_posed hpj]
    have hocc : ∀ x : ℕ, x < L → c.occupied ((x : ℤ), 0) := fun x hx =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 x hx (by simp); Or.inr ⟨k, hpk, hposk⟩
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
    · rcases hlay.2.1 j hpj with ⟨xj, hxj, _, hposj⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · rw [hposi, hposj]; exact hL0_conn L hocc xi xj hxi hxj
      · exact False.elim hf
      · rw [hft] at hfj; cases hfj
    · exact False.elim hf
    · rw [hft] at hfi; cases hfi
  -- Case 2: connect every non-faulty tile to some anchor node `anc`
  have hstar : ∀ (anc : Node),
      (∀ i, w.faultyAt t i = false →
        Relation.ReflTransGen R (c.loc i) anc) →
      Connected w t c := fun anc hto i j hfi hfj =>
    (hto i hfi).trans (rtg_symm hsymm (hto j hfj))
  obtain ⟨L, hL⟩ := hinv.2.2
  cases hq0 : Q.ofFin (st.1 j₀) <;> rw [hq0] at hL
  · rcases hL with ⟨rfl, hlay, hcar, _⟩
    exact hclean w.n hlay (fun F h => by rw [hcar] at h; cases h)
  · cases hL
  · cases hL
  · cases hL
  · rcases hL with ⟨rfl, hlay, hcar, _⟩
    exact hclean w.n hlay (fun F h => by rw [hcar] at h; cases h)
  · rcases hL with ⟨_, hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)
  · rcases hL with ⟨_, hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)
  · rcases hL with ⟨_, hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)
  · -- carryLeft: L ≥ 1, L0[0..L) posed, carried R at (x, 0) with x ≤ L
    rcases hL with ⟨h1, hlay, ⟨R₀, hcar⟩, ⟨x, hx, hrob⟩, _⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    by_cases hi : i = R₀
    · subst hi; rw [loc_eq_robot_of_carry hnlc hcar, hrob]
      by_cases hxl : x < L
      · exact hL0_conn L hocc x 0 hxl (by omega)
      · have hxEq : x = L := by omega
        rw [hxEq] at hrob ⊢
        have hadj : Adj ((L : ℤ), 0) (((L - 1 : ℕ) : ℤ), 0) :=
          ⟨.left, by ext <;> simp [Line.Dir.vec] <;> omega⟩
        have hstep : R ((L : ℤ), 0) (((L - 1 : ℕ) : ℤ), 0) :=
          ⟨Or.inl ⟨j₀, hrob⟩, hocc (L - 1) (by omega), hadj⟩
        exact Relation.ReflTransGen.head hstep (hL0_conn L hocc (L - 1) 0 (by omega) (by omega))
    · have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp [Ne.symm hi])
      rw [loc_eq_pos_of_posed hpi]
      rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
      · exact False.elim hf
      · rw [hft] at hfi; cases hfi
  · -- swap1: L0[0..L) posed, carried R at (x, 0) with x < L
    rcases hL with ⟨h1, hlay, ⟨R₀, hcar⟩, x, hx, hrob, _⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    by_cases hi : i = R₀
    · subst hi; rw [loc_eq_robot_of_carry hnlc hcar, hrob]; exact hL0_conn L hocc x 0 hx (by omega)
    · have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp [Ne.symm hi])
      rw [loc_eq_pos_of_posed hpi]
      rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
      · exact False.elim hf
      · rw [hft] at hfi; cases hfi
  · -- swap2: L0[0..L) posed, carried R at (x, 0) + uR b₀
    rcases hL with ⟨h1, hlay, ⟨R₀, hcar⟩, x, hx, hrob, _⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    by_cases hi : i = R₀
    · subst hi; rw [loc_eq_robot_of_carry hnlc hcar, hrob]
      have hstep : R (((x : ℤ), 0) + uR b₀) ((x : ℤ), 0) :=
        ⟨Or.inl ⟨j₀, hrob⟩, hocc x hx, adj_symm (adj_stepDir b₀ ((x : ℤ), 0) .rightUp)⟩
      exact Relation.ReflTransGen.head hstep (hL0_conn L hocc x 0 hx (by omega))
    · have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp [Ne.symm hi])
      rw [loc_eq_pos_of_posed hpi]
      rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
      · exact False.elim hf
      · rw [hft] at hfi; cases hfi
  · -- swap3: L0[0..L) posed, extra at (x, 0) + uR b₀
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, _⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
    · rw [he]
      have hstep : R (((x : ℤ), 0) + uR b₀) ((x : ℤ), 0) :=
        ⟨Or.inr ⟨R₀, hpR, hposR⟩, hocc x hx, adj_symm (adj_stepDir b₀ ((x : ℤ), 0) .rightUp)⟩
      exact Relation.ReflTransGen.head hstep (hL0_conn L hocc x 0 hx (by omega))
    · rw [hft] at hfi; cases hfi
  · -- swap4: same layout as swap3
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, _⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
    · rw [he]
      have hstep : R (((x : ℤ), 0) + uR b₀) ((x : ℤ), 0) :=
        ⟨Or.inr ⟨R₀, hpR, hposR⟩, hocc x hx, adj_symm (adj_stepDir b₀ ((x : ℤ), 0) .rightUp)⟩
      exact Relation.ReflTransGen.head hstep (hL0_conn L hocc x 0 hx (by omega))
    · rw [hft] at hfi; cases hfi
  · -- swap5: hole at x occupied by j₀ (carrying faulty F), R posed at (x, 0) + uR b₀
    rcases hL with ⟨h1, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, ⟨F, hcar, hfF⟩⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy => by
      by_cases hyx : y = x
      · subst hyx; exact Or.inl ⟨j₀, hrob⟩
      · obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (fun h => hyx (Option.some.inj h).symm)
        exact Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (fun hc => by
      rw [hcar] at hc; have := Option.some.inj hc; subst this; rw [hfF] at hfi; cases hfi)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
    · rw [he]
      have hstep : R (((x : ℤ), 0) + uR b₀) ((x : ℤ), 0) :=
        ⟨Or.inr ⟨R₀, hpR, hposR⟩, hocc x hx, adj_symm (adj_stepDir b₀ ((x : ℤ), 0) .rightUp)⟩
      exact Relation.ReflTransGen.head hstep (hL0_conn L hocc x 0 hx (by omega))
    · rw [hft] at hfi; cases hfi
  · -- swap6: bridge! (x, 0) + uL b₀ occupied by j₀ (carrying faulty F), (x, 0) + uR b₀ occupied by R
    rcases hL with ⟨h1, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, ⟨F, hcar, hfF⟩⟩
    have hocc_uL : c.occupied (((x : ℤ), 0) + uL b₀) := Or.inl ⟨j₀, hrob⟩
    have hocc_uR : c.occupied (((x : ℤ), 0) + uR b₀) := Or.inr ⟨R₀, hpR, hposR⟩
    have hbridge : R (((x : ℤ), 0) + uL b₀) (((x : ℤ), 0) + uR b₀) :=
      ⟨hocc_uL, hocc_uR, adj_bridge_mid b₀ x⟩
    refine hstar (((x : ℤ), 0) + uR b₀) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (fun hc => by
      rw [hcar] at hc; have := Option.some.inj hc; subst this; rw [hfF] at hfi; cases hfi)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, hne, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]
      have hxi_ne : xi ≠ x := fun h => hne (congrArg some h.symm)
      rcases lt_or_gt_of_ne hxi_ne with hlt | hgt
      · -- xi < x: connect xi -> x - 1 -> (x,0)+uL -> (x,0)+uR
        have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x - 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x - 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xm1 : c.occupied (((x - 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x - 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjL : Adj (((x - 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uL b₀) := by
          have hcast : ((((x - 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
          rw [hcast]; exact adj_bridge_left b₀ x
        exact (hseg.tail ⟨hocc_xm1, hocc_uL, hadjL⟩).tail hbridge
      · -- xi > x: connect xi -> x + 1 -> (x,0)+uR
        have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x + 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x + 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xp1 : c.occupied (((x + 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x + 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjR : Adj (((x + 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uR b₀) := by
          have hcast : ((((x + 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [hcast]; exact adj_symm (adj_bridge_right b₀ x)
        exact hseg.tail ⟨hocc_xp1, hocc_uR, hadjR⟩
    · rw [he]
    · rw [hft] at hfi; cases hfi
  · -- swap7: bridge! (x, 0) + uL b₀ occupied by F, (x, 0) + uR b₀ occupied by R
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc_uL : c.occupied (((x : ℤ), 0) + uL b₀) := Or.inr ⟨F, hpF, hposF⟩
    have hocc_uR : c.occupied (((x : ℤ), 0) + uR b₀) := Or.inr ⟨R₀, hpR, hposR⟩
    have hbridge : R (((x : ℤ), 0) + uL b₀) (((x : ℤ), 0) + uR b₀) :=
      ⟨hocc_uL, hocc_uR, adj_bridge_mid b₀ x⟩
    refine hstar (((x : ℤ), 0) + uR b₀) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, hne, hposi⟩ | ⟨he | he, _⟩ | ⟨_, hft⟩
    · rw [hposi]
      have hxi_ne : xi ≠ x := fun h => hne (congrArg some h.symm)
      rcases lt_or_gt_of_ne hxi_ne with hlt | hgt
      · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x - 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x - 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xm1 : c.occupied (((x - 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x - 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjL : Adj (((x - 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uL b₀) := by
          have hcast : ((((x - 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
          rw [hcast]; exact adj_bridge_left b₀ x
        exact (hseg.tail ⟨hocc_xm1, hocc_uL, hadjL⟩).tail hbridge
      · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x + 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x + 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xp1 : c.occupied (((x + 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x + 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjR : Adj (((x + 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uR b₀) := by
          have hcast : ((((x + 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [hcast]; exact adj_symm (adj_bridge_right b₀ x)
        exact hseg.tail ⟨hocc_xp1, hocc_uR, hadjR⟩
    · rw [he]
    · rw [he]; exact Relation.ReflTransGen.single hbridge
    · rw [hft] at hfi; cases hfi
  · -- swap8: identical bridge to swap7
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨R₀, hpR, hposR⟩, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc_uL : c.occupied (((x : ℤ), 0) + uL b₀) := Or.inr ⟨F, hpF, hposF⟩
    have hocc_uR : c.occupied (((x : ℤ), 0) + uR b₀) := Or.inr ⟨R₀, hpR, hposR⟩
    have hbridge : R (((x : ℤ), 0) + uL b₀) (((x : ℤ), 0) + uR b₀) :=
      ⟨hocc_uL, hocc_uR, adj_bridge_mid b₀ x⟩
    refine hstar (((x : ℤ), 0) + uR b₀) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, hne, hposi⟩ | ⟨he | he, _⟩ | ⟨_, hft⟩
    · rw [hposi]
      have hxi_ne : xi ≠ x := fun h => hne (congrArg some h.symm)
      rcases lt_or_gt_of_ne hxi_ne with hlt | hgt
      · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x - 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x - 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xm1 : c.occupied (((x - 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x - 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjL : Adj (((x - 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uL b₀) := by
          have hcast : ((((x - 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
          rw [hcast]; exact adj_bridge_left b₀ x
        exact (hseg.tail ⟨hocc_xm1, hocc_uL, hadjL⟩).tail hbridge
      · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x + 1 : ℕ) : ℤ), 0) :=
          path_L0_segment c.occupied xi (x + 1) (fun y h1 h2 => by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩)
        have hocc_xp1 : c.occupied (((x + 1 : ℕ) : ℤ), 0) := by
          obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x + 1) (by omega) (fun h => by have := Option.some.inj h; omega)
          exact Or.inr ⟨k, hpk, hposk⟩
        have hadjR : Adj (((x + 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uR b₀) := by
          have hcast : ((((x + 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [hcast]; exact adj_symm (adj_bridge_right b₀ x)
        exact hseg.tail ⟨hocc_xp1, hocc_uR, hadjR⟩
    · rw [he]
    · rw [he]; exact Relation.ReflTransGen.single hbridge
    · rw [hft] at hfi; cases hfi
  · -- swap9: bridge! (x, 0) + uL b₀ occupied by F, (x, 0) + uR b₀ occupied by j₀ (carrying R)
    rcases hL with ⟨h1, x, hx, hrob, hlay, ⟨R₀, hcar⟩, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc_uL : c.occupied (((x : ℤ), 0) + uL b₀) := Or.inr ⟨F, hpF, hposF⟩
    have hocc_uR : c.occupied (((x : ℤ), 0) + uR b₀) := Or.inl ⟨j₀, hrob⟩
    have hbridge : R (((x : ℤ), 0) + uL b₀) (((x : ℤ), 0) + uR b₀) :=
      ⟨hocc_uL, hocc_uR, adj_bridge_mid b₀ x⟩
    refine hstar (((x : ℤ), 0) + uR b₀) (fun i hfi => ?_)
    by_cases hi : i = R₀
    · subst hi; rw [loc_eq_robot_of_carry hnlc hcar, hrob]
    · have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp [Ne.symm hi])
      rw [loc_eq_pos_of_posed hpi]
      rcases hlay.2.1 i hpi with ⟨xi, hxi, hne, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
      · rw [hposi]
        have hxi_ne : xi ≠ x := fun h => hne (congrArg some h.symm)
        rcases lt_or_gt_of_ne hxi_ne with hlt | hgt
        · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x - 1 : ℕ) : ℤ), 0) :=
            path_L0_segment c.occupied xi (x - 1) (fun y h1 h2 => by
              obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
              exact Or.inr ⟨k, hpk, hposk⟩)
          have hocc_xm1 : c.occupied (((x - 1 : ℕ) : ℤ), 0) := by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x - 1) (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩
          have hadjL : Adj (((x - 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uL b₀) := by
            have hcast : ((((x - 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
            rw [hcast]; exact adj_bridge_left b₀ x
          exact (hseg.tail ⟨hocc_xm1, hocc_uL, hadjL⟩).tail hbridge
        · have hseg : Relation.ReflTransGen R ((xi : ℤ), 0) (((x + 1 : ℕ) : ℤ), 0) :=
            path_L0_segment c.occupied xi (x + 1) (fun y h1 h2 => by
              obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y (by omega) (fun h => by have := Option.some.inj h; omega)
              exact Or.inr ⟨k, hpk, hposk⟩)
          have hocc_xp1 : c.occupied (((x + 1 : ℕ) : ℤ), 0) := by
            obtain ⟨k, hpk, hposk⟩ := hlay.2.2 (x + 1) (by omega) (fun h => by have := Option.some.inj h; omega)
            exact Or.inr ⟨k, hpk, hposk⟩
          have hadjR : Adj (((x + 1 : ℕ) : ℤ), 0) (((x : ℤ), 0) + uR b₀) := by
            have hcast : ((((x + 1 : ℕ) : ℤ), 0) : Node) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hcast]; exact adj_symm (adj_bridge_right b₀ x)
          exact hseg.tail ⟨hocc_xp1, hocc_uR, hadjR⟩
      · rw [he]; exact Relation.ReflTransGen.single hbridge
      · rw [hft] at hfi; cases hfi
  · -- swap10: hole at x occupied by j₀ (carrying R), extra F at (x,0)+uL is faulty!
    rcases hL with ⟨h1, x, hx, hrob, hlay, ⟨R₀, hcar⟩, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy => by
      by_cases hyx : y = x
      · subst hyx; exact Or.inl ⟨j₀, hrob⟩
      · obtain ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (fun h => hyx (Option.some.inj h).symm)
        exact Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    by_cases hi : i = R₀
    · subst hi; rw [loc_eq_robot_of_carry hnlc hcar, hrob]; exact hL0_conn L hocc x 0 hx (by omega)
    · have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp [Ne.symm hi])
      rw [loc_eq_pos_of_posed hpi]
      rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
      · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
      · have hEq : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
        subst hEq; rw [hfF] at hfi; cases hfi
      · rw [hft] at hfi; cases hfi
  · -- swap11: L0[0..L) posed, extra F at (x,0)+uL is faulty!
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
    · have hEq : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
      subst hEq; rw [hfF] at hfi; cases hfi
    · rw [hft] at hfi; cases hfi
  · -- swap12: same as swap11
    rcases hL with ⟨h1, hcar, x, hx, hrob, hlay, ⟨F, hpF, hposF, hfF⟩⟩
    have hocc : ∀ y : ℕ, y < L → c.occupied ((y : ℤ), 0) := fun y hy =>
      let ⟨k, hpk, hposk⟩ := hlay.2.2 y hy (by simp); Or.inr ⟨k, hpk, hposk⟩
    refine hstar (0, 0) (fun i hfi => ?_)
    have hpi : c.posed i := (posed_iff_of_only_leader j₀ hnlc i).2 (by rw [hcar]; simp)
    rw [loc_eq_pos_of_posed hpi]
    rcases hlay.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · rw [hposi]; exact hL0_conn L hocc xi 0 hxi (by omega)
    · have hEq : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
      subst hEq; rw [hfF] at hfi; cases hfi
    · rw [hft] at hfi; cases hfi
  · rcases hL with ⟨hlay, ⟨F, hcar, hfF⟩, _⟩
    exact hclean L hlay (fun F' h => by rw [hcar] at h; have := Option.some.inj h; subst this; exact hfF)
  · rcases hL with ⟨hlay, ⟨F, hcar, hfF⟩, _⟩
    exact hclean L hlay (fun F' h => by rw [hcar] at h; have := Option.some.inj h; subst this; exact hfF)
  · rcases hL with ⟨hlay, ⟨F, hcar, hfF⟩, _⟩
    exact hclean L hlay (fun F' h => by rw [hcar] at h; have := Option.some.inj h; subst this; exact hfF)
  · rcases hL with ⟨hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)
  · rcases hL with ⟨hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)
  · rcases hL with ⟨hlay, hcar, _⟩
    exact hclean L hlay (fun F h => by rw [hcar] at h; cases h)

/-! ## Section 9: Liveness and Eventual Stabilization -/

theorem run_succ_q_of_act (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (j : Fin w.r)
    (hact : act t j = true) :
    Q.ofFin ((run dlmAlgo w act (t + 1)).1 j) =
      (trans (Q.ofFin ((run dlmAlgo w act t).1 j)) (view dlmAlgo w t (run dlmAlgo w act t) j)).1 := by
  change Q.ofFin (statePhase dlmAlgo w act t (run dlmAlgo w act t) j) = _
  simp [statePhase, hact, decision, dlmAlgo]

theorem run_succ_robot_of_act (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (j : Fin w.r)
    (hact : act t j = true) :
    (run dlmAlgo w act (t + 1)).2.robot j =
      moveTo w (run dlmAlgo w act t).2 j
        (trans (Q.ofFin ((run dlmAlgo w act t).1 j)) (view dlmAlgo w t (run dlmAlgo w act t) j)).2 := by
  change movePhase dlmAlgo w act t (run dlmAlgo w act t) j = _
  simp [movePhase, hact, decision, dlmAlgo]

theorem run_succ_act_of_act (w : World) (act : ℕ → Fin w.r → Bool) (t : ℕ) (j : Fin w.r) :
    (decision dlmAlgo w t (run dlmAlgo w act t) j).2.1 =
      (trans (Q.ofFin ((run dlmAlgo w act t).1 j)) (view dlmAlgo w t (run dlmAlgo w act t) j)).2 := rfl

theorem trans_leaderSweep_done {v : View 27 0} (h1 : v.nbrRobot .rightDown = none)
    (h2 : v.nbrRobot .leftDown = none) (h3 : v.nbrTile .leftDown = none) :
    trans .leaderSweep v = (.scanRight, .move .rightDown) := by
  simp [trans, h1, h2, h3]

theorem trans_leaderSweep_move {v : View 27 0} {b : Bool} (h1 : v.nbrRobot .rightDown = none)
    (h2 : v.nbrRobot .leftDown = none) (h3 : v.nbrTile .leftDown = some b) :
    trans .leaderSweep v = (.leaderSweep, .move .left) := by
  simp [trans, h1, h2, h3]

theorem trans_disposePlace_none {v : View 27 0} (h : v.here = none) :
    trans .disposePlace v = (.returnDown1, .place) := by simp [trans, h]

theorem trans_disposePlace_some {v : View 27 0} {b : Bool} (h : v.here = some b) :
    trans .disposePlace v = (.disposePlace, .move .right) := by simp [trans, h]

theorem trans_carryLeft_faulty_carry {v : View 27 0} (h : v.carrying = some true) :
    trans .carryLeft v = (.disposeUp1, .stay) := by simp [trans, h]

theorem trans_carryLeft_faulty_here {v : View 27 0} (h1 : v.carrying ≠ some true)
    (h2 : v.here = some true) : trans .carryLeft v = (.swap1, .stay) := by
  have hb : (v.carrying == some true) = false := by
    cases hc : v.carrying with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hc)
  simp [trans, hb, h2]

theorem trans_carryLeft_step {v : View 27 0} {b : Bool} (h1 : v.carrying ≠ some true)
    (h2 : v.here ≠ some true) (h3 : v.nbrTile .left = some b) :
    trans .carryLeft v = (.carryLeft, .move .left) := by
  have hb1 : (v.carrying == some true) = false := by
    cases hc : v.carrying with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hc)
  have hb2 : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h2 hh)
  simp [trans, hb1, hb2, h3]

theorem trans_fetchRight_step {v : View 27 0} {b : Bool} (h : v.nbrTile .right = some b) :
    trans .fetchRight v = (.fetchRight, .move .right) := by simp [trans, h]

theorem trans_fetchRight_faulty {v : View 27 0} (h1 : v.nbrTile .right = none)
    (h2 : v.here = some true) : trans .fetchRight v = (.disposeUp1, .lift) := by simp [trans, h1, h2]

theorem trans_fetchRight_ok {v : View 27 0} (h1 : v.nbrTile .right = none)
    (h2 : v.here ≠ some true) : trans .fetchRight v = (.carryLeft, .lift) := by
  have hb : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h2 hh)
  simp [trans, h1, hb]

theorem trans_returnLeft_some {v : View 27 0} {b : Bool} (h : v.here = some b) :
    trans .returnLeft v = (.scanLeft, .stay) := by simp [trans, h]

theorem trans_returnLeft_none {v : View 27 0} (h : v.here = none) :
    trans .returnLeft v = (.returnLeft, .move .left) := by simp [trans, h]

theorem trans_scanRight_faulty {v : View 27 0} (h : v.here = some true) :
    (trans .scanRight v).1 = .disposeUp1 ∨ (trans .scanRight v).1 = .fetchRight := by
  dsimp only [trans]; rw [if_pos (by simp [h])]; split_ifs <;> simp

theorem trans_scanLeft_faulty {v : View 27 0} (h : v.here = some true) :
    (trans .scanLeft v).1 = .disposeUp1 ∨ (trans .scanLeft v).1 = .fetchRight := by
  dsimp only [trans]; rw [if_pos (by simp [h])]; split_ifs <;> simp

theorem trans_scanRight_step {v : View 27 0} {b : Bool} (h1 : v.here ≠ some true)
    (h2 : v.nbrTile .right = some b) : trans .scanRight v = (.scanRight, .move .right) := by
  have hb : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hh)
  simp [trans, hb, h2]

theorem trans_scanRight_turn {v : View 27 0} (h1 : v.here ≠ some true)
    (h2 : v.nbrTile .right = none) : trans .scanRight v = (.scanLeft, .stay) := by
  have hb : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hh)
  simp [trans, hb, h2]

theorem trans_scanLeft_step {v : View 27 0} {b : Bool} (h1 : v.here ≠ some true)
    (h2 : v.nbrTile .left = some b) : trans .scanLeft v = (.scanLeft, .move .left) := by
  have hb : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hh)
  simp [trans, hb, h2]

theorem trans_scanLeft_turn {v : View 27 0} (h1 : v.here ≠ some true)
    (h2 : v.nbrTile .left = none) : trans .scanLeft v = (.scanRight, .stay) := by
  have hb : (v.here == some true) = false := by
    cases hh : v.here with | none => rfl | some b => cases b with | false => rfl | true => exact False.elim (h1 hh)
  simp [trans, hb, h2]

theorem nat_mono_bounded_stabilizes (f : ℕ → ℕ) (B : ℕ)
    (hmono : ∀ t, f t ≤ f (t + 1)) (hbnd : ∀ t, f t ≤ B) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hle : ∀ t₁ t₂, t₁ ≤ t₂ → f t₁ ≤ f t₂ := by
    intro t₁ t₂ h
    induction t₂, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hmono k)
  induction B with
  | zero => exact ⟨0, fun t _ => by have := hbnd t; have := hbnd 0; omega⟩
  | succ B ih =>
    by_cases hhit : ∃ T, f T = B + 1
    · obtain ⟨T, hT⟩ := hhit
      exact ⟨T, fun t ht => by have := hle T t ht; have := hbnd t; omega⟩
    · apply ih
      intro t
      have := hbnd t
      have hne : f t ≠ B + 1 := fun h => hhit ⟨t, h⟩
      omega

theorem next_act {r : ℕ} (act : ℕ → Fin r → Bool) (hfair : Fair act) (j : Fin r) (t : ℕ) :
    ∃ t' ≥ t, act t' j = true ∧ ∀ s, t ≤ s → s < t' → act s j = false := by
  classical
  have hex : ∃ d, act (t + d) j = true := by
    obtain ⟨t', ht', ha⟩ := hfair j t
    exact ⟨t' - t, by rwa [Nat.add_sub_cancel' ht']⟩
  let d := Nat.find hex
  refine ⟨t + d, Nat.le_add_right t d, Nat.find_spec hex, fun s hs1 hs2 => ?_⟩
  have hlt : s - t < d := by omega
  have hf := Nat.find_min hex hlt
  rw [Nat.add_sub_cancel' hs1] at hf
  cases ha : act s j with
  | false => rfl
  | true => exact False.elim (hf ha)

theorem robot_frozen_while_inactive (w : World) (act : ℕ → Fin w.r → Bool) (j : Fin w.r)
    {t t' : ℕ} (hle : t ≤ t') (hinact : ∀ s, t ≤ s → s < t' → act s j = false) :
    (run dlmAlgo w act t').1 j = (run dlmAlgo w act t).1 j ∧
    (run dlmAlgo w act t').2.robot j = (run dlmAlgo w act t).2.robot j := by
  induction t', hle using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    have ha : act k j = false := hinact k hk (Nat.lt_succ_self k)
    obtain ⟨h1, h2⟩ := ih (fun s hs1 hs2 => hinact s hs1 (Nat.lt_trans hs2 (Nat.lt_succ_self k)))
    refine ⟨?_, ?_⟩
    · change statePhase dlmAlgo w act k (run dlmAlgo w act k) j = _
      simp [statePhase, ha, h1]
    · change movePhase dlmAlgo w act k (run dlmAlgo w act k) j = _
      simp [movePhase, ha, h2]

theorem leader_frozen_while_inactive {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t))
    {t t' : ℕ} (hle : t ≤ t') (hinact : ∀ s, t ≤ s → s < t' → act s j₀ = false) :
    (run dlmAlgo w act t').1 j₀ = (run dlmAlgo w act t).1 j₀ ∧
    (run dlmAlgo w act t').2.robot j₀ = (run dlmAlgo w act t).2.robot j₀ ∧
    (run dlmAlgo w act t').2.pos = (run dlmAlgo w act t).2.pos ∧
    (run dlmAlgo w act t').2.carry = (run dlmAlgo w act t).2.carry := by
  induction t', hle using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k hk ih =>
    have ha : act k j₀ = false := hinact k hk (Nat.lt_succ_self k)
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun s hs1 hs2 => hinact s hs1 (Nat.lt_trans hs2 (Nat.lt_succ_self k)))
    have htp := inv_tilePhase (act := act) (hinv k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change statePhase dlmAlgo w act k (run dlmAlgo w act k) j₀ = _; simp [statePhase, ha, h1]
    · change movePhase dlmAlgo w act k (run dlmAlgo w act k) j₀ = _; simp [movePhase, ha, h2]
    · change (tilePhase dlmAlgo w act k (run dlmAlgo w act k)).pos = _; simp [htp, ha, h3]
    · change (tilePhase dlmAlgo w act k (run dlmAlgo w act k)).carry = _; simp [htp, ha, h4]

def retiredCount (w : World) (j₀ : Fin w.r) (st : State dlmAlgo w) : ℕ :=
  (Finset.univ.filter fun j : Fin w.r => j ≠ j₀ ∧ Q.ofFin (st.1 j) = .retired).card

theorem retired_stays {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) {j : Fin w.r} (hj : j ≠ j₀)
    {t : ℕ} (hret : Q.ofFin ((run dlmAlgo w act t).1 j) = .retired) :
    Q.ofFin ((run dlmAlgo w act (t + 1)).1 j) = .retired ∧
    ((run dlmAlgo w act t).2.robot j).1 ≤ ((run dlmAlgo w act (t + 1)).2.robot j).1 := by
  have hm := nonLeader_step_move (act := act) (hinv t) hj
  cases hm with
  | stay hq hp => exact ⟨hq.trans hret, by change (movePhase dlmAlgo w act t _ j).1 ≥ _; rw [hp]⟩
  | preRight hpre _ _ _ _ _ _ => rw [hret] at hpre; cases hpre
  | preRetire hpre _ _ _ => rw [hret] at hpre; cases hpre
  | retireTo2 hr1 _ _ _ _ => rcases hr1 with h | h <;> rw [hret] at h <;> cases h
  | retiredRight _ hq hp _ =>
    exact ⟨hq, by change (movePhase dlmAlgo w act t _ j).1 ≥ _; rw [hp]; simp⟩

theorem retired_stays_ge {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) {j : Fin w.r} (hj : j ≠ j₀)
    {t t' : ℕ} (hle : t ≤ t') (hret : Q.ofFin ((run dlmAlgo w act t).1 j) = .retired) :
    Q.ofFin ((run dlmAlgo w act t').1 j) = .retired ∧
    ((run dlmAlgo w act t).2.robot j).1 ≤ ((run dlmAlgo w act t').2.robot j).1 := by
  induction t', hle using Nat.le_induction with
  | base => exact ⟨hret, le_rfl⟩
  | succ k hk ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := retired_stays hinv hj h1
    exact ⟨h3, h2.trans h4⟩

theorem retiredCount_mono {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) (t : ℕ) :
    retiredCount w j₀ (run dlmAlgo w act t) ≤ retiredCount w j₀ (run dlmAlgo w act (t + 1)) := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, (retired_stays hinv hj.1 hj.2).1⟩

theorem retired_order_step {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) {j₁ j₂ : Fin w.r} (hj₁ : j₁ ≠ j₀) (hj₂ : j₂ ≠ j₀)
    {t : ℕ} (hr1 : Q.ofFin ((run dlmAlgo w act t).1 j₁) = .retired)
    (hr2 : Q.ofFin ((run dlmAlgo w act t).1 j₂) = .retired)
    (hlt : ((run dlmAlgo w act t).2.robot j₁).1 < ((run dlmAlgo w act t).2.robot j₂).1) :
    ((run dlmAlgo w act (t + 1)).2.robot j₁).1 < ((run dlmAlgo w act (t + 1)).2.robot j₂).1 := by
  have hy1 : ((run dlmAlgo w act t).2.robot j₁).2 = -2 * sgn (w.mirror j₀) := by
    rcases ((hinv t).2.1 j₁ hj₁).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
      try (rw [hr1] at h; cases h)
    exact hy
  have hy2 : ((run dlmAlgo w act t).2.robot j₂).2 = -2 * sgn (w.mirror j₀) := by
    rcases ((hinv t).2.1 j₂ hj₂).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
      try (rw [hr2] at h; cases h)
    exact hy
  have hle2 := (retired_stays hinv hj₂ hr2).2
  have hm1 := nonLeader_step_move (act := act) (hinv t) hj₁
  cases hm1 with
  | stay _ hp1 =>
    change (movePhase dlmAlgo w act t _ j₁).1 < _; rw [hp1]; omega
  | preRight hpre _ _ _ _ _ _ => rw [hr1] at hpre; cases hpre
  | preRetire hpre _ _ _ => rw [hr1] at hpre; cases hpre
  | retireTo2 h _ _ _ _ => rcases h with h | h <;> rw [hr1] at h <;> cases h
  | retiredRight _ _ hp1 hnone =>
    change (movePhase dlmAlgo w act t _ j₁).1 < _; rw [hp1]; simp only [Prod.fst_add]
    have hne : ((run dlmAlgo w act t).2.robot j₁).1 + 1 ≠ ((run dlmAlgo w act t).2.robot j₂).1 := by
      intro hEq
      have hpos : (run dlmAlgo w act t).2.robot j₂ = (run dlmAlgo w act t).2.robot j₁ + (1, 0) := by
        ext <;> simp [hy1, hy2, hEq]
      exact (robotAt_eq_none_iff (hinv t).1 _).1 hnone j₂ hpos
    omega

theorem retired_unbounded {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act) {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t))
    {T_ret : ℕ} (hstab : ∀ t ≥ T_ret, retiredCount w j₀ (run dlmAlgo w act t) = retiredCount w j₀ (run dlmAlgo w act T_ret)) :
    ∀ k : ℕ, ∀ t ≥ T_ret, ∀ j : Fin w.r, j ≠ j₀ →
      Q.ofFin ((run dlmAlgo w act t).1 j) = .retired →
      (Finset.univ.filter fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired ∧
        ((run dlmAlgo w act t).2.robot j).1 < ((run dlmAlgo w act t).2.robot j').1).card ≤ k →
      ∀ M : ℤ, ∃ t' ≥ t, M ≤ ((run dlmAlgo w act t').2.robot j).1 := by
  -- First note: for s ≥ T_ret, any retired robot was already retired at T_ret
  have hret_fixed : ∀ s ≥ T_ret, ∀ j', j' ≠ j₀ →
      Q.ofFin ((run dlmAlgo w act s).1 j') = .retired →
      Q.ofFin ((run dlmAlgo w act T_ret).1 j') = .retired := by
    intro s hs j' hj' hret'
    have hsub : (Finset.univ.filter fun j : Fin w.r => j ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act T_ret).1 j) = .retired) ⊆
        (Finset.univ.filter fun j : Fin w.r => j ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act s).1 j) = .retired) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, (retired_stays_ge hinv hj.1 hs hj.2).1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      change retiredCount w j₀ (run dlmAlgo w act s) ≤ retiredCount w j₀ (run dlmAlgo w act T_ret)
      rw [hstab s hs])
    have hmem : j' ∈ Finset.univ.filter (fun j : Fin w.r => j ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act T_ret).1 j) = .retired) := by
      rw [heq]; simp [hj', hret']
    exact (Finset.mem_filter.1 hmem).2.2
  intro k
  induction k with
  | zero =>
    intro t ht j hj hret hcard M
    -- No retired robot is to the right of j, so j is NEVER blocked!
    have hstep1 : ∀ t₁ ≥ t, ∃ t₂ ≥ t₁, ((run dlmAlgo w act t₁).2.robot j).1 + 1 ≤ ((run dlmAlgo w act t₂).2.robot j).1 := by
      intro t₁ ht₁
      obtain ⟨t₂, ht₂, hact₂, hinact⟩ := next_act act hfair j t₁
      have ⟨hq_eq, hr_eq⟩ := robot_frozen_while_inactive w act j ht₂ hinact
      have hret2 : Q.ofFin ((run dlmAlgo w act t₂).1 j) = .retired := by rw [hq_eq]; exact (retired_stays_ge hinv hj ht₁ hret).1
      -- Show no robot is at (rob t₂ j) + (1, 0)
      have hy_j : ((run dlmAlgo w act t₂).2.robot j).2 = -2 * sgn (w.mirror j₀) := by
        rcases ((hinv t₂).2.1 j hj).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
          try (rw [hret2] at h; cases h)
        exact hy
      have hfree : (run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + (1, 0)) = none := by
        rw [robotAt_eq_none_iff (hinv t₂).1]
        intro j' hj'
        have hs := sgn_ne_zero (w.mirror j₀)
        by_cases hj'0 : j' = j₀
        · rw [hj'0] at hj'
          have hy0 : ((run dlmAlgo w act t₂).2.robot j₀).2 = -2 * sgn (w.mirror j₀) := by
            rw [hj']; simp [hy_j]
          obtain ⟨L, hL⟩ := (hinv t₂).2.2
          cases hq0 : Q.ofFin ((run dlmAlgo w act t₂).1 j₀) <;> rw [hq0] at hL
          · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
          · cases hL
          · cases hL
          · cases hL
          · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp [uL_snd] at hy0; omega
          all_goals
            have := leader_y_of_phase2 (hinv t₂).2.2 (by rw [hq0]; trivial)
            rcases this with h0 | h1 | h2 <;> omega
        · have hy' : ((run dlmAlgo w act t₂).2.robot j').2 = -2 * sgn (w.mirror j₀) := by
            rw [hj']; simp [hy_j]
          have hret' : Q.ofFin ((run dlmAlgo w act t₂).1 j') = .retired := by
            rcases ((hinv t₂).2.1 j' hj'0).2 with ⟨_, hy, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h, _⟩
            · omega
            · omega
            · omega
            · exact h
          have hret't : Q.ofFin ((run dlmAlgo w act t).1 j') = .retired :=
            (retired_stays_ge hinv hj'0 ht (hret_fixed t₂ (by omega) j' hj'0 hret')).1
          have hlt2 : ((run dlmAlgo w act t₂).2.robot j).1 < ((run dlmAlgo w act t₂).2.robot j').1 := by
            rw [hj']; simp
          -- Therefore at time t, rob t j < rob t j' (since order is preserved!)
          have hlt_t : ((run dlmAlgo w act t).2.robot j).1 < ((run dlmAlgo w act t).2.robot j').1 := by
            by_contra hge
            have hne' : j' ≠ j := by intro hEq; subst hEq; omega
            have hyjt : ((run dlmAlgo w act t).2.robot j).2 = -2 * sgn (w.mirror j₀) := by
              rcases ((hinv t).2.1 j hj).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
                try (rw [hret] at h; cases h)
              exact hy
            have hyj't : ((run dlmAlgo w act t).2.robot j').2 = -2 * sgn (w.mirror j₀) := by
              rcases ((hinv t).2.1 j' hj'0).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
                try (rw [hret't] at h; cases h)
              exact hy
            have hlt_rev : ((run dlmAlgo w act t).2.robot j').1 < ((run dlmAlgo w act t).2.robot j).1 := by
              by_contra hge2
              have heq1 : ((run dlmAlgo w act t).2.robot j').1 = ((run dlmAlgo w act t).2.robot j).1 := by omega
              exact hne' ((hinv t).1 j' j (by ext <;> [exact heq1; exact hyj't.trans hyjt.symm]))
            -- By induction from t to t₂, rob j' < rob j at t₂!
            have hord : ∀ s, t ≤ s → ((run dlmAlgo w act s).2.robot j').1 < ((run dlmAlgo w act s).2.robot j).1 := by
              intro s hs
              induction s, hs using Nat.le_induction with
              | base => exact hlt_rev
              | succ m hm ihm =>
                exact retired_order_step hinv hj'0 hj
                  (retired_stays_ge hinv hj'0 hm hret't).1
                  (retired_stays_ge hinv hj hm hret).1 ihm
            have := hord t₂ (by omega); omega
          have hmem : j' ∈ Finset.univ.filter (fun j' : Fin w.r => j' ≠ j₀ ∧
              Q.ofFin ((run dlmAlgo w act t).1 j') = .retired ∧
              ((run dlmAlgo w act t).2.robot j).1 < ((run dlmAlgo w act t).2.robot j').1) := by
            simp [hj'0, hret't, hlt_t]
          have hpos := Finset.card_pos.2 ⟨j', hmem⟩
          omega
      refine ⟨t₂ + 1, by omega, ?_⟩
      rw [run_succ_robot_of_act w act t₂ j hact₂, hret2]
      let v : View 27 0 := view dlmAlgo w t₂ (run dlmAlgo w act t₂) j
      change _ ≤ (moveTo w (run dlmAlgo w act t₂).2 j (trans .retired v).2).1
      have hvr : (v.nbrRobot .right).isNone = true := by
        change ((view dlmAlgo w t₂ (run dlmAlgo w act t₂) j).nbrRobot .right).isNone = true
        rw [view_nbrRobot, stepDir_right, hfree]; rfl
      dsimp only [trans]; rw [if_pos hvr]; dsimp only
      rw [moveTo_of_none (by rw [stepDir_right]; exact hfree), stepDir_right, hr_eq]; simp
    -- Iterate hstep1 (M - x).toNat times
    have hiter : ∀ d : ℕ, ∃ t' ≥ t, ((run dlmAlgo w act t).2.robot j).1 + (d : ℤ) ≤ ((run dlmAlgo w act t').2.robot j).1 := by
      intro d
      induction d with
      | zero => exact ⟨t, le_rfl, by simp⟩
      | succ d ihd =>
        obtain ⟨t₁, ht₁, hge₁⟩ := ihd
        obtain ⟨t₂, ht₂, hge₂⟩ := hstep1 t₁ ht₁
        exact ⟨t₂, ht₁.trans ht₂, by omega⟩
    obtain ⟨t', ht', hge⟩ := hiter (M - ((run dlmAlgo w act t).2.robot j).1).toNat
    exact ⟨t', ht', by omega⟩
  | succ k ih =>
    intro t ht j hj hret hcard M
    -- Wait until every retired robot to the right of j reaches M + 1!
    let S := Finset.univ.filter fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired ∧
      ((run dlmAlgo w act t).2.robot j).1 < ((run dlmAlgo w act t).2.robot j').1
    have hS : ∀ j' ∈ S, ∃ t₁ ≥ t, M + 1 ≤ ((run dlmAlgo w act t₁).2.robot j').1 := by
      intro j' hj'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hsub : (Finset.univ.filter fun j'' : Fin w.r => j'' ≠ j₀ ∧
          Q.ofFin ((run dlmAlgo w act t).1 j'') = .retired ∧
          ((run dlmAlgo w act t).2.robot j').1 < ((run dlmAlgo w act t).2.robot j'').1) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j'' hj'' => ?_, fun heq => ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'' ⊢
          exact ⟨hj''.1, hj''.2.1, lt_trans hj'.2.2 hj''.2.2⟩
        · have : j' ∈ Finset.univ.filter (fun j'' : Fin w.r => j'' ≠ j₀ ∧
              Q.ofFin ((run dlmAlgo w act t).1 j'') = .retired ∧
              ((run dlmAlgo w act t).2.robot j').1 < ((run dlmAlgo w act t).2.robot j'').1) := by
            rw [heq]; simp [S, hj']
          simp at this
      have hcard' : (Finset.univ.filter fun j'' : Fin w.r => j'' ≠ j₀ ∧
          Q.ofFin ((run dlmAlgo w act t).1 j'') = .retired ∧
          ((run dlmAlgo w act t).2.robot j').1 < ((run dlmAlgo w act t).2.robot j'').1).card ≤ k := by
        have hltc := Finset.card_lt_card hsub
        change S.card ≤ k + 1 at hcard
        omega
      exact ih t ht j' hj'.1 hj'.2.1 hcard' (M + 1)
    choose tf htf_ge htf_val using fun j' (hj' : j' ∈ S) => hS j' hj'
    let T1 : ℕ := max t (S.attach.sup fun x => tf x.1 x.2)
    have hT1_ge : t ≤ T1 := le_max_left _ _
    have hright_past : ∀ s ≥ T1, ∀ j' ∈ S, M + 1 ≤ ((run dlmAlgo w act s).2.robot j').1 := by
      intro s hs j' hj'
      have h1 : tf j' hj' ≤ T1 := le_trans (Finset.le_sup (f := fun x : {x // x ∈ S} => tf x.1 x.2)
        (Finset.mem_attach S ⟨j', hj'⟩)) (le_max_right _ _)
      have hj'r : j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'; exact ⟨hj'.1, hj'.2.1⟩
      have hret_tf := (retired_stays_ge hinv hj'r.1 (htf_ge j' hj') hj'r.2).1
      exact (htf_val j' hj').trans (retired_stays_ge hinv hj'r.1 (h1.trans hs) hret_tf).2
    -- From T1 onwards, while (rob s j).1 < M, j is NEVER blocked!
    have hstep1 : ∀ t₁ ≥ T1, ((run dlmAlgo w act t₁).2.robot j).1 < M →
        ∃ t₂ ≥ t₁, ((run dlmAlgo w act t₁).2.robot j).1 + 1 ≤ ((run dlmAlgo w act t₂).2.robot j).1 := by
      intro t₁ ht₁ hltM
      obtain ⟨t₂, ht₂, hact₂, hinact⟩ := next_act act hfair j t₁
      have ⟨hq_eq, hr_eq⟩ := robot_frozen_while_inactive w act j ht₂ hinact
      have hret2 : Q.ofFin ((run dlmAlgo w act t₂).1 j) = .retired := by
        rw [hq_eq]; exact (retired_stays_ge hinv hj (hT1_ge.trans ht₁) hret).1
      have hy_j : ((run dlmAlgo w act t₂).2.robot j).2 = -2 * sgn (w.mirror j₀) := by
        rcases ((hinv t₂).2.1 j hj).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
          try (rw [hret2] at h; cases h)
        exact hy
      have hfree : (run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + (1, 0)) = none := by
        rw [robotAt_eq_none_iff (hinv t₂).1]
        intro j' hj'
        have hs := sgn_ne_zero (w.mirror j₀)
        by_cases hj'0 : j' = j₀
        · rw [hj'0] at hj'
          have hy0 : ((run dlmAlgo w act t₂).2.robot j₀).2 = -2 * sgn (w.mirror j₀) := by
            rw [hj']; simp [hy_j]
          obtain ⟨L, hL⟩ := (hinv t₂).2.2
          cases hq0 : Q.ofFin ((run dlmAlgo w act t₂).1 j₀) <;> rw [hq0] at hL
          · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
          · cases hL
          · cases hL
          · cases hL
          · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp [uL_snd] at hy0; omega
          all_goals
            have := leader_y_of_phase2 (hinv t₂).2.2 (by rw [hq0]; trivial)
            rcases this with h0 | h1 | h2 <;> omega
        · have hy' : ((run dlmAlgo w act t₂).2.robot j').2 = -2 * sgn (w.mirror j₀) := by
            rw [hj']; simp [hy_j]
          have hret' : Q.ofFin ((run dlmAlgo w act t₂).1 j') = .retired := by
            rcases ((hinv t₂).2.1 j' hj'0).2 with ⟨_, hy, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h, _⟩
            · omega
            · omega
            · omega
            · exact h
          have hret't : Q.ofFin ((run dlmAlgo w act t).1 j') = .retired :=
            (retired_stays_ge hinv hj'0 ht (hret_fixed t₂ (by omega) j' hj'0 hret')).1
          have hlt2 : ((run dlmAlgo w act t₂).2.robot j).1 < ((run dlmAlgo w act t₂).2.robot j').1 := by
            rw [hj']; simp
          have hlt_t : ((run dlmAlgo w act t).2.robot j).1 < ((run dlmAlgo w act t).2.robot j').1 := by
            by_contra hge
            have hne' : j' ≠ j := by intro hEq; subst hEq; omega
            have hyjt : ((run dlmAlgo w act t).2.robot j).2 = -2 * sgn (w.mirror j₀) := by
              rcases ((hinv t).2.1 j hj).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
                try (rw [hret] at h; cases h)
              exact hy
            have hyj't : ((run dlmAlgo w act t).2.robot j').2 = -2 * sgn (w.mirror j₀) := by
              rcases ((hinv t).2.1 j' hj'0).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩ <;>
                try (rw [hret't] at h; cases h)
              exact hy
            have hlt_rev : ((run dlmAlgo w act t).2.robot j').1 < ((run dlmAlgo w act t).2.robot j).1 := by
              by_contra hge2
              have heq1 : ((run dlmAlgo w act t).2.robot j').1 = ((run dlmAlgo w act t).2.robot j).1 := by omega
              exact hne' ((hinv t).1 j' j (by ext <;> [exact heq1; exact hyj't.trans hyjt.symm]))
            have hord : ∀ s, t ≤ s → ((run dlmAlgo w act s).2.robot j').1 < ((run dlmAlgo w act s).2.robot j).1 := by
              intro s hs
              induction s, hs using Nat.le_induction with
              | base => exact hlt_rev
              | succ m hm ihm =>
                exact retired_order_step hinv hj'0 hj
                  (retired_stays_ge hinv hj'0 hm hret't).1
                  (retired_stays_ge hinv hj hm hret).1 ihm
            have := hord t₂ (by omega); omega
          have hmem : j' ∈ S := by simp [S, hj'0, hret't, hlt_t]
          have hpast := hright_past t₂ (ht₁.trans ht₂) j' hmem
          rw [hj', hr_eq] at hpast; simp at hpast; omega
      refine ⟨t₂ + 1, by omega, ?_⟩
      rw [run_succ_robot_of_act w act t₂ j hact₂, hret2]
      let v : View 27 0 := view dlmAlgo w t₂ (run dlmAlgo w act t₂) j
      change _ ≤ (moveTo w (run dlmAlgo w act t₂).2 j (trans .retired v).2).1
      have hvr : (v.nbrRobot .right).isNone = true := by
        change ((view dlmAlgo w t₂ (run dlmAlgo w act t₂) j).nbrRobot .right).isNone = true
        rw [view_nbrRobot, stepDir_right, hfree]; rfl
      dsimp only [trans]; rw [if_pos hvr]; dsimp only
      rw [moveTo_of_none (by rw [stepDir_right]; exact hfree), stepDir_right, hr_eq]; simp
    -- Iterate from T1 until ≥ M
    have hiter : ∀ d : ℕ, ∀ t₁ ≥ T1, M - ((run dlmAlgo w act t₁).2.robot j).1 ≤ (d : ℤ) →
        ∃ t' ≥ t₁, M ≤ ((run dlmAlgo w act t').2.robot j).1 := by
      intro d
      induction d with
      | zero => intro t₁ _ h; exact ⟨t₁, le_rfl, by omega⟩
      | succ d ihd =>
        intro t₁ ht₁ h
        by_cases hdone : M ≤ ((run dlmAlgo w act t₁).2.robot j).1
        · exact ⟨t₁, le_rfl, hdone⟩
        · obtain ⟨t₂, ht₂, hge₂⟩ := hstep1 t₁ ht₁ (by omega)
          obtain ⟨t', ht', hM⟩ := ihd t₂ (ht₁.trans ht₂) (by omega)
          exact ⟨t', ht₂.trans ht', hM⟩
    obtain ⟨t', ht', hM⟩ := hiter (M - ((run dlmAlgo w act T1).2.robot j).1).toNat T1 le_rfl (by omega)
    exact ⟨t', hT1_ge.trans ht', hM⟩

theorem no_retire1_after {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act) {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t))
    {T_ret : ℕ} (hstab : ∀ t ≥ T_ret, retiredCount w j₀ (run dlmAlgo w act t) = retiredCount w j₀ (run dlmAlgo w act T_ret)) :
    ∀ t ≥ T_ret, ∀ j : Fin w.r, j ≠ j₀ →
      Q.ofFin ((run dlmAlgo w act t).1 j) ≠ .retireUp1 ∧
      Q.ofFin ((run dlmAlgo w act t).1 j) ≠ .retireDown1 := by
  intro t ht j hj
  -- Helper: any robot in retireUp1 or retireDown1 at t ≥ T_ret contradicts hstab!
  have habs : (Q.ofFin ((run dlmAlgo w act t).1 j) = .retireUp1 ∨
      Q.ofFin ((run dlmAlgo w act t).1 j) = .retireDown1) → False := by
    intro hr1
    -- For all s ≥ t, j CANNOT become retired (otherwise retiredCount increases > T_ret!)
    have hnotret : ∀ s ≥ t, Q.ofFin ((run dlmAlgo w act s).1 j) ≠ .retired := by
      intro s hs hret
      have hsub : (Finset.univ.filter fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired) ⊂
          (Finset.univ.filter fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act s).1 j') = .retired) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j' hj' => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          exact ⟨hj'.1, (retired_stays_ge hinv hj'.1 hs hj'.2).1⟩
        · have hmem : j ∈ Finset.univ.filter (fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired) := by
            rw [heq]; simp [hj, hret]
          have := (Finset.mem_filter.1 hmem).2.2
          rcases hr1 with h | h <;> rw [h] at this <;> cases this
      have hlt := Finset.card_lt_card hsub
      change retiredCount w j₀ (run dlmAlgo w act t) < retiredCount w j₀ (run dlmAlgo w act s) at hlt
      rw [hstab t ht, hstab s (ht.trans hs)] at hlt
      exact lt_irrefl _ hlt
    -- Therefore j stays in the same state and position forever from t onwards!
    have hstay : ∀ s ≥ t, Q.ofFin ((run dlmAlgo w act s).1 j) = Q.ofFin ((run dlmAlgo w act t).1 j) ∧
        (run dlmAlgo w act s).2.robot j = (run dlmAlgo w act t).2.robot j := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact ⟨rfl, rfl⟩
      | succ k hk ih =>
        have hm := nonLeader_step_move (act := act) (hinv k) hj
        cases hm with
        | stay hq hp => exact ⟨hq.trans ih.1, hp.trans ih.2⟩
        | preRight hpre _ _ _ _ _ _ => rw [ih.1] at hpre; rcases hr1 with h | h <;> rw [h] at hpre <;> cases hpre
        | preRetire hpre _ _ _ => rw [ih.1] at hpre; rcases hr1 with h | h <;> rw [h] at hpre <;> cases hpre
        | retireTo2 _ hq _ _ _ => exact False.elim (hnotret (k + 1) (by omega) hq)
        | retiredRight hret _ _ _ => rw [ih.1] at hret; rcases hr1 with h | h <;> rw [h] at hret <;> cases hret
    -- Wait until all retired robots at t have x > ((rob t j) + dR b₀).1!
    let M : ℤ := ((run dlmAlgo w act t).2.robot j + dR (w.mirror j₀)).1 + 1
    let Rset := Finset.univ.filter fun j' : Fin w.r => j' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t).1 j') = .retired
    have hR : ∀ j' ∈ Rset, ∃ t₁ ≥ t, M ≤ ((run dlmAlgo w act t₁).2.robot j').1 := by
      intro j' hj'
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      exact retired_unbounded hfair hinv hstab w.r t ht j' hj'.1 hj'.2
        ((Finset.card_le_univ _).trans (by simp)) M
    choose tf htf_ge htf_val using fun j' (hj' : j' ∈ Rset) => hR j' hj'
    let T1 : ℕ := max t (Rset.attach.sup fun x => tf x.1 x.2)
    have hT1_ge : t ≤ T1 := le_max_left _ _
    obtain ⟨t₂, ht₂, hact₂, _⟩ := next_act act hfair j T1
    have hst2 := hstay t₂ (hT1_ge.trans ht₂)
    -- Show both target nodes on y = -2*s₀ are free at t₂!
    have hfree_y2 : ∀ p : Node, p.2 = -2 * sgn (w.mirror j₀) → p.1 < M →
        (run dlmAlgo w act t₂).2.robotAt p = none := by
      intro p hp2 hp1
      rw [robotAt_eq_none_iff (hinv t₂).1]
      intro j' hj'
      have hs := sgn_ne_zero (w.mirror j₀)
      by_cases hj'0 : j' = j₀
      · rw [hj'0] at hj'
        obtain ⟨L, hL⟩ := (hinv t₂).2.2
        cases hq0 : Q.ofFin ((run dlmAlgo w act t₂).1 j₀) <;> rw [hq0] at hL
        · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hj'; have := congrArg Prod.snd hj'; simp at this; omega
        · cases hL
        · cases hL
        · cases hL
        · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hj'; have := congrArg Prod.snd hj'; simp [uL_snd] at this; omega
        all_goals
          have := leader_y_of_phase2 (hinv t₂).2.2 (by rw [hq0]; trivial)
          rw [hj'] at this; rcases this with h0 | h1 | h2 <;> omega
      · have hret' : Q.ofFin ((run dlmAlgo w act t₂).1 j') = .retired := by
          rcases ((hinv t₂).2.1 j' hj'0).2 with ⟨_, hy, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h, _⟩
          · rw [hj'] at hy; omega
          · rw [hj'] at hy; omega
          · rw [hj'] at hy; omega
          · exact h
        -- j' must already be in Rset at t!
        have hmem : j' ∈ Rset := by
          have hsub : Rset ⊆ (Finset.univ.filter fun j'' : Fin w.r => j'' ≠ j₀ ∧ Q.ofFin ((run dlmAlgo w act t₂).1 j'') = .retired) := by
            intro j'' hj''
            simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hj'' ⊢
            exact ⟨hj''.1, (retired_stays_ge hinv hj''.1 (hT1_ge.trans ht₂) hj''.2).1⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by
            change retiredCount w j₀ (run dlmAlgo w act t₂) ≤ retiredCount w j₀ (run dlmAlgo w act t)
            rw [hstab t₂ (by omega), hstab t ht])
          rw [heq]; simp [hj'0, hret']
        have h1 : tf j' hmem ≤ T1 := le_trans (Finset.le_sup (f := fun x : {x // x ∈ Rset} => tf x.1 x.2)
          (Finset.mem_attach Rset ⟨j', hmem⟩)) (le_max_right _ _)
        have hj't : Q.ofFin ((run dlmAlgo w act t).1 j') = .retired := (Finset.mem_filter.1 hmem).2.2
        have hret_tf := (retired_stays_ge hinv hj'0 (htf_ge j' hmem) hj't).1
        have hgeM := (htf_val j' hmem).trans (retired_stays_ge hinv hj'0 (h1.trans ht₂) hret_tf).2
        rw [hj'] at hgeM; omega
    -- Now at t₂, j is active and sees both dR and dL free, so j transitions to retired!
    have hret_next : Q.ofFin ((run dlmAlgo w act (t₂ + 1)).1 j) = .retired := by
      rw [run_succ_q_of_act w act t₂ j hact₂]
      let v : View 27 0 := view dlmAlgo w t₂ (run dlmAlgo w act t₂) j
      change (trans (Q.ofFin ((run dlmAlgo w act t₂).1 j)) v).1 = .retired
      have hyj : ((run dlmAlgo w act t₂).2.robot j).2 = -sgn (w.mirror j₀) := by
        rcases ((hinv t₂).2.1 j hj).2 with ⟨h, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨h, _⟩
        · rw [hst2.1] at h; rcases hr1 with h' | h' <;> rw [h'] at h <;> cases h
        · exact hy
        · exact hy
        · rw [hst2.1] at h; rcases hr1 with h' | h' <;> rw [h'] at h <;> cases h
      have hfreeR : (run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + dR (w.mirror j₀)) = none :=
        hfree_y2 _ (by simp [hyj, dR_snd]; omega) (by rw [hst2.2]; simp [M])
      have hfreeL : (run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + dL (w.mirror j₀)) = none := by
        refine hfree_y2 _ (by simp [hyj, dL_snd]; omega) ?_
        have hdx : (dL (w.mirror j₀)).1 + 1 = (dR (w.mirror j₀)).1 := by
          have := congrArg Prod.fst (dL_add_right (w.mirror j₀)); simpa using this
        rw [hst2.2]; simp only [M, Prod.fst_add]; omega
      rcases hr1 with hru | hrd
      · have hru2 : Q.ofFin ((run dlmAlgo w act t₂).1 j) = .retireUp1 := hst2.1.trans hru
        have hm : w.mirror j ≠ w.mirror j₀ := by
          rcases ((hinv t₂).2.1 j hj).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, _⟩ | ⟨h, _⟩ <;>
            try (rw [hru2] at h; cases h)
          exact hm
        have hdirR : stepDir (w.mirror j) .rightUp = dR (w.mirror j₀) := by
          have := retire_step_eq (w.mirror j₀) (w.mirror j); simp [hm] at this; exact this
        have hdirL : stepDir (w.mirror j) .leftUp = dL (w.mirror j₀) := by
          have := retire_left_eq (w.mirror j₀) (w.mirror j); simp [hm] at this; exact this
        have hv1 : ((v.nbrRobot .rightUp).isNone && (v.nbrRobot .leftUp).isNone) = true := by
          change (((view dlmAlgo w t₂ _ j).nbrRobot .rightUp).isNone &&
            ((view dlmAlgo w t₂ _ j).nbrRobot .leftUp).isNone) = true
          rw [view_nbrRobot, view_nbrRobot, hdirR, hdirL, hfreeR, hfreeL]; rfl
        rw [hru2]; dsimp only [trans]; rw [if_pos hv1]
      · have hrd2 : Q.ofFin ((run dlmAlgo w act t₂).1 j) = .retireDown1 := hst2.1.trans hrd
        have hm : w.mirror j = w.mirror j₀ := by
          rcases ((hinv t₂).2.1 j hj).2 with ⟨h, _⟩ | ⟨_, hm, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            try (rw [hrd2] at h; cases h)
          exact hm
        have hv1 : ((v.nbrRobot .rightDown).isNone && (v.nbrRobot .leftDown).isNone) = true := by
          change (((view dlmAlgo w t₂ _ j).nbrRobot .rightDown).isNone &&
            ((view dlmAlgo w t₂ _ j).nbrRobot .leftDown).isNone) = true
          rw [view_nbrRobot, view_nbrRobot, hm]
          change ((Option.map _ ((run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + dR (w.mirror j₀)))).isNone &&
            (Option.map _ ((run dlmAlgo w act t₂).2.robotAt ((run dlmAlgo w act t₂).2.robot j + dL (w.mirror j₀)))).isNone) = true
          rw [hfreeR, hfreeL]; rfl
        rw [hrd2]; dsimp only [trans]; rw [if_pos hv1]
    exact hnotret (t₂ + 1) (by omega) hret_next
  exact ⟨fun h => habs (Or.inl h), fun h => habs (Or.inr h)⟩

theorem eventually_leaves_pre {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act) {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) :
    ∃ T, Q.ofFin ((run dlmAlgo w act T).1 j₀) ≠ .pre := by
  have haux : ∀ d : ℕ, ∀ t,
      (Q.ofFin ((run dlmAlgo w act t).1 j₀) = .pre →
        w.n - ((run dlmAlgo w act t).2.robot j₀).1.toNat ≤ d) →
      ∃ T ≥ t, Q.ofFin ((run dlmAlgo w act T).1 j₀) ≠ .pre := by
    intro d
    induction d with
    | zero =>
      intro t hd
      by_cases hp : Q.ofFin ((run dlmAlgo w act t).1 j₀) = .pre
      · obtain ⟨L, hL⟩ := (hinv t).2.2; rw [hp] at hL; rcases hL with ⟨rfl, _, _, x, hx, hrob⟩
        have := hd hp; rw [hrob] at this; simp at this; omega
      · exact ⟨t, le_rfl, hp⟩
    | succ d ih =>
      intro t hd
      by_cases hp : Q.ofFin ((run dlmAlgo w act t).1 j₀) = .pre
      · obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hp' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .pre := by rw [hq']; exact hp
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hp'] at hL; rcases hL with ⟨rfl, hlay, _, x, hx, hrob⟩
        have hnsu : (isSweepNbr ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrRobot .rightUp) ||
            isSweepNbr ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrRobot .leftUp)) = false := by
          simp [isSweepNbr_eq_false_of_ne (hinv t') (by rw [hp']; decide)]
        have hnsd : (isSweepNbr ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrRobot .rightDown) ||
            isSweepNbr ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrRobot .leftDown)) = false := by
          simp [isSweepNbr_eq_false_of_ne (hinv t') (by rw [hp']; decide)]
        by_cases hlast : x + 1 < w.n
        · have htrR : ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right).isNone = false := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp1]; obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hlast (by simp); rw [hti]; rfl
          have hfreeR : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [stepDir_right, hrob]; exact ⟨by simp, Or.inr ⟨hp', by simp⟩⟩
          have hrrR : ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrRobot .right).isNone = true := by
            rw [view_nbrRobot, hfreeR]; rfl
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x + 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hp']
            let v : View 27 0 := view dlmAlgo w t' (run dlmAlgo w act t') j₀
            change moveTo w _ j₀ (trans .pre v).2 = _
            have h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = false := hnsu
            have h2 : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = false := hnsd
            have h3 : (v.nbrTile .right).isNone = false := htrR
            have h4 : (v.nbrRobot .right).isNone = true := hrrR
            dsimp only [trans]
            rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide),
              if_neg (by rw [h3]; decide), if_pos h4]
            dsimp only; rw [moveTo_of_none hfreeR, hrob, stepDir_right]; ext <;> simp
          obtain ⟨T, hT, hne⟩ := ih (t' + 1) (fun _ => by
            rw [hrob_next]; have := hd hp; rw [← hr', hrob] at this; simp at this ⊢; omega)
          exact ⟨T, by omega, hne⟩
        · have htrR : ((view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right).isNone = true := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hp1, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          refine ⟨t' + 1, by omega, ?_⟩
          rw [run_succ_q_of_act w act t' j₀ hact', hp']
          let v : View 27 0 := view dlmAlgo w t' (run dlmAlgo w act t') j₀
          change (trans .pre v).1 ≠ .pre
          have h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = false := hnsu
          have h2 : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = false := hnsd
          have h3 : (v.nbrTile .right).isNone = true := htrR
          dsimp only [trans]
          rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide), if_pos h3]
          decide
      · exact ⟨t, le_rfl, hp⟩
  obtain ⟨T, _, hne⟩ := haux w.n 0 (fun _ => by omega)
  exact ⟨T, hne⟩

theorem phase2_stays {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) {t t' : ℕ} (hle : t ≤ t')
    (hp2 : (Q.ofFin ((run dlmAlgo w act t).1 j₀)).isPhase2) :
    (Q.ofFin ((run dlmAlgo w act t').1 j₀)).isPhase2 := by
  induction t', hle using Nat.le_induction with
  | base => exact hp2
  | succ k _ ih => exact ((leader_step_and_next (act := act) (hinv k)).2.2.2 ih).1

theorem eventually_phase2 {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act) {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) :
    ∃ T₂, (Q.ofFin ((run dlmAlgo w act T₂).1 j₀)).isPhase2 := by
  obtain ⟨T_ret, hstab⟩ := nat_mono_bounded_stabilizes
    (fun t => retiredCount w j₀ (run dlmAlgo w act t)) w.r
    (retiredCount_mono hinv) (fun t => (Finset.card_le_univ _).trans (by simp))
  have hno1 := no_retire1_after hfair hinv hstab
  obtain ⟨T_sw, hne_pre⟩ := eventually_leaves_pre hfair hinv
  -- Once j₀ leaves pre, it is never pre again!
  have hnever_pre : ∀ s ≥ T_sw, Q.ofFin ((run dlmAlgo w act s).1 j₀) ≠ .pre := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hne_pre
    | succ k _ ih =>
      have hln := (leader_step_and_next (act := act) (hinv k)).2
      obtain ⟨L, hL⟩ := (hinv k).2.2
      cases hq : Q.ofFin ((run dlmAlgo w act k).1 j₀)
      · exact False.elim (ih hq)
      · rw [hq] at hL; cases hL
      · rw [hq] at hL; cases hL
      · rw [hq] at hL; cases hL
      · obtain ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ := hln.2.1 hq <;>
          (change Q.ofFin (statePhase dlmAlgo w act k (run dlmAlgo w act k) j₀) ≠ .pre; rw [h1]; decide)
      all_goals
        have := (hln.2.2 (by rw [hq]; trivial)).1
        intro hEq
        change Q.ofFin (statePhase dlmAlgo w act k (run dlmAlgo w act k) j₀) = .pre at hEq
        rw [hEq] at this; exact this
  -- From max T_ret T_sw, NO pre robot can ever be at (x, 0) or (x - 1, 0) under leaderSweep!
  let T0 := max T_ret T_sw
  have hno_under : ∀ t ≥ T0, ∀ x : ℕ,
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .leaderSweep →
      (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) →
      (run dlmAlgo w act t).2.robotAt ((x : ℤ), 0) = none ∧
      (run dlmAlgo w act t).2.robotAt ((x : ℤ) - 1, 0) = none := by
    intro t ht x hsw hrob
    have hnone_at : ∀ p : Node, (p = ((x : ℤ), 0) ∨ p = ((x : ℤ) - 1, 0)) →
        (run dlmAlgo w act t).2.robotAt p = none := by
      intro p hp
      rw [robotAt_eq_none_iff (hinv t).1]
      intro j hj
      have hs := sgn_ne_zero (w.mirror j₀)
      by_cases hjj : j = j₀
      · subst hjj; rw [hrob] at hj; have := congrArg Prod.snd hj
        rcases hp with rfl | rfl <;> (simp [uL_snd] at this; exact hs this)
      · have hprej : Q.ofFin ((run dlmAlgo w act t).1 j) = .pre := by
          rcases ((hinv t).2.1 j hjj).2 with ⟨h, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, hy⟩
          · exact h
          · rw [hj] at hy; rcases hp with rfl | rfl <;> (simp at hy; omega)
          · rw [hj] at hy; rcases hp with rfl | rfl <;> (simp at hy; omega)
          · rw [hj] at hy; rcases hp with rfl | rfl <;> (simp at hy; omega)
        obtain ⟨tj, htj, hactj, hinactj⟩ := next_act act hfair j t
        -- While s ∈ [t, tj], j stays at p and j₀ stays in leaderSweep at (x, 0) + uL b₀!
        have hhold : ∀ s, t ≤ s → s ≤ tj →
            (run dlmAlgo w act s).2.robot j = p ∧
            Q.ofFin ((run dlmAlgo w act s).1 j) = .pre ∧
            Q.ofFin ((run dlmAlgo w act s).1 j₀) = .leaderSweep ∧
            (run dlmAlgo w act s).2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) := by
          intro s hs1 hs2
          induction s, hs1 using Nat.le_induction with
          | base => exact ⟨hj, hprej, hsw, hrob⟩
          | succ k hk ih =>
            obtain ⟨hjp, hqjp, hq0k, hr0k⟩ := ih (by omega)
            have hactjk : act k j = false := hinactj k hk (by omega)
            have hj_stay : (run dlmAlgo w act (k + 1)).2.robot j = p ∧
                Q.ofFin ((run dlmAlgo w act (k + 1)).1 j) = .pre := by
              refine ⟨?_, ?_⟩
              · change movePhase dlmAlgo w act k _ j = p; simp [movePhase, hactjk, hjp]
              · change Q.ofFin (statePhase dlmAlgo w act k _ j) = .pre; simp [statePhase, hactjk, hqjp]
            refine ⟨hj_stay.1, hj_stay.2, ?_⟩
            have hln := (leader_step_and_next (act := act) (hinv k)).2.2.1 hq0k
            obtain ⟨x', hr0k', hcases⟩ := hln
            have hxEq : x = x' := by
              have := congrArg Prod.fst (hr0k.symm.trans hr0k'); simp at this; omega
            subst hxEq
            rcases hcases with ⟨h1, h2⟩ | ⟨_, hx1, _, hnoneR, hnoneL⟩ | ⟨_, rfl, _, hnone0⟩
            · exact ⟨h1, h2⟩
            · rcases hp with rfl | rfl
              · exact False.elim ((robotAt_eq_none_iff (hinv k).1 _).1 hnoneR j hjp)
              · have hp' : (((x : ℤ) - 1, 0) : Node) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
                exact False.elim ((robotAt_eq_none_iff (hinv k).1 _).1 hnoneL j (hjp.trans hp'))
            · rcases hp with rfl | rfl
              · exact False.elim ((robotAt_eq_none_iff (hinv k).1 _).1 hnone0 j hjp)
              · rcases ((hinv k).2.1 j hjj).2 with ⟨_, _, hx0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · rw [hjp] at hx0; simp at hx0
                · rw [hqjp] at h1; cases h1
                · rw [hqjp] at h1; cases h1
                · rw [hqjp] at h1; cases h1
        obtain ⟨hjtj, hqjtj, hq0tj, hr0tj⟩ := hhold tj htj le_rfl
        have hyj : ((run dlmAlgo w act tj).2.robot j).2 = 0 := by
          rw [hjtj]; rcases hp with rfl | rfl <;> rfl
        have hxj : ((run dlmAlgo w act tj).2.robot j).1 = (x : ℤ) ∨
            ((run dlmAlgo w act tj).2.robot j).1 = (x : ℤ) - 1 := by
          rw [hjtj]; rcases hp with rfl | rfl <;> simp
        -- Show y = -sgn b₀ has NO robots at tj (by hno1)!
        have hfree_ret : (run dlmAlgo w act tj).2.robotAt
            ((run dlmAlgo w act tj).2.robot j + dR (w.mirror j₀)) = none := by
          rw [robotAt_eq_none_iff (hinv tj).1]
          intro j' hj'
          have hy' : ((run dlmAlgo w act tj).2.robot j').2 = -sgn (w.mirror j₀) := by
            rw [hj']; simp [hyj, dR_snd]
          by_cases hj'0 : j' = j₀
          · rw [hj'0] at hy'; rw [hr0tj] at hy'; simp [uL_snd] at hy'; omega
          · rcases ((hinv tj).2.1 j' hj'0).2 with ⟨_, hy, _⟩ | ⟨hrd, _, _⟩ | ⟨hru, _, _⟩ | ⟨_, hy⟩
            · omega
            · exact (hno1 tj (by omega) j' hj'0).2 hrd
            · exact (hno1 tj (by omega) j' hj'0).1 hru
            · omega
        -- At tj, j transitions to retireDown1 or retireUp1, contradicting hno1 at tj + 1!
        have hno1_next := hno1 (tj + 1) (by omega) j hjj
        by_cases hm : w.mirror j = w.mirror j₀
        · have hsu := (nonLeader_pre_sees_sweep (hinv tj) hjj hqjtj hyj).2 ⟨hq0tj, hm, x, hr0tj, hxj⟩
          have hrd_next : Q.ofFin ((run dlmAlgo w act (tj + 1)).1 j) = .retireDown1 := by
            rw [run_succ_q_of_act w act tj j hactj, hqjtj]
            let v : View 27 0 := view dlmAlgo w tj (run dlmAlgo w act tj) j
            change (trans .pre v).1 = .retireDown1
            have h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = true := hsu
            have h2 : (v.nbrRobot .rightDown).isNone = true := by
              change ((view dlmAlgo w tj _ j).nbrRobot .rightDown).isNone = true
              rw [view_nbrRobot, hm]
              change (Option.map _ ((run dlmAlgo w act tj).2.robotAt
                ((run dlmAlgo w act tj).2.robot j + dR (w.mirror j₀)))).isNone = true
              rw [hfree_ret]; rfl
            dsimp only [trans]; rw [if_pos h1, if_pos h2]
          exact hno1_next.2 hrd_next
        · have hsu : (isSweepNbr ((view dlmAlgo w tj (run dlmAlgo w act tj) j).nbrRobot .rightUp) ||
              isSweepNbr ((view dlmAlgo w tj (run dlmAlgo w act tj) j).nbrRobot .leftUp)) = false := by
            rw [Bool.eq_false_iff]; intro h
            exact hm ((nonLeader_pre_sees_sweep (hinv tj) hjj hqjtj hyj).1 h).2.1
          have hsd := (nonLeader_pre_sees_sweep_down (hinv tj) hjj hqjtj hyj).2 ⟨hq0tj, hm, x, hr0tj, hxj⟩
          have hdir : stepDir (w.mirror j) .rightUp = dR (w.mirror j₀) := by
            have := retire_step_eq (w.mirror j₀) (w.mirror j); simp [hm] at this; exact this
          have hru_next : Q.ofFin ((run dlmAlgo w act (tj + 1)).1 j) = .retireUp1 := by
            rw [run_succ_q_of_act w act tj j hactj, hqjtj]
            let v : View 27 0 := view dlmAlgo w tj (run dlmAlgo w act tj) j
            change (trans .pre v).1 = .retireUp1
            have h1 : (isSweepNbr (v.nbrRobot .rightUp) || isSweepNbr (v.nbrRobot .leftUp)) = false := hsu
            have h2 : (isSweepNbr (v.nbrRobot .rightDown) || isSweepNbr (v.nbrRobot .leftDown)) = true := hsd
            have h3 : (v.nbrRobot .rightUp).isNone = true := by
              change ((view dlmAlgo w tj _ j).nbrRobot .rightUp).isNone = true
              rw [view_nbrRobot, hdir, hfree_ret]; rfl
            dsimp only [trans]; rw [if_neg (by rw [h1]; decide), if_pos h2, if_pos h3]
          exact hno1_next.1 hru_next
    exact ⟨hnone_at _ (Or.inl rfl), hnone_at _ (Or.inr rfl)⟩
  -- Now simple induction on x from w.n down to 0!
  have haux : ∀ d : ℕ, ∀ t ≥ T0,
      (∀ x : ℕ, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .leaderSweep →
        (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) → x ≤ d) →
      ∃ T ≥ t, (Q.ofFin ((run dlmAlgo w act T).1 j₀)).isPhase2 := by
    intro d
    induction d with
    | zero =>
      intro t ht hd
      by_cases hp2 : (Q.ofFin ((run dlmAlgo w act t).1 j₀)).isPhase2
      · exact ⟨t, le_rfl, hp2⟩
      · have hsw : Q.ofFin ((run dlmAlgo w act t).1 j₀) = .leaderSweep := by
          obtain ⟨L, hL⟩ := (hinv t).2.2
          have hnp := hnever_pre t (le_trans (le_max_right _ _) ht)
          cases hq : Q.ofFin ((run dlmAlgo w act t).1 j₀) <;>
            simp [hq, Q.isPhase2, LeaderInvAt] at hp2 hnp hL ⊢
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hsw' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .leaderSweep := by rw [hq']; exact hsw
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hsw'] at hL; rcases hL with ⟨rfl, hlay, _, x, hx, hrob⟩
        have hx0 : x = 0 := by have := hd x hsw (by rw [← hr']; exact hrob); omega
        subst hx0
        obtain ⟨hnoneR, hnoneL⟩ := hno_under t' (ht.trans ht') 0 hsw' hrob
        simp only [Nat.cast_zero, zero_sub] at hnoneR hnoneL
        have hposR : (run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .rightDown = ((0 : ℤ), 0) := by
          rw [hrob]; change ((0 : ℤ), 0) + uL _ + dR _ = _; rw [node_add_assoc, uL_add_dR]; ext <;> simp
        have hposL : (run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .leftDown = (-1, 0) := by
          rw [hrob]; change ((0 : ℤ), 0) + uL _ + dL _ = _
          cases h : w.mirror j₀ <;> ext <;> simp [h, uL, dL, stepDir, flipDir, Line.Dir.vec]
        have htl : (run dlmAlgo w act t').2.tileAt (-1, 0) = none :=
          hlay.tileAt_L0_none_of_ge (Or.inl (by omega))
        refine ⟨t' + 1, by omega, ?_⟩
        rw [run_succ_q_of_act w act t' j₀ hact', hsw']
        have htr := trans_leaderSweep_done (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
          (by rw [view_nbrRobot, hposR, hnoneR]; rfl)
          (by rw [view_nbrRobot, hposL, hnoneL]; rfl)
          (by rw [view_nbrTile, hposL, htl]; rfl)
        rw [htr]; trivial
    | succ d ih =>
      intro t ht hd
      by_cases hp2 : (Q.ofFin ((run dlmAlgo w act t).1 j₀)).isPhase2
      · exact ⟨t, le_rfl, hp2⟩
      · have hsw : Q.ofFin ((run dlmAlgo w act t).1 j₀) = .leaderSweep := by
          obtain ⟨L, hL⟩ := (hinv t).2.2
          have hnp := hnever_pre t (le_trans (le_max_right _ _) ht)
          cases hq : Q.ofFin ((run dlmAlgo w act t).1 j₀) <;>
            simp [hq, Q.isPhase2, LeaderInvAt] at hp2 hnp hL ⊢
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hsw' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .leaderSweep := by rw [hq']; exact hsw
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hsw'] at hL; rcases hL with ⟨rfl, hlay, _, x, hx, hrob⟩
        have hxd : x ≤ d + 1 := hd x hsw (by rw [← hr']; exact hrob)
        obtain ⟨hnoneR, hnoneL⟩ := hno_under t' (ht.trans ht') x hsw' hrob
        have hposR : (run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .rightDown = ((x : ℤ), 0) := by
          rw [hrob]; change ((x : ℤ), 0) + uL _ + dR _ = _; rw [node_add_assoc, uL_add_dR]; ext <;> simp
        have hposL : (run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .leftDown = ((x : ℤ) - 1, 0) := by
          rw [hrob]; change ((x : ℤ), 0) + uL _ + dL _ = _
          cases h : w.mirror j₀ <;> ext <;> simp [h, uL, dL, stepDir, flipDir, Line.Dir.vec] <;> omega
        by_cases hx1 : 1 ≤ x
        · have hp1 : (((x : ℤ) - 1, 0) : Node) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
          obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
          have hfreeL : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            left; rw [hrob, stepDir_left]; simp [uL_snd]
          have htr := trans_leaderSweep_move (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (by rw [view_nbrRobot, hposR, hnoneR]; rfl)
            (by rw [view_nbrRobot, hposL, hnoneL]; rfl)
            (by rw [view_nbrTile, hposL, hp1, hti]; rfl)
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x - 1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hsw', htr]; dsimp only
            rw [moveTo_of_none hfreeL, hrob, stepDir_left]; ext <;> simp <;> omega
          obtain ⟨T, hT, hp2'⟩ := ih (t' + 1) (by omega) (fun x' _ hrob' => by
            have := congrArg Prod.fst (hrob'.symm.trans hrob_next); simp at this; omega)
          exact ⟨T, by omega, hp2'⟩
        · have hx0 : x = 0 := by omega
          subst hx0
          have htl : (run dlmAlgo w act t').2.tileAt ((0 : ℤ) - 1, 0) = none :=
            hlay.tileAt_L0_none_of_ge (Or.inl (by omega))
          simp only [Nat.cast_zero] at hposR hposL hnoneR hnoneL
          refine ⟨t' + 1, by omega, ?_⟩
          rw [run_succ_q_of_act w act t' j₀ hact', hsw']
          have htr := trans_leaderSweep_done (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (by rw [view_nbrRobot, hposR, hnoneR]; rfl)
            (by rw [view_nbrRobot, hposL, hnoneL]; rfl)
            (by rw [view_nbrTile, hposL, htl]; rfl)
          rw [htr]; trivial
  obtain ⟨T₂, _, hp2⟩ := haux w.n T0 le_rfl (fun x hsw hrob => by
    obtain ⟨L, hL⟩ := (hinv T0).2.2; rw [hsw] at hL; rcases hL with ⟨rfl, _, _, x', hx', hr'⟩
    have := congrArg Prod.fst (hrob.symm.trans hr'); simp at this; omega)
  exact ⟨T₂, hp2⟩

/-! ### Phase 2 Stabilization when `w.f < w.n` -/

def disposedCount (w : World) (b₀ : Bool) (c : Config w.n w.r dlmAlgo.m) : ℕ :=
  (Finset.univ.filter fun i : Fin w.n => c.posed i ∧ (c.pos i).2 = 2 * sgn b₀).card

theorem disposedCount_mono {w : World} {act : ℕ → Fin w.r → Bool} {j₀ : Fin w.r}
    (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) (t : ℕ) :
    disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 ≤
    disposedCount w (w.mirror j₀) (run dlmAlgo w act (t + 1)).2 := by
  have htp := inv_tilePhase (act := act) (hinv t)
  have hnlc := inv_nonLeader_carry (hinv t)
  unfold disposedCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  change (tilePhase dlmAlgo w act t (run dlmAlgo w act t)).posed i ∧
    ((tilePhase dlmAlgo w act t (run dlmAlgo w act t)).pos i).2 = 2 * sgn (w.mirror j₀)
  rw [htp]
  split_ifs with hact
  · cases hact0 : (decision dlmAlgo w t (run dlmAlgo w act t) j₀).2.1 with
    | stay => dsimp only [tileAct]; exact hi
    | move _ => dsimp only [tileAct]; exact hi
    | pass d =>
      have hnp : ∀ q v, (trans q v).2 ≠ .pass d := by
        intro q v; cases q <;> dsimp only [trans]
        all_goals
          try (intro h; cases h)
          try (split_ifs <;> intro h <;> cases h)
      exact False.elim (hnp _ _ hact0)
    | lift =>
      cases hcar : (run dlmAlgo w act t).2.carry j₀ with
      | some _ => simp only [tileAct, hcar]; exact hi
      | none =>
        cases hti : (run dlmAlgo w act t).2.tileAt ((run dlmAlgo w act t).2.robot j₀) with
        | none => simp only [tileAct, hcar, hti]; exact hi
        | some i₀ =>
          -- Leader never lifts at y = 2 * sgn b₀!
          have hne : i ≠ i₀ := by
            intro hEq; subst hEq
            have hp0 : (run dlmAlgo w act t).2.pos i = (run dlmAlgo w act t).2.robot j₀ := by
              unfold Config.tileAt at hti
              exact (by simpa [Config.posed] using List.find?_some hti : _ ∧ _).2
            have hy0 : ((run dlmAlgo w act t).2.robot j₀).2 = 2 * sgn (w.mirror j₀) := by
              rw [← hp0]; exact hi.2
            have hs := sgn_ne_zero (w.mirror j₀)
            obtain ⟨L, hL⟩ := (hinv t).2.2
            cases hq0 : Q.ofFin ((run dlmAlgo w act t).1 j₀) <;> rw [hq0] at hL
            · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
            · cases hL
            · cases hL
            · cases hL
            · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp [uL_snd] at hy0; omega
            · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
            · rcases hL with ⟨_, _, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
            · rcases hL with ⟨_, _, _, ⟨x, _, hr⟩, _⟩; rw [hr] at hy0; simp at hy0; omega
            · rcases hL with ⟨_, _, ⟨R, hc⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, ⟨R, hc⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, ⟨R, hc⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp [uR_snd] at hy0; omega
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp at hy0; omega
            · rcases hL with ⟨_, _, _, _, _, _, ⟨F, hc, _⟩⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, _, _, _, _, ⟨F, hc, _⟩⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp [uL_snd] at hy0; omega
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp [uR_snd] at hy0; omega
            · rcases hL with ⟨_, _, _, _, _, ⟨R, hc⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, _, _, _, ⟨R, hc⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp at hy0; omega
            · rcases hL with ⟨_, _, x, _, hr, _⟩; rw [hr] at hy0; simp [uL_snd] at hy0; omega
            · rcases hL with ⟨_, ⟨F, hc, _⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, ⟨F, hc, _⟩, _⟩; rw [hc] at hcar; cases hcar
            · rcases hL with ⟨_, ⟨F, hc, _⟩, _⟩; rw [hc] at hcar; cases hcar
            · have hact0' : (trans (Q.ofFin ((run dlmAlgo w act t).1 j₀))
                  (view dlmAlgo w t (run dlmAlgo w act t) j₀)).2 = .lift := hact0
              rw [hq0] at hact0'; simp [trans] at hact0'
            · have hact0' : (trans (Q.ofFin ((run dlmAlgo w act t).1 j₀))
                  (view dlmAlgo w t (run dlmAlgo w act t) j₀)).2 = .lift := hact0
              rw [hq0] at hact0'; simp [trans] at hact0'
            · rcases hL with ⟨_, _, x, _, hr⟩; rw [hr] at hy0; simp at hy0; omega
          exact ⟨(posed_lift_iff hnlc hcar hti i).2 ⟨hi.1, hne⟩,
            by rw [tileAct_lift_eq hcar hti]; exact hi.2⟩
    | place =>
      cases hcar : (run dlmAlgo w act t).2.carry j₀ with
      | none => simp only [tileAct, hcar]; exact hi
      | some i₀ =>
        cases hti : (run dlmAlgo w act t).2.tileAt ((run dlmAlgo w act t).2.robot j₀) with
        | some _ => simp only [tileAct, hcar, hti]; exact hi
        | none =>
          have hne : i ≠ i₀ := fun hEq => hi.1 j₀ (hEq ▸ hcar)
          exact ⟨(posed_place_iff hnlc hcar hti i).2 (Or.inl hi.1),
            by rw [tileAct_place_eq hcar hti]; dsimp only; rw [Function.update_of_ne hne]; exact hi.2⟩
  · exact hi

theorem disposedCount_le_f {w : World} {t : ℕ} {j₀ : Fin w.r} {st : State dlmAlgo w}
    (hinv : Inv w t j₀ st) : disposedCount w (w.mirror j₀) st.2 ≤ w.f := by
  -- Every posed tile with y = 2 * sgn b₀ is faulty at t!
  have hfault : ∀ i : Fin w.n, st.2.posed i → (st.2.pos i).2 = 2 * sgn (w.mirror j₀) →
      w.faultyAt t i = true := by
    intro i hp hy
    have hfrom : ∀ {L hole extra}, TileLayout w t (w.mirror j₀) st.2 L hole extra → w.faultyAt t i = true := by
      intro L hole extra hl
      have hs := sgn_ne_zero (w.mirror j₀)
      rcases hl.2.1 i hp with ⟨_, _, _, hpos⟩ | ⟨_, hy1⟩ | ⟨_, hf⟩
      · rw [hpos] at hy; simp at hy; omega
      · omega
      · exact hf
    obtain ⟨L, hL⟩ := hinv.2.2
    cases hq : Q.ofFin (st.1 j₀) <;> rw [hq] at hL
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · cases hL
    · cases hL
    · cases hL
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨_, _, _, _, _, hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
    · rcases hL with ⟨hlay, _⟩; exact hfrom hlay
  unfold disposedCount World.f
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hf := hfault i hi.1 hi.2
  unfold World.faultyAt at hf
  cases hfi : w.failAt i with
  | none => rw [hfi] at hf; cases hf
  | some _ => rfl

theorem disposedCount_plus_L {w : World} {t : ℕ} {j₀ : Fin w.r} {c : Config w.n w.r dlmAlgo.m} {L : ℕ}
    (hnl : ∀ j, j ≠ j₀ → c.carry j = none) (hcar : c.carry j₀ = none)
    (hlay : TileLayout w t (w.mirror j₀) c L none (fun _ => False)) :
    L + disposedCount w (w.mirror j₀) c = w.n := by
  have hall : ∀ i : Fin w.n, c.posed i := fun i => (posed_iff_of_only_leader j₀ hnl i).2 (by rw [hcar]; simp)
  let S0 := Finset.univ.filter fun i : Fin w.n => (c.pos i).2 = 0
  let S2 := Finset.univ.filter fun i : Fin w.n => c.posed i ∧ (c.pos i).2 = 2 * sgn (w.mirror j₀)
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro i hi0 hi2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi2
    have := sgn_ne_zero (w.mirror j₀); omega
  have hunion : S0 ∪ S2 = Finset.univ := by
    ext i; simp only [S0, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hlay.2.1 i (hall i) with ⟨_, _, _, hpos⟩ | ⟨hf, _⟩ | ⟨hy, _⟩
    · left; rw [hpos]
    · exact False.elim hf
    · right; exact ⟨hall i, hy⟩
  have hcard0 : S0.card = L := by
    have hbij : S0.card = (Finset.range L).card := by
      refine Finset.card_bij (fun i _ => (c.pos i).1.toNat) ?_ ?_ ?_
      · intro i hi
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hlay.2.1 i (hall i) with ⟨x, hx, _, hpos⟩ | ⟨hf, _⟩ | ⟨hy, _⟩
        · rw [hpos]; simp [hx]
        · exact False.elim hf
        · have := sgn_ne_zero (w.mirror j₀); omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rcases hlay.2.1 i₁ (hall i₁) with ⟨x₁, _, _, hp₁⟩ | ⟨hf, _⟩ | ⟨hy, _⟩
        · rcases hlay.2.1 i₂ (hall i₂) with ⟨x₂, _, _, hp₂⟩ | ⟨hf, _⟩ | ⟨hy, _⟩
          · rw [hp₁, hp₂] at heq; simp at heq
            exact hlay.1 i₁ i₂ (hall i₁) (hall i₂) (by rw [hp₁, hp₂, heq])
          · exact False.elim hf
          · have := sgn_ne_zero (w.mirror j₀); omega
        · exact False.elim hf
        · have := sgn_ne_zero (w.mirror j₀); omega
      · intro x hx
        simp only [Finset.mem_range] at hx
        obtain ⟨i, hp, hpos⟩ := hlay.2.2 x hx (by simp)
        exact ⟨i, by simp [S0, hpos], by rw [hpos]; simp⟩
    rw [hbij, Finset.card_range]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, hcard0] at hsum
  exact hsum.symm

def maxFail (w : World) : ℕ :=
  Finset.univ.sup fun i : Fin w.n => (w.failAt i).getD 0

theorem faultyAt_eq_isSome_of_ge (w : World) {t : ℕ} (ht : maxFail w ≤ t) (i : Fin w.n) :
    w.faultyAt t i = (w.failAt i).isSome := by
  have hle : (w.failAt i).getD 0 ≤ t :=
    le_trans (Finset.le_sup (f := fun i : Fin w.n => (w.failAt i).getD 0) (Finset.mem_univ i)) ht
  unfold World.faultyAt
  cases hfi : w.failAt i with
  | none => rfl
  | some s =>
    rw [hfi] at hle; simp only [Option.getD_some] at hle
    simp [hle]

/-- Any state in `{disposePlace, disposeUp2, disposeUp1, swap1..swap12, carryLeft, fetchRight}`
eventually strictly increases `disposedCount`! -/
theorem eventually_dispose_increases {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act)
    {j₀ : Fin w.r} (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t)) :
    ∀ t,
      (Q.ofFin ((run dlmAlgo w act t).1 j₀) = .disposePlace ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .disposeUp2 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .disposeUp1 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap12 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap11 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap10 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap9 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap8 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap7 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap6 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap5 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap4 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap3 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap2 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .swap1 ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .carryLeft ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .fetchRight) →
      ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
  have hmono_le : ∀ t₁ t₂, t₁ ≤ t₂ →
      disposedCount w (w.mirror j₀) (run dlmAlgo w act t₁).2 ≤
      disposedCount w (w.mirror j₀) (run dlmAlgo w act t₂).2 := by
    intro t₁ t₂ h
    induction t₂, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (disposedCount_mono hinv k)
  -- Step 1: from disposePlace
  have hdp : ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .disposePlace →
      ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
    intro t hq
    -- Pigeonhole: among x, x+1, ..., x+w.n there is an empty node on L_{+2s₀}!
    obtain ⟨L, hL⟩ := (hinv t).2.2; rw [hq] at hL; rcases hL with ⟨hlay, ⟨F, hcar, hfF⟩, x0, hrob0⟩
    have hex_empty : ∃ k ≤ w.n,
        (run dlmAlgo w act t).2.tileAt ((((x0 + k : ℕ) : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀)) = none := by
      by_contra hall
      push_neg at hall
      -- Every k ∈ Fin (w.n + 1) maps to a distinct tile in Fin w.n: contradiction!
      have hsome : ∀ k : Fin (w.n + 1), ∃ i : Fin w.n,
          (run dlmAlgo w act t).2.tileAt ((((x0 + k.1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀)) = some i := by
        intro k
        cases h : (run dlmAlgo w act t).2.tileAt _ with
        | none => exact False.elim (hall k.1 (by omega) h)
        | some i => exact ⟨i, rfl⟩
      choose f hf using hsome
      have hinj : Function.Injective f := by
        intro k₁ k₂ heq
        have h1 := (tileAt_eq_some_iff hlay.1 _ (f k₁)).1 (hf k₁)
        have h2 := (tileAt_eq_some_iff hlay.1 _ (f k₂)).1 (hf k₂)
        rw [heq] at h1
        have := h1.2.symm.trans h2.2
        have := congrArg Prod.fst this
        simp at this
        exact Fin.ext (by omega)
      have := Fintype.card_le_of_injective f hinj
      simp at this
    obtain ⟨K, _, hK⟩ := hex_empty
    -- By induction on K, starting from x0, we reach an empty node and place F!
    have hwalk : ∀ d : ℕ, ∀ s ≥ t,
        Q.ofFin ((run dlmAlgo w act s).1 j₀) = .disposePlace →
        (run dlmAlgo w act s).2.pos = (run dlmAlgo w act t).2.pos →
        (run dlmAlgo w act s).2.carry = (run dlmAlgo w act t).2.carry →
        (∃ x : ℕ, (run dlmAlgo w act s).2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) ∧
          x + d = x0 + K) →
        ∃ t' > s, disposedCount w (w.mirror j₀) (run dlmAlgo w act s).2 <
                  disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
      intro d
      induction d with
      | zero =>
        intro s hs hqs hpos hcar' ⟨x, hrob, hxd⟩
        have hxEq : x = x0 + K := by omega
        subst hxEq
        obtain ⟨s', hs', hact', hinact⟩ := next_act act hfair j₀ s
        have ⟨hq', hr', hpos', hcar''⟩ := leader_frozen_while_inactive hinv hs' hinact
        have hqs' : Q.ofFin ((run dlmAlgo w act s').1 j₀) = .disposePlace := by rw [hq']; exact hqs
        have hrob' : (run dlmAlgo w act s').2.robot j₀ = (((x0 + K : ℕ) : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) := by
          rw [hr', hrob]
        have htn : (run dlmAlgo w act s').2.tileAt ((run dlmAlgo w act s').2.robot j₀) = none := by
          rw [hrob']
          unfold Config.tileAt at hK ⊢
          rw [hpos', hpos, hcar'', hcar']; exact hK
        have htp := inv_tilePhase (act := act) (hinv s')
        have hnlc := inv_nonLeader_carry (hinv s')
        have hcar_s' : (run dlmAlgo w act s').2.carry j₀ = some F := by rw [hcar'', hcar']; exact hcar
        have hact0 : (decision dlmAlgo w s' (run dlmAlgo w act s') j₀).2.1 = .place := by
          rw [run_succ_act_of_act, hqs',
            trans_disposePlace_none (v := view dlmAlgo w s' (run dlmAlgo w act s') j₀) (by rw [view_here, htn]; rfl)]
        refine ⟨s' + 1, by omega, ?_⟩
        have hsub : (Finset.univ.filter fun i : Fin w.n => (run dlmAlgo w act s).2.posed i ∧
              ((run dlmAlgo w act s).2.pos i).2 = 2 * sgn (w.mirror j₀)) ⊂
            (Finset.univ.filter fun i : Fin w.n => (run dlmAlgo w act (s' + 1)).2.posed i ∧
              ((run dlmAlgo w act (s' + 1)).2.pos i).2 = 2 * sgn (w.mirror j₀)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hi' : (run dlmAlgo w act s').2.posed i ∧ ((run dlmAlgo w act s').2.pos i).2 = 2 * sgn (w.mirror j₀) := by
              refine ⟨fun j => by rw [hcar'']; exact hi.1 j, by rw [hpos']; exact hi.2⟩
            have hne : i ≠ F := fun hEq => hi'.1 j₀ (hEq ▸ hcar_s')
            change (tilePhase dlmAlgo w act s' _).posed i ∧ ((tilePhase dlmAlgo w act s' _).pos i).2 = _
            rw [htp, if_pos hact', hact0]
            exact ⟨(posed_place_iff hnlc hcar_s' htn i).2 (Or.inl hi'.1),
              by rw [tileAct_place_eq hcar_s' htn]; dsimp only; rw [Function.update_of_ne hne]; exact hi'.2⟩
          · have hmem : F ∈ Finset.univ.filter (fun i : Fin w.n => (run dlmAlgo w act (s' + 1)).2.posed i ∧
                ((run dlmAlgo w act (s' + 1)).2.pos i).2 = 2 * sgn (w.mirror j₀)) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change (tilePhase dlmAlgo w act s' _).posed F ∧ ((tilePhase dlmAlgo w act s' _).pos F).2 = _
              rw [htp, if_pos hact', hact0]
              refine ⟨(posed_place_iff hnlc hcar_s' htn F).2 (Or.inr rfl), ?_⟩
              rw [tileAct_place_eq hcar_s' htn]; dsimp only; rw [Function.update_self, hrob']
              simp [uL_snd, uR_snd]; omega
            rw [← heq] at hmem
            have hpF := (Finset.mem_filter.1 hmem).2.1
            exact hpF j₀ (by rw [hcar']; exact hcar)
        exact Finset.card_lt_card hsub
      | succ d ihd =>
        intro s hs hqs hpos hcar' ⟨x, hrob, hxd⟩
        obtain ⟨s', hs', hact', hinact⟩ := next_act act hfair j₀ s
        have ⟨hq', hr', hpos', hcar''⟩ := leader_frozen_while_inactive hinv hs' hinact
        have hqs' : Q.ofFin ((run dlmAlgo w act s').1 j₀) = .disposePlace := by rw [hq']; exact hqs
        have hrob' : (run dlmAlgo w act s').2.robot j₀ = ((x : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) := by
          rw [hr', hrob]
        by_cases htn : (run dlmAlgo w act s').2.tileAt ((run dlmAlgo w act s').2.robot j₀) = none
        · -- Placed right here!
          have htp := inv_tilePhase (act := act) (hinv s')
          have hnlc := inv_nonLeader_carry (hinv s')
          have hcar_s' : (run dlmAlgo w act s').2.carry j₀ = some F := by rw [hcar'', hcar']; exact hcar
          have hact0 : (decision dlmAlgo w s' (run dlmAlgo w act s') j₀).2.1 = .place := by
            rw [run_succ_act_of_act, hqs',
              trans_disposePlace_none (v := view dlmAlgo w s' (run dlmAlgo w act s') j₀) (by rw [view_here, htn]; rfl)]
          refine ⟨s' + 1, by omega, ?_⟩
          have hsub : (Finset.univ.filter fun i : Fin w.n => (run dlmAlgo w act s).2.posed i ∧
                ((run dlmAlgo w act s).2.pos i).2 = 2 * sgn (w.mirror j₀)) ⊂
              (Finset.univ.filter fun i : Fin w.n => (run dlmAlgo w act (s' + 1)).2.posed i ∧
                ((run dlmAlgo w act (s' + 1)).2.pos i).2 = 2 * sgn (w.mirror j₀)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hi' : (run dlmAlgo w act s').2.posed i ∧ ((run dlmAlgo w act s').2.pos i).2 = 2 * sgn (w.mirror j₀) :=
                ⟨fun j => by rw [hcar'']; exact hi.1 j, by rw [hpos']; exact hi.2⟩
              have hne : i ≠ F := fun hEq => hi'.1 j₀ (hEq ▸ hcar_s')
              change (tilePhase dlmAlgo w act s' _).posed i ∧ ((tilePhase dlmAlgo w act s' _).pos i).2 = _
              rw [htp, if_pos hact', hact0]
              exact ⟨(posed_place_iff hnlc hcar_s' htn i).2 (Or.inl hi'.1),
                by rw [tileAct_place_eq hcar_s' htn]; dsimp only; rw [Function.update_of_ne hne]; exact hi'.2⟩
            · have hmem : F ∈ Finset.univ.filter (fun i : Fin w.n => (run dlmAlgo w act (s' + 1)).2.posed i ∧
                  ((run dlmAlgo w act (s' + 1)).2.pos i).2 = 2 * sgn (w.mirror j₀)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                change (tilePhase dlmAlgo w act s' _).posed F ∧ ((tilePhase dlmAlgo w act s' _).pos F).2 = _
                rw [htp, if_pos hact', hact0]
                refine ⟨(posed_place_iff hnlc hcar_s' htn F).2 (Or.inr rfl), ?_⟩
                rw [tileAct_place_eq hcar_s' htn]; dsimp only; rw [Function.update_self, hrob']
                simp [uL_snd, uR_snd]; omega
              rw [← heq] at hmem
              exact (Finset.mem_filter.1 hmem).2.1 j₀ (by rw [hcar']; exact hcar)
          exact Finset.card_lt_card hsub
        · -- Moves right to x + 1!
          cases hti : (run dlmAlgo w act s').2.tileAt ((run dlmAlgo w act s').2.robot j₀) with
          | none => exact False.elim (htn hti)
          | some i_occ =>
            have htr := trans_disposePlace_some (v := view dlmAlgo w s' (run dlmAlgo w act s') j₀)
              (by rw [view_here, hti]; rfl)
            have hfree : (run dlmAlgo w act s').2.robotAt
                ((run dlmAlgo w act s').2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
              refine leader_target_free (hinv s') (node_add_stepDir_ne _ _ _) ?_
              right; left; rw [hrob', stepDir_right]; simp [uL_snd, uR_snd]; omega
            have htp := inv_tilePhase (act := act) (hinv s')
            have hq_next : Q.ofFin ((run dlmAlgo w act (s' + 1)).1 j₀) = .disposePlace := by
              rw [run_succ_q_of_act w act s' j₀ hact', hqs', htr]
            have hr_next : (run dlmAlgo w act (s' + 1)).2.robot j₀ =
                (((x + 1 : ℕ) : ℤ), 0) + uL (w.mirror j₀) + uR (w.mirror j₀) := by
              rw [run_succ_robot_of_act w act s' j₀ hact', hqs', htr]; dsimp only
              rw [moveTo_of_none hfree, hrob', stepDir_right]; ext <;> simp <;> omega
            have hpos_next : (run dlmAlgo w act (s' + 1)).2.pos = (run dlmAlgo w act t).2.pos := by
              change (tilePhase dlmAlgo w act s' _).pos = _
              rw [htp, if_pos hact', run_succ_act_of_act, hqs', htr]; exact hpos'.trans hpos
            have hcar_next : (run dlmAlgo w act (s' + 1)).2.carry = (run dlmAlgo w act t).2.carry := by
              change (tilePhase dlmAlgo w act s' _).carry = _
              rw [htp, if_pos hact', run_succ_act_of_act, hqs', htr]; exact hcar''.trans hcar'
            obtain ⟨t', ht', hlt⟩ := ihd (s' + 1) (by omega) hq_next hpos_next hcar_next ⟨x + 1, hr_next, by omega⟩
            exact ⟨t', by omega, lt_of_le_of_lt (hmono_le s (s' + 1) (by omega)) hlt⟩
    exact hwalk K t le_rfl hq rfl rfl ⟨x0, hrob0, rfl⟩
  -- Helper for unconditional 1-step state transitions: q1 → q2 on next activation of j₀
  have h1step : ∀ (q1 q2 : Q),
      (∀ v, (trans q1 v).1 = q2) →
      (∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = q2 →
        ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                  disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2) →
      ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = q1 →
        ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                  disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
    intro q1 q2 htr h2 t hq1
    obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
    have ⟨hq', _, _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
    have hq2 : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = q2 := by
      rw [run_succ_q_of_act w act t' j₀ hact', hq', hq1]
      exact htr (view dlmAlgo w t' (run dlmAlgo w act t') j₀)
    obtain ⟨t'', ht'', hlt⟩ := h2 (t' + 1) hq2
    exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
  have hdu2 := h1step .disposeUp2 .disposePlace (fun _ => rfl) hdp
  have hdu1 := h1step .disposeUp1 .disposeUp2 (fun _ => rfl) hdu2
  have hs12 := h1step .swap12 .disposeUp2 (fun _ => rfl) hdu2
  have hs11 := h1step .swap11 .swap12 (fun _ => rfl) hs12
  have hs10 := h1step .swap10 .swap11 (fun _ => rfl) hs11
  have hs9 := h1step .swap9 .swap10 (fun _ => rfl) hs10
  have hs8 := h1step .swap8 .swap9 (fun _ => rfl) hs9
  have hs7 := h1step .swap7 .swap8 (fun _ => rfl) hs8
  have hs6 := h1step .swap6 .swap7 (fun _ => rfl) hs7
  have hs5 := h1step .swap5 .swap6 (fun _ => rfl) hs6
  have hs4 := h1step .swap4 .swap5 (fun _ => rfl) hs5
  have hs3 := h1step .swap3 .swap4 (fun _ => rfl) hs4
  have hs2 := h1step .swap2 .swap3 (fun _ => rfl) hs3
  have hs1 := h1step .swap1 .swap2 (fun _ => rfl) hs2
  -- Step 2: carryLeft
  have hcl : ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .carryLeft →
      ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
    have haux : ∀ d : ℕ, ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .carryLeft →
        ((run dlmAlgo w act t).2.robot j₀).1.toNat ≤ d →
        ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                  disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
      intro d
      induction d with
      | zero =>
        intro t hq hd
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hq'c : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .carryLeft := by rw [hq']; exact hq
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hq'c] at hL
        rcases hL with ⟨h1, hlay, ⟨R, hcar⟩, ⟨x, hx, hrob⟩, ⟨xf, hxf, hle, i_f, hp_f, hpos_f, hf_f⟩⟩
        have hx0 : x = 0 := by rw [← hr', hrob] at hd; simp at hd; omega
        subst hx0
        have hxf0 : xf = 0 := by rw [hrob] at hle; simp at hle; omega
        subst hxf0
        have hti : (run dlmAlgo w act t').2.tileAt ((run dlmAlgo w act t').2.robot j₀) = some i_f := by
          rw [tileAt_eq_some_iff hlay.1]; exact ⟨hp_f, hpos_f.trans hrob.symm⟩
        by_cases hfc : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).carrying = some true
        · have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .disposeUp1 := by
            rw [run_succ_q_of_act w act t' j₀ hact', hq'c, trans_carryLeft_faulty_carry hfc]
          obtain ⟨t'', ht'', hlt⟩ := hdu1 (t' + 1) hnext
          exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
        · have hhh : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).here = some true := by
            rw [view_here, hti]; simp [hf_f]
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .swap1 := by
            rw [run_succ_q_of_act w act t' j₀ hact', hq'c, trans_carryLeft_faulty_here hfc hhh]
          obtain ⟨t'', ht'', hlt⟩ := hs1 (t' + 1) hnext
          exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
      | succ d ih =>
        intro t hq hd
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hq'c : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .carryLeft := by rw [hq']; exact hq
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hq'c] at hL
        rcases hL with ⟨h1, hlay, ⟨R, hcar⟩, ⟨x, hx, hrob⟩, ⟨xf, hxf, hle, i_f, hp_f, hpos_f, hf_f⟩⟩
        by_cases hfc : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).carrying = some true
        · have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .disposeUp1 := by
            rw [run_succ_q_of_act w act t' j₀ hact', hq'c, trans_carryLeft_faulty_carry hfc]
          obtain ⟨t'', ht'', hlt⟩ := hdu1 (t' + 1) hnext
          exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
        · by_cases hhh : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).here = some true
          · have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .swap1 := by
              rw [run_succ_q_of_act w act t' j₀ hact', hq'c, trans_carryLeft_faulty_here hfc hhh]
            obtain ⟨t'', ht'', hlt⟩ := hs1 (t' + 1) hnext
            exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
          · have hxflt : xf < x := by
              rw [hrob] at hle; simp at hle
              by_contra hge
              have heq : xf = x := by omega
              subst heq
              have hti : (run dlmAlgo w act t').2.tileAt ((run dlmAlgo w act t').2.robot j₀) = some i_f := by
                rw [tileAt_eq_some_iff hlay.1]; exact ⟨hp_f, hpos_f.trans hrob.symm⟩
              exact hhh (by rw [view_here, hti]; simp [hf_f])
            obtain ⟨i_l, htil, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
            have htrL : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .left = some (w.faultyAt t' i_l) := by
              rw [view_nbrTile, stepDir_left, hrob]
              have hp1 : (((x : ℤ), 0) : Node) + (-1, 0) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
              rw [hp1, htil]; rfl
            have htr := trans_carryLeft_step hfc hhh htrL
            have hfree : (run dlmAlgo w act t').2.robotAt
                ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
              refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
              right; right; rw [hrob, stepDir_left]; exact ⟨by simp, Or.inl (by rw [hq'c]; trivial)⟩
            have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .carryLeft := by
              rw [run_succ_q_of_act w act t' j₀ hact', hq'c, htr]
            have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x - 1 : ℕ) : ℤ), 0) := by
              rw [run_succ_robot_of_act w act t' j₀ hact', hq'c, htr]; dsimp only
              rw [moveTo_of_none hfree, hrob, stepDir_left]; ext <;> simp <;> omega
            obtain ⟨t'', ht'', hlt⟩ := ih (t' + 1) hnext (by rw [hrob_next]; rw [← hr', hrob] at hd; simp at hd ⊢; omega)
            exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
    intro t hq; exact haux ((run dlmAlgo w act t).2.robot j₀).1.toNat t hq le_rfl
  -- Step 3: fetchRight
  have hfr : ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .fetchRight →
      ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
    have haux : ∀ d : ℕ, ∀ t, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .fetchRight →
        (∀ (L x : ℕ), TileLayout w t (w.mirror j₀) (run dlmAlgo w act t).2 L none (fun _ => False) →
          (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) → L - x ≤ d) →
        ∃ t' > t, disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 <
                  disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
      intro d
      induction d with
      | zero =>
        intro t hq hd
        obtain ⟨L, hL⟩ := (hinv t).2.2; rw [hq] at hL; rcases hL with ⟨_, hlay, _, ⟨x, hx, hrob⟩, _⟩
        have := hd L x hlay hrob; omega
      | succ d ih =>
        intro t hq hd
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', hpos', hcar'⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hq'f : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .fetchRight := by rw [hq']; exact hq
        obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hq'f] at hL; rcases hL with ⟨h2, hlay, hcar, ⟨x, hx, hrob⟩, _⟩
        have hL_t : TileLayout w t (w.mirror j₀) (run dlmAlgo w act t).2 L none (fun _ => False) := by
          obtain ⟨L', hL'⟩ := (hinv t).2.2; rw [hq] at hL'; rcases hL' with ⟨_, hlayt, hcart, _⟩
          have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv t)) hcart hlayt
          have h2' := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcar hlay
          have heqD : disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 =
              disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 := by
            unfold disposedCount
            refine congrArg Finset.card (Finset.ext fun i => ?_)
            rw [Finset.mem_filter, Finset.mem_filter]
            simp [Config.posed, hpos', hcar']
          have : L' = L := by omega
          subst this; exact hlayt
        have hxd : L - x ≤ d + 1 := hd L x hL_t (by rw [← hr', hrob])
        by_cases hlast : x + 1 < L
        · obtain ⟨i_r, htir, _, _⟩ := hlay.tileAt_L0_some hlast (by simp)
          have htrR : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right = some (w.faultyAt t' i_r) := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp1, htir]; rfl
          have htr := trans_fetchRight_step htrR
          have hfree : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [hrob, stepDir_right]; exact ⟨by simp, Or.inl (by rw [hq'f]; trivial)⟩
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .fetchRight := by
            rw [run_succ_q_of_act w act t' j₀ hact', hq'f, htr]
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x + 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hq'f, htr]; dsimp only
            rw [moveTo_of_none hfree, hrob, stepDir_right]; ext <;> simp
          have htp := inv_tilePhase (act := act) (hinv t')
          have hpos_next : (run dlmAlgo w act (t' + 1)).2.pos = (run dlmAlgo w act t').2.pos := by
            change (tilePhase dlmAlgo w act t' _).pos = _
            rw [htp, if_pos hact', run_succ_act_of_act, hq'f, htr]; rfl
          have hcar_next : (run dlmAlgo w act (t' + 1)).2.carry = (run dlmAlgo w act t').2.carry := by
            change (tilePhase dlmAlgo w act t' _).carry = _
            rw [htp, if_pos hact', run_succ_act_of_act, hq'f, htr]; rfl
          obtain ⟨t'', ht'', hlt⟩ := ih (t' + 1) hnext (fun L' x' hlay' hrob' => by
            have hxEq : x' = x + 1 := by have := congrArg Prod.fst (hrob'.symm.trans hrob_next); simp at this; omega
            have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv (t' + 1))) (by rw [hcar_next]; exact hcar) hlay'
            have h2' := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcar hlay
            have heqD : disposedCount w (w.mirror j₀) (run dlmAlgo w act (t' + 1)).2 =
                disposedCount w (w.mirror j₀) (run dlmAlgo w act t').2 := by
              unfold disposedCount
              refine congrArg Finset.card (Finset.ext fun i => ?_)
              rw [Finset.mem_filter, Finset.mem_filter]
              simp [Config.posed, hpos_next, hcar_next]
            omega)
          exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
        · have htrR : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right = none := by
            rw [view_nbrTile, stepDir_right, hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [hp1, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          by_cases hhh : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).here = some true
          · have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .disposeUp1 := by
              rw [run_succ_q_of_act w act t' j₀ hact', hq'f, trans_fetchRight_faulty htrR hhh]
            obtain ⟨t'', ht'', hlt⟩ := hdu1 (t' + 1) hnext
            exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
          · have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .carryLeft := by
              rw [run_succ_q_of_act w act t' j₀ hact', hq'f, trans_fetchRight_ok htrR hhh]
            obtain ⟨t'', ht'', hlt⟩ := hcl (t' + 1) hnext
            exact ⟨t'', by omega, lt_of_le_of_lt (hmono_le t (t' + 1) (by omega)) hlt⟩
    intro t hq
    exact haux w.n t hq (fun L x hlay _ => by
      obtain ⟨L', hL⟩ := (hinv t).2.2; rw [hq] at hL
      have := disposedCount_plus_L (inv_nonLeader_carry (hinv t)) hL.2.2.1 hlay; omega)
  intro t hcases
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hdp t h
  · exact hdu2 t h
  · exact hdu1 t h
  · exact hs12 t h
  · exact hs11 t h
  · exact hs10 t h
  · exact hs9 t h
  · exact hs8 t h
  · exact hs7 t h
  · exact hs6 t h
  · exact hs5 t h
  · exact hs4 t h
  · exact hs3 t h
  · exact hs2 t h
  · exact hs1 t h
  · exact hcl t h
  · exact hfr t h

theorem scan_forever_no_faulty_L0 {w : World} {act : ℕ → Fin w.r → Bool} (hfair : Fair act)
    {j₀ : Fin w.r} (hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t))
    {T_scan L : ℕ}
    (hlay0 : TileLayout w T_scan (w.mirror j₀) (run dlmAlgo w act T_scan).2 L none (fun _ => False))
    (hcar0 : (run dlmAlgo w act T_scan).2.carry j₀ = none)
    (hscan_forever : ∀ t ≥ T_scan,
      (Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanRight ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanLeft) ∧
      (run dlmAlgo w act t).2.pos = (run dlmAlgo w act T_scan).2.pos ∧
      (run dlmAlgo w act t).2.carry = (run dlmAlgo w act T_scan).2.carry) :
    ∀ i : Fin w.n,
      (run dlmAlgo w act T_scan).2.posed i →
      ((run dlmAlgo w act T_scan).2.pos i).2 = 0 →
      w.faultyAt T_scan i = false := by
  intro i hpi hyi
  by_contra hnf
  have hfi : w.faultyAt T_scan i = true := by cases h : w.faultyAt T_scan i <;> simp [h] at hnf ⊢
  have hlay_at : ∀ t ≥ T_scan,
      TileLayout w t (w.mirror j₀) (run dlmAlgo w act t).2 L none (fun _ => False) := by
    intro t ht
    obtain ⟨hqt, hpost, hcart⟩ := hscan_forever t ht
    obtain ⟨L', hL'⟩ := (hinv t).2.2
    have hD : disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 =
        disposedCount w (w.mirror j₀) (run dlmAlgo w act T_scan).2 := by
      unfold disposedCount
      refine congrArg Finset.card (Finset.ext fun k => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [Config.posed, hpost, hcart]
    have h2 := disposedCount_plus_L (inv_nonLeader_carry (hinv T_scan)) hcar0 hlay0
    rcases hqt with h | h <;> rw [h] at hL'
    · have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv t)) hL'.2.2.1 hL'.2.1
      have : L' = L := by omega
      subst this; exact hL'.2.1
    · have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv t)) hL'.2.2.1 hL'.2.1
      have : L' = L := by omega
      subst this; exact hL'.2.1
  have hnotf_at : ∀ t ≥ T_scan, act t j₀ = true →
      (view dlmAlgo w t (run dlmAlgo w act t) j₀).here ≠ some true := by
    intro t ht hact hhh
    have hqnext := (hscan_forever (t + 1) (by omega)).1
    rcases (hscan_forever t ht).1 with hsr | hsl
    · have hbad := trans_scanRight_faulty (v := view dlmAlgo w t (run dlmAlgo w act t) j₀) hhh
      rw [← hsr] at hbad; rw [← run_succ_q_of_act w act t j₀ hact] at hbad
      rcases hqnext with h | h <;> rcases hbad with hb | hb <;> rw [hb] at h <;> cases h
    · have hbad := trans_scanLeft_faulty (v := view dlmAlgo w t (run dlmAlgo w act t) j₀) hhh
      rw [← hsl] at hbad; rw [← run_succ_q_of_act w act t j₀ hact] at hbad
      rcases hqnext with h | h <;> rcases hbad with hb | hb <;> rw [hb] at h <;> cases h
  rcases hlay0.2.1 i hpi with ⟨xi, hxi, _, hposi⟩ | ⟨hf, _⟩ | ⟨hy2, _⟩
  · have hhit : ∀ t ≥ T_scan, (run dlmAlgo w act t).2.robot j₀ = ((xi : ℤ), 0) → False := by
      intro t ht hrob
      obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
      have ⟨_, hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
      obtain ⟨_, hpost', hcart'⟩ := hscan_forever t' (ht.trans ht')
      have hlay' := hlay_at t' (ht.trans ht')
      have hti : (run dlmAlgo w act t').2.tileAt ((run dlmAlgo w act t').2.robot j₀) = some i := by
        rw [hr', hrob, tileAt_eq_some_iff hlay'.1]
        exact ⟨fun j => by rw [hcart']; exact hpi j, by rw [hpost']; exact hposi⟩
      have hfi' : w.faultyAt t' i = true := faultyAt_mono w (ht.trans ht') i hfi
      exact hnotf_at t' (ht.trans ht') hact' (by rw [view_here, hti]; simp [hfi'])
    have hvisit_R : ∀ d : ℕ, ∀ t ≥ T_scan,
        Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanRight →
        ∀ x : ℕ, (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) →
        x ≤ xi → xi - x ≤ d → False := by
      intro d
      induction d with
      | zero =>
        intro t ht _ x hrob hle hd
        have hxEq : x = xi := by omega
        subst hxEq; exact hhit t ht hrob
      | succ d ih =>
        intro t ht hqr x hrob hle hd
        by_cases heq : x = xi
        · subst heq; exact hhit t ht hrob
        · obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hqr' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanRight := by rw [hq']; exact hqr
          have hlay' := hlay_at t' (ht.trans ht')
          obtain ⟨k, htk, _, _⟩ := hlay'.tileAt_L0_some (x := x + 1) (by omega) (by simp)
          have htrR : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right = some (w.faultyAt t' k) := by
            rw [view_nbrTile, stepDir_right, hr', hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp1, htk]; rfl
          have htr := trans_scanRight_step (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (hnotf_at t' (ht.trans ht') hact') htrR
          have hfree : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [hr', hrob, stepDir_right]; exact ⟨by simp, Or.inl (by rw [hqr']; trivial)⟩
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanRight := by
            rw [run_succ_q_of_act w act t' j₀ hact', hqr', htr]
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x + 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hqr', htr]; dsimp only
            rw [moveTo_of_none hfree, hr', hrob, stepDir_right]; ext <;> simp
          exact ih (t' + 1) (by omega) hnext (x + 1) hrob_next (by omega) (by omega)
    have hvisit_L : ∀ d : ℕ, ∀ t ≥ T_scan,
        Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanLeft →
        ∀ x : ℕ, (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) →
        xi ≤ x → x - xi ≤ d → False := by
      intro d
      induction d with
      | zero =>
        intro t ht _ x hrob hle hd
        have hxEq : x = xi := by omega
        subst hxEq; exact hhit t ht hrob
      | succ d ih =>
        intro t ht hql x hrob hle hd
        by_cases heq : x = xi
        · subst heq; exact hhit t ht hrob
        · obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hql' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanLeft := by rw [hq']; exact hql
          have hlay' := hlay_at t' (ht.trans ht')
          have hxL : x < L := by
            obtain ⟨L', hL'⟩ := (hinv t').2.2; rw [hql'] at hL'
            rcases hL' with ⟨_, hlayL', hcarL', x', hx', hr'x⟩
            have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcarL' hlayL'
            have h2 := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcarL' hlay'
            have hxEq' : x' = x := by
              have := congrArg Prod.fst (hr'x.symm.trans (hr'.trans hrob)); simp at this; omega
            omega
          obtain ⟨k, htk, _, _⟩ := hlay'.tileAt_L0_some (x := x - 1) (by omega) (by simp)
          have htrL : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .left = some (w.faultyAt t' k) := by
            rw [view_nbrTile, stepDir_left, hr', hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (-1, 0) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
            rw [hp1, htk]; rfl
          have htr := trans_scanLeft_step (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (hnotf_at t' (ht.trans ht') hact') htrL
          have hfree : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [hr', hrob, stepDir_left]; exact ⟨by simp, Or.inl (by rw [hql']; trivial)⟩
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanLeft := by
            rw [run_succ_q_of_act w act t' j₀ hact', hql', htr]
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x - 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hql', htr]; dsimp only
            rw [moveTo_of_none hfree, hr', hrob, stepDir_left]; ext <;> simp <;> omega
          exact ih (t' + 1) (by omega) hnext (x - 1) hrob_next (by omega) (by omega)
    have hturn_R : ∀ d : ℕ, ∀ t ≥ T_scan,
        Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanRight →
        ∀ x : ℕ, x < L → (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) →
        L - 1 - x ≤ d → False := by
      intro d
      induction d with
      | zero =>
        intro t ht hqr x hx hrob hd
        have hxEq : x = L - 1 := by omega
        subst hxEq
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hqr' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanRight := by rw [hq']; exact hqr
        have hlay' := hlay_at t' (ht.trans ht')
        have htrR : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right = none := by
          rw [view_nbrTile, stepDir_right, hr', hrob]
          have hL1 : 1 ≤ L := by omega
          have hp1 : ((((L - 1 : ℕ) : ℤ), 0) : Node) + (1, 0) = ((L : ℤ), 0) := by
            ext
            · change ((L - 1 : ℕ) : ℤ) + 1 = (L : ℤ); omega
            · rfl
          rw [hp1, hlay'.tileAt_L0_none_of_ge (Or.inr le_rfl)]; rfl
        have htr := trans_scanRight_turn (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
          (hnotf_at t' (ht.trans ht') hact') htrR
        have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanLeft := by
          rw [run_succ_q_of_act w act t' j₀ hact', hqr', htr]
        have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((L - 1 : ℕ) : ℤ), 0) := by
          rw [run_succ_robot_of_act w act t' j₀ hact', hqr', htr]; dsimp only [moveTo]; rw [hr', hrob]
        exact hvisit_L (L - 1 - xi) (t' + 1) (by omega) hnext (L - 1) hrob_next (by omega) le_rfl
      | succ d ih =>
        intro t ht hqr x hx hrob hd
        by_cases hlast : x + 1 < L
        · obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hqr' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanRight := by rw [hq']; exact hqr
          have hlay' := hlay_at t' (ht.trans ht')
          obtain ⟨k, htk, _, _⟩ := hlay'.tileAt_L0_some hlast (by simp)
          have htrR : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .right = some (w.faultyAt t' k) := by
            rw [view_nbrTile, stepDir_right, hr', hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (1, 0) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [hp1, htk]; rfl
          have htr := trans_scanRight_step (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (hnotf_at t' (ht.trans ht') hact') htrR
          have hfree : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .right) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [hr', hrob, stepDir_right]; exact ⟨by simp, Or.inl (by rw [hqr']; trivial)⟩
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanRight := by
            rw [run_succ_q_of_act w act t' j₀ hact', hqr', htr]
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x + 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hqr', htr]; dsimp only
            rw [moveTo_of_none hfree, hr', hrob, stepDir_right]; ext <;> simp
          exact ih (t' + 1) (by omega) hnext (x + 1) hlast hrob_next (by omega)
        · exact ih t ht hqr x hx hrob (by omega)
    have hturn_L : ∀ d : ℕ, ∀ t ≥ T_scan,
        Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanLeft →
        ∀ x : ℕ, x < L → (run dlmAlgo w act t).2.robot j₀ = ((x : ℤ), 0) →
        x ≤ d → False := by
      intro d
      induction d with
      | zero =>
        intro t ht hql x hx hrob hd
        have hxEq : x = 0 := by omega
        subst hxEq
        obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
        have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
        have hql' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanLeft := by rw [hq']; exact hql
        have hlay' := hlay_at t' (ht.trans ht')
        have htrL : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .left = none := by
          rw [view_nbrTile, stepDir_left, hr', hrob]
          have hp1 : ((((0 : ℕ) : ℤ), 0) : Node) + (-1, 0) = (-1, 0) := by ext <;> simp
          rw [hp1, hlay'.tileAt_L0_none_of_ge (Or.inl (by omega))]; rfl
        have htr := trans_scanLeft_turn (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
          (hnotf_at t' (ht.trans ht') hact') htrL
        have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanRight := by
          rw [run_succ_q_of_act w act t' j₀ hact', hql', htr]
        have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((0 : ℕ) : ℤ), 0) := by
          rw [run_succ_robot_of_act w act t' j₀ hact', hql', htr]; dsimp only [moveTo]; rw [hr', hrob]
        exact hvisit_R xi (t' + 1) (by omega) hnext 0 hrob_next (Nat.zero_le xi) (by omega)
      | succ d ih =>
        intro t ht hql x hx hrob hd
        by_cases hx0 : 1 ≤ x
        · obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hql' : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .scanLeft := by rw [hq']; exact hql
          have hlay' := hlay_at t' (ht.trans ht')
          have hxL : x < L := by
            obtain ⟨L', hL'⟩ := (hinv t').2.2; rw [hql'] at hL'
            rcases hL' with ⟨_, hlayL', hcarL', x', hx', hr'x⟩
            have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcarL' hlayL'
            have h2 := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcarL' hlay'
            have hxEq' : x' = x := by
              have := congrArg Prod.fst (hr'x.symm.trans (hr'.trans hrob)); simp at this; omega
            omega
          obtain ⟨k, htk, _, _⟩ := hlay'.tileAt_L0_some (x := x - 1) (by omega) (by simp)
          have htrL : (view dlmAlgo w t' (run dlmAlgo w act t') j₀).nbrTile .left = some (w.faultyAt t' k) := by
            rw [view_nbrTile, stepDir_left, hr', hrob]
            have hp1 : (((x : ℤ), 0) : Node) + (-1, 0) = (((x - 1 : ℕ) : ℤ), 0) := by ext <;> simp <;> omega
            rw [hp1, htk]; rfl
          have htr := trans_scanLeft_step (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
            (hnotf_at t' (ht.trans ht') hact') htrL
          have hfree : (run dlmAlgo w act t').2.robotAt
              ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
            refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
            right; right; rw [hr', hrob, stepDir_left]; exact ⟨by simp, Or.inl (by rw [hql']; trivial)⟩
          have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .scanLeft := by
            rw [run_succ_q_of_act w act t' j₀ hact', hql', htr]
          have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (((x - 1 : ℕ) : ℤ), 0) := by
            rw [run_succ_robot_of_act w act t' j₀ hact', hql', htr]; dsimp only
            rw [moveTo_of_none hfree, hr', hrob, stepDir_left]; ext <;> simp <;> omega
          exact ih (t' + 1) (by omega) hnext (x - 1) (by omega) hrob_next (by omega)
        · exact ih t ht hql x hx hrob (by omega)
    obtain ⟨L', hL'⟩ := (hinv T_scan).2.2
    rcases (hscan_forever T_scan le_rfl).1 with hsr | hsl
    · rw [hsr] at hL'; rcases hL' with ⟨_, hlay', hcar', x, hx, hrob⟩
      have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv T_scan)) hcar' hlay'
      have h2 := disposedCount_plus_L (inv_nonLeader_carry (hinv T_scan)) hcar0 hlay0
      have : L' = L := by omega
      subst this
      exact hturn_R (L' - 1 - x) T_scan le_rfl hsr x hx hrob le_rfl
    · rw [hsl] at hL'; rcases hL' with ⟨_, hlay', hcar', x, hx, hrob⟩
      have h1 := disposedCount_plus_L (inv_nonLeader_carry (hinv T_scan)) hcar' hlay'
      have h2 := disposedCount_plus_L (inv_nonLeader_carry (hinv T_scan)) hcar0 hlay0
      have : L' = L := by omega
      subst this
      exact hturn_L x T_scan le_rfl hsl x hx hrob le_rfl
  · exact False.elim hf
  · have := sgn_ne_zero (w.mirror j₀); omega

theorem dlmAlgo_solves (w : World) (hadm : model_line_many.admits dlmAlgo w) :
    model_line_many.Solves dlmAlgo w := by
  obtain ⟨h1r, hrn, hinj⟩ := hadm
  obtain ⟨j₀, hlead⟩ := exists_leader w h1r hinj
  intro act hfair
  have hinv : ∀ t, Inv w t j₀ (run dlmAlgo w act t) := inv_run w act hinj j₀ hlead
  refine ⟨fun t => (hinv t).1, fun t => inv_connected (hinv t), fun hfn => ?_⟩
  obtain ⟨T₂, hp2⟩ := eventually_phase2 hfair hinv
  obtain ⟨T_d0, hstab_d0⟩ := nat_mono_bounded_stabilizes
    (fun t => disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2) w.f
    (disposedCount_mono hinv) (fun t => disposedCount_le_f (hinv t))
  let T_d := max T_d0 (max T₂ (maxFail w))
  have hstab_d : ∀ t ≥ T_d,
      disposedCount w (w.mirror j₀) (run dlmAlgo w act t).2 =
      disposedCount w (w.mirror j₀) (run dlmAlgo w act T_d).2 := fun t ht => by
    rw [hstab_d0 t (le_trans (le_max_left _ _) ht), hstab_d0 T_d (le_max_left _ _)]
  have hq_allowed : ∀ t ≥ T_d,
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanRight ∨
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanLeft ∨
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnDown1 ∨
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnDown2 ∨
      Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnLeft := by
    intro t ht
    have hp2t := phase2_stays hinv (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht) hp2
    have hnot : ∀ (hbad : _), False := fun hbad => by
      obtain ⟨t', ht', hlt⟩ := eventually_dispose_increases hfair hinv t hbad
      rw [hstab_d t ht, hstab_d t' (by omega)] at hlt
      exact lt_irrefl _ hlt
    cases hq : Q.ofFin ((run dlmAlgo w act t).1 j₀)
    · rw [hq] at hp2t; cases hp2t
    · rw [hq] at hp2t; cases hp2t
    · rw [hq] at hp2t; cases hp2t
    · rw [hq] at hp2t; cases hp2t
    · rw [hq] at hp2t; cases hp2t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact False.elim (hnot (by simp [hq]))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hreach_scan : ∃ T_scan ≥ T_d,
      Q.ofFin ((run dlmAlgo w act T_scan).1 j₀) = .scanRight ∨
      Q.ofFin ((run dlmAlgo w act T_scan).1 j₀) = .scanLeft := by
    have hrl : ∀ t ≥ T_d, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnLeft →
        ∃ T ≥ t, Q.ofFin ((run dlmAlgo w act T).1 j₀) = .scanLeft := by
      have haux : ∀ d : ℕ, ∀ t ≥ T_d, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnLeft →
          ((run dlmAlgo w act t).2.robot j₀).1.toNat ≤ d →
          ∃ T ≥ t, Q.ofFin ((run dlmAlgo w act T).1 j₀) = .scanLeft := by
        intro d
        induction d with
        | zero =>
          intro t ht hq hd
          obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hqr : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .returnLeft := by rw [hq']; exact hq
          obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hqr] at hL; rcases hL with ⟨hlay, hcar, x, hx0, hrob⟩
          have hL1 : 1 ≤ L := by
            have hsum := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcar hlay
            have hle := disposedCount_le_f (hinv t'); omega
          have hxge := hx0 hL1
          have hxEq : x = 0 := by rw [← hr', hrob] at hd; simp at hd; omega
          subst hxEq
          obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := 0) hL1 (by simp)
          simp only [Nat.cast_zero] at hti
          refine ⟨t' + 1, by omega, ?_⟩
          rw [run_succ_q_of_act w act t' j₀ hact', hqr,
            trans_returnLeft_some (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
              (by rw [view_here, hrob, hti]; rfl)]
        | succ d ih =>
          intro t ht hq hd
          obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
          have ⟨hq', hr', _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
          have hqr : Q.ofFin ((run dlmAlgo w act t').1 j₀) = .returnLeft := by rw [hq']; exact hq
          obtain ⟨L, hL⟩ := (hinv t').2.2; rw [hqr] at hL; rcases hL with ⟨hlay, hcar, x, hx0, hrob⟩
          have hL1 : 1 ≤ L := by
            have hsum := disposedCount_plus_L (inv_nonLeader_carry (hinv t')) hcar hlay
            have hle := disposedCount_le_f (hinv t'); omega
          have hxge := hx0 hL1
          by_cases hxL : x < (L : ℤ)
          · obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some (x := x.toNat) (by omega) (by simp)
            have hpx : (((x.toNat : ℤ), 0) : Node) = (x, 0) := by ext <;> simp <;> omega
            rw [hpx] at hti
            refine ⟨t' + 1, by omega, ?_⟩
            rw [run_succ_q_of_act w act t' j₀ hact', hqr,
              trans_returnLeft_some (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
                (by rw [view_here, hrob, hti]; rfl)]
          · have htn : (run dlmAlgo w act t').2.tileAt ((run dlmAlgo w act t').2.robot j₀) = none := by
              rw [hrob]; exact hlay.tileAt_L0_none_of_ge (Or.inr (by omega))
            have htr := trans_returnLeft_none (v := view dlmAlgo w t' (run dlmAlgo w act t') j₀)
              (by rw [view_here, htn]; rfl)
            have hfree : (run dlmAlgo w act t').2.robotAt
                ((run dlmAlgo w act t').2.robot j₀ + stepDir (w.mirror j₀) .left) = none := by
              refine leader_target_free (hinv t') (node_add_stepDir_ne _ _ _) ?_
              right; right; rw [hrob, stepDir_left]; exact ⟨by simp, Or.inl (by rw [hqr]; trivial)⟩
            have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .returnLeft := by
              rw [run_succ_q_of_act w act t' j₀ hact', hqr, htr]
            have hrob_next : (run dlmAlgo w act (t' + 1)).2.robot j₀ = (x - 1, 0) := by
              rw [run_succ_robot_of_act w act t' j₀ hact', hqr, htr]; dsimp only
              rw [moveTo_of_none hfree, hrob, stepDir_left]; ext <;> simp <;> omega
            obtain ⟨T, hT, hsc⟩ := ih (t' + 1) (by omega) hnext (by
              rw [hrob_next]; rw [← hr', hrob] at hd; simp at hd ⊢; omega)
            exact ⟨T, by omega, hsc⟩
      intro t ht hq; exact haux ((run dlmAlgo w act t).2.robot j₀).1.toNat t ht hq le_rfl
    have hrd2 : ∀ t ≥ T_d, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnDown2 →
        ∃ T ≥ t, Q.ofFin ((run dlmAlgo w act T).1 j₀) = .scanLeft := by
      intro t ht hq
      obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
      have ⟨hq', _, _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
      have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .returnLeft := by
        rw [run_succ_q_of_act w act t' j₀ hact', hq', hq]; rfl
      obtain ⟨T, hT, hsc⟩ := hrl (t' + 1) (by omega) hnext
      exact ⟨T, by omega, hsc⟩
    have hrd1 : ∀ t ≥ T_d, Q.ofFin ((run dlmAlgo w act t).1 j₀) = .returnDown1 →
        ∃ T ≥ t, Q.ofFin ((run dlmAlgo w act T).1 j₀) = .scanLeft := by
      intro t ht hq
      obtain ⟨t', ht', hact', hinact⟩ := next_act act hfair j₀ t
      have ⟨hq', _, _, _⟩ := leader_frozen_while_inactive hinv ht' hinact
      have hnext : Q.ofFin ((run dlmAlgo w act (t' + 1)).1 j₀) = .returnDown2 := by
        rw [run_succ_q_of_act w act t' j₀ hact', hq', hq]; rfl
      obtain ⟨T, hT, hsc⟩ := hrd2 (t' + 1) (by omega) hnext
      exact ⟨T, by omega, hsc⟩
    rcases hq_allowed T_d le_rfl with h | h | h | h | h
    · exact ⟨T_d, le_rfl, Or.inl h⟩
    · exact ⟨T_d, le_rfl, Or.inr h⟩
    · obtain ⟨T, hT, hsc⟩ := hrd1 T_d le_rfl h; exact ⟨T, hT, Or.inr hsc⟩
    · obtain ⟨T, hT, hsc⟩ := hrd2 T_d le_rfl h; exact ⟨T, hT, Or.inr hsc⟩
    · obtain ⟨T, hT, hsc⟩ := hrl T_d le_rfl h; exact ⟨T, hT, Or.inr hsc⟩
  obtain ⟨T_scan, hTscan_ge, hscan0⟩ := hreach_scan
  have hscan_forever : ∀ t ≥ T_scan,
      (Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanRight ∨
       Q.ofFin ((run dlmAlgo w act t).1 j₀) = .scanLeft) ∧
      (run dlmAlgo w act t).2.pos = (run dlmAlgo w act T_scan).2.pos ∧
      (run dlmAlgo w act t).2.carry = (run dlmAlgo w act T_scan).2.carry := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hscan0, rfl, rfl⟩
    | succ k hk ih =>
      obtain ⟨hqk, hposk, hcark⟩ := ih
      have hqnext := hq_allowed (k + 1) (by omega)
      have htp := inv_tilePhase (act := act) (hinv k)
      by_cases hactk : act k j₀ = true
      · have hnotf : (view dlmAlgo w k (run dlmAlgo w act k) j₀).here ≠ some true := by
          intro hhh
          have hbad : Q.ofFin ((run dlmAlgo w act (k + 1)).1 j₀) = .disposeUp1 ∨
              Q.ofFin ((run dlmAlgo w act (k + 1)).1 j₀) = .fetchRight := by
            rcases hqk with hsr | hsl
            · have := trans_scanRight_faulty (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hhh
              rw [← hsr, ← run_succ_q_of_act w act k j₀ hactk] at this; exact this
            · have := trans_scanLeft_faulty (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hhh
              rw [← hsl, ← run_succ_q_of_act w act k j₀ hactk] at this; exact this
          rcases hbad with hb | hb <;> rcases hqnext with h | h | h | h | h <;> rw [hb] at h <;> cases h
        rcases hqk with hsr | hsl
        · cases htrR : (view dlmAlgo w k (run dlmAlgo w act k) j₀).nbrTile .right with
          | some b =>
            have htr := trans_scanRight_step (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hnotf htrR
            refine ⟨Or.inl (by rw [run_succ_q_of_act w act k j₀ hactk, hsr, htr]), ?_, ?_⟩
            · change (tilePhase dlmAlgo w act k _).pos = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsr, htr]; exact hposk
            · change (tilePhase dlmAlgo w act k _).carry = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsr, htr]; exact hcark
          | none =>
            have htr := trans_scanRight_turn (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hnotf htrR
            refine ⟨Or.inr (by rw [run_succ_q_of_act w act k j₀ hactk, hsr, htr]), ?_, ?_⟩
            · change (tilePhase dlmAlgo w act k _).pos = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsr, htr]; exact hposk
            · change (tilePhase dlmAlgo w act k _).carry = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsr, htr]; exact hcark
        · cases htrL : (view dlmAlgo w k (run dlmAlgo w act k) j₀).nbrTile .left with
          | some b =>
            have htr := trans_scanLeft_step (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hnotf htrL
            refine ⟨Or.inr (by rw [run_succ_q_of_act w act k j₀ hactk, hsl, htr]), ?_, ?_⟩
            · change (tilePhase dlmAlgo w act k _).pos = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsl, htr]; exact hposk
            · change (tilePhase dlmAlgo w act k _).carry = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsl, htr]; exact hcark
          | none =>
            have htr := trans_scanLeft_turn (v := view dlmAlgo w k (run dlmAlgo w act k) j₀) hnotf htrL
            refine ⟨Or.inl (by rw [run_succ_q_of_act w act k j₀ hactk, hsl, htr]), ?_, ?_⟩
            · change (tilePhase dlmAlgo w act k _).pos = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsl, htr]; exact hposk
            · change (tilePhase dlmAlgo w act k _).carry = _; rw [htp, if_pos hactk, run_succ_act_of_act, hsl, htr]; exact hcark
      · refine ⟨?_, ?_, ?_⟩
        · change Q.ofFin (statePhase dlmAlgo w act k _ j₀) = .scanRight ∨
              Q.ofFin (statePhase dlmAlgo w act k _ j₀) = .scanLeft
          rw [statePhase, if_neg hactk]; exact hqk
        · change (tilePhase dlmAlgo w act k _).pos = _; simp [htp, hactk, hposk]
        · change (tilePhase dlmAlgo w act k _).carry = _; simp [htp, hactk, hcark]
  have ⟨L, hL1, hlay0, hcar0⟩ : ∃ L, 1 ≤ L ∧
      TileLayout w T_scan (w.mirror j₀) (run dlmAlgo w act T_scan).2 L none (fun _ => False) ∧
      (run dlmAlgo w act T_scan).2.carry j₀ = none := by
    obtain ⟨L, hL⟩ := (hinv T_scan).2.2
    rcases hscan0 with h | h <;> rw [h] at hL <;> exact ⟨L, hL.1, hL.2.1, hL.2.2.1⟩
  have hno_faulty_L0 := scan_forever_no_faulty_L0 hfair hinv hlay0 hcar0 hscan_forever
  refine ⟨⟨T_scan, fun t ht => ?_⟩, fun i s hfis => ⟨max T_scan s, le_max_right _ _, fun t ht => ?_⟩⟩
  · obtain ⟨_, hpost, hcart⟩ := hscan_forever t ht
    have hall_posed : ∀ k : Fin w.n, (run dlmAlgo w act t).2.posed k := fun k =>
      (posed_iff_of_only_leader j₀ (inv_nonLeader_carry (hinv t)) k).2 (by rw [hcart, hcar0]; simp)
    have hpos_L0 : ∀ k : Fin w.n, w.faultyAt t k = false →
        ∃ x : ℕ, x < L ∧ (run dlmAlgo w act t).2.pos k = ((x : ℤ), 0) := by
      intro k hfk
      have hp0 : (run dlmAlgo w act T_scan).2.posed k :=
        (posed_iff_of_only_leader j₀ (inv_nonLeader_carry (hinv T_scan)) k).2 (by rw [hcar0]; simp)
      rcases hlay0.2.1 k hp0 with ⟨x, hx, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · exact ⟨x, hx, by rw [hpost]; exact hpos⟩
      · exact False.elim hf
      · have := faultyAt_mono w ht k hft; rw [this] at hfk; cases hfk
    refine ⟨fun k hfk => ?_, fun k₁ k₂ hfk₁ hfk₂ x hle₁ hle₂ => ?_⟩
    · obtain ⟨_, _, hpos⟩ := hpos_L0 k hfk
      exact ⟨hall_posed k, by rw [hpos]⟩
    · obtain ⟨x₁, hx₁, hpos₁⟩ := hpos_L0 k₁ hfk₁
      obtain ⟨x₂, hx₂, hpos₂⟩ := hpos_L0 k₂ hfk₂
      rw [hpos₁] at hle₁; rw [hpos₂] at hle₂; simp at hle₁ hle₂
      obtain ⟨k, hpk, hposk⟩ := hlay0.2.2 x.toNat (by omega) (by simp)
      have hfk0 : w.faultyAt T_scan k = false := hno_faulty_L0 k hpk (by rw [hposk])
      have hmax : maxFail w ≤ T_scan := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTscan_ge
      have hfk : w.faultyAt t k = false := by
        rw [faultyAt_eq_isSome_of_ge w (hmax.trans ht), ← faultyAt_eq_isSome_of_ge w hmax]; exact hfk0
      exact ⟨k, hfk, hall_posed k, by rw [hpost, hposk]; ext <;> simp <;> omega⟩
  · have ht1 : T_scan ≤ t := le_trans (le_max_left _ _) ht
    obtain ⟨_, hpost, hcart⟩ := hscan_forever t ht1
    intro ⟨hpt, hy0⟩
    have hp0 : (run dlmAlgo w act T_scan).2.posed i := fun j => by rw [← hcart]; exact hpt j
    have hy0' : ((run dlmAlgo w act T_scan).2.pos i).2 = 0 := by rw [← hpost]; exact hy0
    have hfk0 := hno_faulty_L0 i hp0 hy0'
    have hmax : maxFail w ≤ T_scan := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTscan_ge
    rw [faultyAt_eq_isSome_of_ge w hmax, hfis] at hfk0
    simp at hfk0

/-! ## Section 10: Survey Row Theorem -/

/-- **Survey result [Nokhanji2023Dynamic]** (Theorem 7, p. 45), on the variant
"Line, any number of agents, common direction" (`line_many`), over `model_line_many`. -/
theorem obligation_Nokhanji2023Dynamic_line_many_0 :
    Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_many_0
      Models.model_line_many Models.model_line_many_assumptions := by
  rw [show Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_many_0
      Models.model_line_many Models.model_line_many_assumptions ↔
      model_line_many_row0 from Iff.rfl, model_line_many_row0_iff]
  exact ⟨dlmAlgo, ⟨w0, w0_admitted⟩, fun w hadm => dlmAlgo_solves w hadm⟩

end MobilityMatters.Survey.HybridMaintenance.RowsLineMany
