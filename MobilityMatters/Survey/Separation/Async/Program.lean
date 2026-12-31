module

public import MobilityMatters.Survey.Separation.AsyncModel
public import MobilityMatters.Survey.Separation.Shared.ProgramFrame
public import MobilityMatters.Survey.Separation.Shared.ProgramLook
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-!
# The program for `separation/async`: SEPARATELINES with corrections, and its equivariance (P1)

Hub task 6852, step 2b of the contract of task 6839.  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Sections III and IV, pp. 185-189.  This file holds one
program for all numbers of robots and of colours, and the proof that it does not depend on the frames
beyond each robot's own right.  **It does not prove that the program separates the colours.**  The label
of the result to come is "Theorem 2, for SEPARATELINES with corrections", never the algorithm as
printed.

| source | Lean name | status |
|---|---|---|
| the program, all cases | `Step`, `worldDest`, `program` | DEFINED |
| P1 in grid units: the rules commute with the reflection, which exchanges the sides | `gridStep_mir` | PROVED |
| P1: the rules commute with every map that keeps the vertical axis | `AxisMap.step_map`, `AxisMap.worldDest_map` | PROVED |
| P1 for one frame of the axes (p. 185) | `program_frame` | PROVED |
| P1 for the *Look* of `modelAt δ` | `program_look` | PROVED |
| sanity: one colour, distinct abscissae, no common line: go to `L_u` | `worldDest_rise` | PROVED |
| repair D5: the ambiguity with the printed row distances (an identity) | `printed_rows_ambiguous` | PROVED |
| repair D5: no ambiguity with rows at half-integer distances | `rows_not_confused` | PROVED |
| P2 to P7 below, Theorem 2 (p. 189), the survey row | text below | STATED ONLY |

## The rules, first match wins

`Step σ own O t` relates what a robot sees to its destination `t`; `σ = ±1` is its own right.  The robot
goes to `t` if exactly one `t` is related, otherwise it stays.  Grid rules are written in units of the
spacing `α`, with the observing robot at height `0` and the line of symmetry at `u = 0`.

| case | rule | Lean | origin |
|---|---|---|---|
| one colour, on one horizontal or vertical line | stay | `Step` | paper, p. 189, `n = 2, 3` |
| two robots with one abscissa | the lowest robot of the column moves horizontally by `1/5` of the distance to the next column | `Spread` | REPAIR of p. 187 (paper: second from the top, `1/3`, towards `L_u`) |
| one colour | go up to `L_u` | `Rise` | paper, p. 189; for `n ≥ 5` ours |
| `n = 4`, two colours | first colour to its top row, second colour lower by the width | `Four` | REPAIR of p. 189 (paper: on the `α`-grid) |
| one row, not equidistant | go to the equidistant place if the way is free | `Line` | paper, p. 187 |
| grid, follower with a signal | go to the row of the signal | `Obey` | paper, p. 188 |
| grid, follower, final phase | last signal `α/4` down or up, then return | `LastAs` | paper, p. 188; the test `Final` for the phase is ours |
| grid, leader with a signal not yet obeyed | hold, even if the colour is wrong | `ActiveAt` | REPAIR D4 |
| grid, leader, robots left to serve | signal the closest one, return to the base | `SignalStep` | paper, p. 188; the test `Service` is ours |
| grid, other leader's signal not yet obeyed | wait | `OtherActive` | REPAIR D4 |
| grid, leader, final phase | go to the row of the caller | `FinalStep` | paper, p. 188 |
| grid, otherwise | leaders break the grid | `BreakStep` | REPAIR D3 |
| otherwise | go up to `L_u` | `Rise` | paper, p. 187 |

* **D1** (terminal test).  There is no terminal test: with `Final` and no caller, all followers are on
  the row of their colour, so a colour has one row.
* **D2** (special signal).  Not needed: `BreakStep` replaces SPECIAL SIGNAL (p. 188).
* **D3** (who breaks, and where).  Only leaders break.  A leader goes to the column of its base, then down
  to `α` below the lowest follower; when every leader is at least `α/2` below every follower it moves
  horizontally to `α/2` from its base.  End leaders move outwards.  The median, which is the robot of
  the line of symmetry, moves to the side on which it is, and from the line to its own right.
* **D4** (order of the cases).  The order of the table.  The abscissae become equidistant only by `Line`,
  when all robots are on one row, so a robot on its way up is not taken for a robot on a grid.
* **D5** (rows, new).  Row `k` is at distance `(k + 1/2) α` from `Ξ`; the paper has `k α` (p. 188).  With
  `k α` a served robot can take `Ξ` for the row of the others' colour and itself for a robot of the
  leaders' colour.  It cannot decide, because it does not see its own colour.  Our rules then ran
  into a livelock in simulation.  The paper does not say how a robot recognises the last phase, so
  this is not claimed as an error of the printed algorithm.

## Simulation (evidence, not proof)

A floating-point ASYNC simulation of a Python version of these rules (non-rigid stops, reflected and
rescaled frames, outdated *Looks*): 9673 runs with the final rules, `n = 2, …, 11`, no failure.  The
Lean text is a transcription by hand.  Set-up, seeds and all failing runs are in the notes of task 6852.
Without holding, without going down first, or without waiting for the other leader no run failed
either; these rules keep outdated moves out of later phases, which P2 needs.  One kind of outdated
move remains: a last signal in an invalid start may still be pending when the grid is broken.

## The statements for the follow-up tasks: STATED ONLY

They were type-checked in a scratch file against this one; none is proved, and P5 to P7 are supported
only by the simulation.  P2 also needs an invariant that lists the pending target of every robot in
each case of the table.  `P7_main` gives `Theorem2` by associativity of the product, and
`row_of_theorem2` then gives the row.  Open `SeparationAsync` and `PlaneEvents` of `Assemble`.

```
def epochs (δ : ℝ) (w : ColouredWorld) : ℕ := w.n * (⌈height w / δ⌉₊ + ⌈width w / δ⌉₊)

def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

def P2_collision : Prop := CollisionFree program

def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

def P4_decode : Prop := ∀ (n κ : ℕ) (b Ξ Ξ' : ℝ) (i i' k k' : ℕ) (s s' : ℝ),
  1 ≤ i → 1 ≤ i' → 2 * i < n → 2 * i' < n → 1 ≤ k → k ≤ κ → 1 ≤ k' → k' ≤ κ →
  (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) →
  sig n κ b Ξ (b + s * i) k = sig n κ b Ξ' (b + s' * i') k' →
    Ξ = Ξ' ∧ s = s' ∧ i = i' ∧ k = k'

def P5_grid : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ α c, ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)
```
-/

namespace MobilityMatters.Survey.Separation.Async

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-- The case distinction of the program: `X` if the case `A` applies, otherwise `Y`. -/
def Sel (A X Y : Prop) : Prop := (A ∧ X) ∨ (¬ A ∧ Y)

theorem sel_congr {A A' X X' Y Y' : Prop} (h : A ↔ A') (hx : X ↔ X') (hy : Y ↔ Y') :
    Sel A X Y ↔ Sel A' X' Y' := by
  unfold Sel; rw [h, hx, hy]

/-! ## Grid units

A robot is a point `(u, v)`: `u` is its abscissa and `v` its height in units of the spacing `α`,
with `u = 0` on the vertical line of symmetry and `v = 0` at the height of the observing robot. -/

/-- Coloured robots in grid units. -/
abbrev GridView (m : ℕ) := Finset ((ℝ × ℝ) × Fin m)

/-- The column of the last robot: `(n - 1) / 2`. -/
def half (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

/-- The bases of the leaders (p. 187): the middle for odd `n`, the two end columns for even `n`. -/
def Base (n : ℕ) (b : ℝ) : Prop := if Odd n then b = 0 else b = half n ∨ b = -half n

/-- A robot at abscissa `u` stands near the base `b`. -/
def Near (u b : ℝ) : Prop := |u - b| < 1 / 3

/-- A robot at abscissa `u` is a follower: it is near no base. -/
def Foll (n : ℕ) (u : ℝ) : Prop := ∀ b, Base n b → ¬ Near u b

/-- The leader with base `b` serves the abscissa `u`: all for odd `n`, its half for even `n`. -/
def Own (b u : ℝ) : Prop := 0 ≤ u * b

/-- The rank `1, …, κ` of a colour among the present colours. -/
def rk {m : ℕ} (K : Finset (Fin m)) (c : Fin m) : ℕ := (K.filter (· ≤ c)).card

/-- The row of the colour of rank `k`: at distance `k + 1/2` below `Ξ` (repair D5; `k` on p. 188). -/
def row (Ξ : ℝ) (k : ℕ) : ℝ := Ξ - (k + 1 / 2)

variable {m : ℕ}

/-- The robot is on the row of its colour. -/
def Right (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : Prop := q.1.2 = row Ξ (rk K q.2)

/-- The robot is on `Ξ` or on the row of its colour. -/
def Good (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : Prop := q.1.2 = Ξ ∨ Right K Ξ q

/-- The signal angle `((i - 1) κ + k) τ`, `τ = π / (n κ)`, `i = |u - b|` (p. 188). -/
def ang (n κ : ℕ) (b u : ℝ) (k : ℕ) : ℝ := ((|u - b| - 1) * κ + k) * (Real.pi / (n * κ))

/-- The signal point for the column `u` and the rank `k`, on the circle of radius `1/3` about the
base `(b, Ξ)`, below `Ξ` and on the side of `u` (p. 188). -/
def sig (n κ : ℕ) (b Ξ u : ℝ) (k : ℕ) : ℝ × ℝ :=
  (b + Real.sign (u - b) * (Real.cos (ang n κ b u k) / 3), Ξ - Real.sin (ang n κ b u k) / 3)

/-- The leader at `l`, with base `b`, stands exactly at the signal point that sends the follower at
`T` to the row of rank `k`, and all other followers it serves are good. -/
def Signals (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ)
    (T : ℝ × ℝ) (k : ℕ) : Prop :=
  l = sig n K.card b Ξ T.1 k ∧ 1 ≤ k ∧ k ≤ K.card ∧ Own b T.1 ∧ Foll n T.1 ∧
    ∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → q.1 ≠ T → Good K Ξ q

/-- A signal that has not been obeyed yet. -/
def ActiveAt (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  ∃ q ∈ Q, ∃ k, Signals n K Q b l Ξ q.1 k ∧ q.1.2 ≠ row Ξ k

/-! ### The final phase -/

/-- No follower of the same colour is closer to the base `b`. -/
def Closest (n : ℕ) (Q : GridView m) (q : (ℝ × ℝ) × Fin m) (b : ℝ) : Prop :=
  ∀ q' ∈ Q, Foll n q'.1.1 → q'.2 = q.2 → |q.1.1 - b| ≤ |q'.1.1 - b|

/-- The height of a robot above the row of its colour. -/
def off (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : ℝ := q.1.2 - row Ξ (rk K q.2)

/-- The robot `q` gives a last signal to the leader with base `b`: it is the closest of its colour,
and it is below its row in the leader's own half, above it in the other half (p. 188). -/
def Calls (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) (b : ℝ) :
    Prop :=
  Base n b ∧ Closest n Q q b ∧ ((off K Ξ q < 0 ∧ Own b q.1.1) ∨ (0 < off K Ξ q ∧ ¬ Own b q.1.1))

/-- All followers are on the rows of their colours, up to last signals of at most `1/4`, and the
callers of one leader have one colour. -/
def Pattern (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  (∃ q ∈ Q, Foll n q.1.1 ∧ Right K Ξ q) ∧
  (∀ q ∈ Q, Foll n q.1.1 → |off K Ξ q| ≤ 1 / 4 ∧ (off K Ξ q ≠ 0 → ∃ b, Calls n K Q Ξ q b)) ∧
  ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 →
    ∀ b, Calls n K Q Ξ q b → Calls n K Q Ξ q' b → q.2 = q'.2

/-- Every caller has the colour of the leader it calls, as far as that colour is in `Q`. -/
def Legit (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  ∀ q ∈ Q, Foll n q.1.1 → ∀ b, Calls n K Q Ξ q b → ∀ l ∈ Q, Near l.1.1 b → l.2 = q.2

/-- The reading `Ξ` of the final phase: the highest pattern, legitimate patterns first. -/
def Final (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) : Prop :=
  Pattern n K Q Ξ ∧
  (Legit n K Q Ξ ∨ ∀ Ξ', Pattern n K Q Ξ' → ¬ Legit n K Q Ξ') ∧
  ∀ Ξ', Pattern n K Q Ξ' → (Legit n K Q Ξ → Legit n K Q Ξ') → Ξ' ≤ Ξ

/-! ### The followers -/

/-- Rule G1 (paper): obey the signal of the own leader. -/
def Obey (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b ∧ ∃ Ξ k, Signals n K Q b l.1 Ξ (u, 0) k ∧ t = (u, row Ξ k)

/-- The leader with base `b` waits in its column for a last signal of the robot at `u` with colour
`c`, which is the closest one of this colour. -/
def Needs (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ u : ℝ) (c : Fin m) (b : ℝ) : Prop :=
  Base n b ∧ Closest n Q ((u, 0), c) b ∧ ∃ l ∈ Q, l.1.1 = b ∧ l.2 = c ∧ l.1.2 ≠ row Ξ (rk K c)

/-- Rule G2 (paper, LAST SIGNAL), when the robot at `u` takes `c` for its own colour. -/
def LastAs (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (c : Fin m) (Ξ : ℝ)
    (t : ℝ × ℝ) : Prop :=
  Final n K Q Ξ ∧
  (∀ b, Base n b → ∀ l ∈ Q, Near l.1.1 b → ∀ Ξ', ¬ ActiveAt n K Q b l.1 Ξ') ∧
  Sel (∃ b, Needs n K Q Ξ u c b ∧ Own b u) (t = (u, row Ξ (rk K c) - 1 / 4))
    (Sel (∃ b, Needs n K Q Ξ u c b) (t = (u, row Ξ (rk K c) + 1 / 4)) (t = (u, row Ξ (rk K c))))

/-- The move of a follower at `(u, 0)`. -/
def FollowerStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (∃ t', Obey n K Q u t') (Obey n K Q u t)
    (∃ c ∈ K, ∃ Ξ, LastAs n K (insert ((u, 0), c) Q) u c Ξ t)

/-! ### The leaders -/

/-- All followers served from the base `b` are good and the leader at `l` is at its base, or off its
column in the closed lower half disc of the signals. -/
def SideOK (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good K Ξ q) ∧
  l.2 ≤ Ξ ∧ |l.1 - b| ^ 2 + (l.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (l.1 = b → l.2 = Ξ)

/-- The other leader has an active signal, with the row `Ξ`. -/
def OtherActive (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Near l.1.1 b' ∧ ActiveAt n K Q b' l.1 Ξ

/-- Rule G4, the condition: the signalling phase is on, with the row `Ξ`. -/
def Service (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) : Prop :=
  SideOK n K Q b (u, 0) Ξ ∧
  Sel (∃ Ξ', OtherActive n K Q b Ξ') (OtherActive n K Q b Ξ)
    ((∀ b', Base n b' → b' ≠ b → ∀ l ∈ Q, Near l.1.1 b' → SideOK n K Q b' l.1 Ξ) ∧
      ∃ q ∈ Q, Foll n q.1.1 ∧ ¬ Right K Ξ q)

/-- A follower that the leader with base `b` still has to serve. -/
def Todo (n : ℕ) (K : Finset (Fin m)) (b Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : Prop :=
  Foll n q.1.1 ∧ Own b q.1.1 ∧ ¬ Right K Ξ q

/-- The signal point for the robot `q`. -/
def sigOf (n : ℕ) (K : Finset (Fin m)) (b Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : ℝ × ℝ :=
  sig n K.card b Ξ q.1.1 (rk K q.2)

/-- The leader at `(u, 0)` is on the ray from its base to the signal point for `q`. -/
def OnRay (n : ℕ) (K : Finset (Fin m)) (b u Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) : Prop :=
  ∃ s : ℝ, 0 < s ∧ u - b = s * ((sigOf n K b Ξ q).1 - b) ∧ 0 - Ξ = s * ((sigOf n K b Ξ q).2 - Ξ)

/-- `q` comes before `q'`: closer to the base, or as close and on the side `σ`. -/
def Before (σ b : ℝ) (q q' : (ℝ × ℝ) × Fin m) : Prop :=
  |q.1.1 - b| < |q'.1.1 - b| ∨ (|q.1.1 - b| = |q'.1.1 - b| ∧ σ * q'.1.1 ≤ σ * q.1.1)

/-- Rule G4, the move (paper, SIGNAL). -/
def SignalStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (u = b ∧ 0 = Ξ)
    (Sel (∃ q ∈ Q, Todo n K b Ξ q)
      (∃ q ∈ Q, Todo n K b Ξ q ∧ (∀ q' ∈ Q, Todo n K b Ξ q' → Before σ b q q') ∧
        t = sigOf n K b Ξ q)
      (t = (u, 0)))
    (Sel (∃ q ∈ Q, Todo n K b Ξ q ∧ OnRay n K b u Ξ q)
      (∃ q ∈ Q, Todo n K b Ξ q ∧ OnRay n K b u Ξ q ∧ t = sigOf n K b Ξ q)
      (t = (b, Ξ)))

/-- A complete last signal, `1/4`, for the leader with base `b`, from the row of rank `k`. -/
def Called (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) (k : ℕ) : Prop :=
  ∃ q ∈ Q, Foll n q.1.1 ∧ rk K q.2 = k ∧
    ((Own b q.1.1 ∧ off K Ξ q = -(1 / 4)) ∨ (¬ Own b q.1.1 ∧ off K Ξ q = 1 / 4))

/-- Rule G6 (paper, LAST SIGNAL, the leader). -/
def FinalStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (u ≠ b) (t = (b, 0))
    (Sel (∃ b', Base n b' ∧ b' ≠ b ∧ ∃ l ∈ Q, Near l.1.1 b' ∧ ∀ q ∈ Q, Foll n q.1.1 → q.2 ≠ l.2)
      (t = (b, Ξ))
      (Sel (∃! k, Called n K Q b Ξ k) (∃ k, Called n K Q b Ξ k ∧ t = (b, row Ξ k)) (t = (u, 0))))

/-- The height `v` is at least `1/2` below every follower. -/
def Down (n : ℕ) (Q : GridView m) (v : ℝ) : Prop := ∀ q ∈ Q, Foll n q.1.1 → v ≤ q.1.2 - 1 / 2

/-- The direction in which a leader breaks the grid: outwards for an end leader; for the median, which
is the robot of the line of symmetry, the side on which it is, and on the line its own right `σ`. -/
def outward (σ b u : ℝ) : ℝ :=
  if b = 0 then (if u = 0 then σ else Real.sign u) else Real.sign b

/-- Rule G7 (repair D3): only leaders break an invalid grid, after going below all followers. -/
def BreakStep (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (¬ Down n Q 0)
    (Sel (u ≠ b) (t = (b, 0))
      (∃ q ∈ Q, Foll n q.1.1 ∧ (∀ q' ∈ Q, Foll n q'.1.1 → q.1.2 ≤ q'.1.2) ∧ t = (b, q.1.2 - 1)))
    (Sel (∃ l ∈ Q, ¬ Foll n l.1.1 ∧ ¬ Down n Q l.1.2) (t = (u, 0))
      (t = (b + outward σ b u / 2, 0)))

/-- The move of a leader at `(u, 0)` with base `b`. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    Prop :=
  Sel (∃ Ξ, ActiveAt n K Q b (u, 0) Ξ) (t = (u, 0))
    (Sel (∃ Ξ, Service n K Q b u Ξ) (∃ Ξ, Service n K Q b u Ξ ∧ SignalStep σ n K Q b u Ξ t)
      (Sel (∃ Ξ, OtherActive n K Q b Ξ) (t = (u, 0))
        (Sel (∃ Ξ, Final n K Q Ξ) (∃ Ξ, Final n K Q Ξ ∧ FinalStep n K Q b u Ξ t)
          (BreakStep σ n Q b u t))))

/-- The move on a grid, in grid units, of the robot at `(u, 0)`. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Foll n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Near u b ∧ LeaderStep σ n K Q b u t)

/-! ## The rules in the plane -/

/-- What a robot sees: its own position and the coloured positions of the others. -/
abbrev Seen (m : ℕ) := Finset (P × Fin m)

/-- The positions of all robots. -/
def pos (own : P) (O : Seen m) : Finset P := insert own (O.image Prod.fst)

/-- The present colours: no robot is the only one of its colour, so all of them are in sight. -/
def pal (O : Seen m) : Finset (Fin m) := O.image Prod.snd

/-- All robots are on one horizontal line. -/
def AllRow (own : P) (O : Seen m) : Prop := ∀ q ∈ O, q.1 1 = own 1

/-- All robots are on one vertical line. -/
def AllCol (own : P) (O : Seen m) : Prop := ∀ q ∈ O, q.1 0 = own 0

/-- Two robots have one abscissa. -/
def Shared (own : P) (O : Seen m) : Prop :=
  ∃ p ∈ pos own O, ∃ q ∈ pos own O, p ≠ q ∧ p 0 = q 0

/-- Rule B (paper): go vertically to the upper side `L_u`. -/
def Rise (own : P) (O : Seen m) (t : P) : Prop :=
  t 0 = own 0 ∧ (∃ p ∈ pos own O, t 1 = p 1) ∧ ∀ p ∈ pos own O, p 1 ≤ t 1

/-- `q` is before `q'` as a neighbouring column: closer, or as close and on the side `σ`. -/
def Nearer (σ : ℝ) (own q q' : P) : Prop :=
  |q 0 - own 0| < |q' 0 - own 0| ∨
    (|q 0 - own 0| = |q' 0 - own 0| ∧ σ * (q' 0 - own 0) ≤ σ * (q 0 - own 0))

/-- Rule A: the lowest robot of a shared column moves horizontally by a fifth of the distance to the
nearest other column; with one column only, by the distance to the next robot. -/
def Spread (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((∃ q ∈ O, q.1 0 = own 0) ∧ ∀ q ∈ O, q.1 0 = own 0 → own 1 < q.1 1)
    (t 1 = own 1 ∧
      Sel (AllCol own O)
        (∃ q ∈ O, (∀ q' ∈ O, q.1 1 ≤ q'.1 1) ∧ t 0 - own 0 = σ * (q.1 1 - own 1))
        (∃ q ∈ O, q.1 0 ≠ own 0 ∧ (∀ q' ∈ O, q'.1 0 ≠ own 0 → Nearer σ own q.1 q'.1) ∧
          t 0 - own 0 = (q.1 0 - own 0) / 5))
    (t = own)

/-- The robot has colour `c`, for four robots of two colours: `c` is seen once. -/
def OwnColour (O : Seen m) (c : Fin m) : Prop :=
  ∃ q ∈ O, q.2 = c ∧ ∀ q' ∈ O, q'.2 = c → q'.1 = q.1

/-- The first present colour. -/
def First (K : Finset (Fin m)) (c : Fin m) : Prop := ∀ c' ∈ K, c ≤ c'

/-- Four robots of two colours: the first colour goes to its top row, the second one to the row that
is lower by the width of the configuration. -/
def Four (own : P) (O : Seen m) (t : P) : Prop :=
  t 0 = own 0 ∧ ∃ c, OwnColour O c ∧ ∃ r ∈ insert (own, c) O, First (pal O) r.2 ∧
    (∀ q ∈ insert (own, c) O, First (pal O) q.2 → q.1 1 ≤ r.1 1) ∧
    Sel (First (pal O) c) (t 1 = r.1 1)
      (∃ p ∈ pos own O, ∃ p' ∈ pos own O,
        (∀ z ∈ pos own O, ∀ z' ∈ pos own O, |z 0 - z' 0| ≤ |p 0 - p' 0|) ∧
          t 1 = r.1 1 - |p 0 - p' 0|)

/-- The abscissae are equidistant with spacing `α` about the line of symmetry `x = c`. -/
def Equi (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  0 < α ∧ ∀ i < n, ∃ p ∈ S, (p 0 - c) / α = i - half n

/-- The numbers of robots to the left and to the right of `x`. -/
def leftOf (S : Finset P) (x : ℝ) : ℕ := (S.filter fun p => p 0 < x).card

@[inherit_doc leftOf]
def rightOf (S : Finset P) (x : ℝ) : ℕ := (S.filter fun p => x < p 0).card

/-- `z` is the equidistant abscissa of the robot between the extreme robots `p` and `p'`: with `l`
robots on the left and `r` on the right, `(l + r) z = r x_p + l x_p'`. -/
def IsSpot (S : Finset P) (own p p' : P) (z : ℝ) : Prop :=
  ((leftOf S (own 0) : ℝ) + rightOf S (own 0)) * z =
    rightOf S (own 0) * p 0 + leftOf S (own 0) * p' 0

/-- Rule C (paper): go to the equidistant place unless a robot is on the way. -/
def Line (own : P) (O : Seen m) (t : P) : Prop :=
  t 1 = own 1 ∧ ∃ p ∈ pos own O, ∃ p' ∈ pos own O, (∀ z ∈ pos own O, p 0 ≤ z 0 ∧ z 0 ≤ p' 0) ∧
    ∃ z, IsSpot (pos own O) own p p' z ∧
      Sel (∃ q ∈ O, (q.1 0 - own 0) * (q.1 0 - z) ≤ 0) (t 0 = own 0) (t 0 = z)

/-- The abscissae form the grid of spacing `α` about the line of symmetry `x = c`: the followers are
on their columns and every leader is less than `α/3` from its base. -/
def IsGrid (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  0 < α ∧ ∀ i < n, ∃ p ∈ S, Sel (Base n (i - half n)) (Near ((p 0 - c) / α) (i - half n))
    ((p 0 - c) / α = i - half n)

/-- Grid units: spacing `α`, line of symmetry `x = c`, heights from `h`. -/
def unit (α c h : ℝ) (p : P) : ℝ × ℝ := ((p 0 - c) / α, (p 1 - h) / α)

/-- The other robots in grid units. -/
def unitView (α c h : ℝ) (O : Seen m) : GridView m := O.image (Prod.map (unit α c h) id)

/-- The move of a robot on a grid. -/
def OnGrid (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, IsGrid (O.card + 1) α c (pos own O) ∧
    GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O) (unit α c (own 1) own).1
      (unit α c (own 1) t)

/-- **The program**, as a relation between what a robot sees and its destination `t`; `σ = ±1` is the
direction of its own right on the common horizontal.  The order of the cases is repair D4. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, IsGrid (O.card + 1) α c (pos own O)) (OnGrid σ own O t)
              (Rise own O t))))))

/-- The destination: the one that the rules give, or the own position if they do not give exactly
one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P :=
  if h : ∃! t, Step σ own O t then h.choose else own

/-- **SEPARATELINES with corrections**, for `separation/async`.  In its own coordinates a robot has
its right in the positive direction. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

theorem worldDest_eq {σ : ℝ} {own : P} {O : Seen m} {t : P} (h : Step σ own O t)
    (hu : ∀ t', Step σ own O t' → t' = t) : worldDest σ own O = t := by
  have h' : ∃! t, Step σ own O t := ⟨t, h, hu⟩
  rw [worldDest, dite_eq_left h']
  exact hu _ h'.choose_spec.1

/-- Sanity: the relation gives a destination and a real move.  Robots of one colour that are on no
common line and have distinct abscissae go to the upper side `L_u`. -/
theorem worldDest_rise {σ : ℝ} {own t : P} {O : Seen m} (hK : (pal O).card ≤ 1)
    (hr : ¬ AllRow own O) (hc : ¬ AllCol own O) (hs : ¬ Shared own O) (ht : Rise own O t) :
    worldDest σ own O = t := by
  have key : ∀ z, Step σ own O z ↔ Rise own O z := fun z => by
    simp [Step, Sel, hK, hr, hc, hs]
  refine worldDest_eq ((key t).2 ht) fun t' h' => ?_
  obtain ⟨h0, ⟨p, hp, hp1⟩, hle⟩ := ht
  obtain ⟨h0', ⟨p', hp', hp1'⟩, hle'⟩ := (key t').1 h'
  have h1 : t' 1 = t 1 := le_antisymm (hp1' ▸ hle p' hp') (hp1 ▸ hle' p hp)
  ext i
  fin_cases i
  · exact h0'.trans h0.symm
  · exact h1

/-! ## P1, first part: the reflection in the line of symmetry, in grid units -/

/-- The reflection. -/
def mir (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

/-- The reflection of coloured robots. -/
def mirV (Q : GridView m) : GridView m := Q.image (Prod.map mir id)

theorem mir_mir (p : ℝ × ℝ) : mir (mir p) = p := by simp [mir]

theorem mir_inj {p q : ℝ × ℝ} : mir p = mir q ↔ p = q :=
  ⟨fun h => by rw [← mir_mir p, h, mir_mir], fun h => by rw [h]⟩

theorem all_mirV {Q : GridView m} {p : (ℝ × ℝ) × Fin m → Prop} :
    (∀ q ∈ mirV Q, p q) ↔ ∀ q ∈ Q, p (mir q.1, q.2) := by
  simp only [mirV, Finset.forall_mem_image, Prod.map, id]

theorem ex_mirV {Q : GridView m} {p : (ℝ × ℝ) × Fin m → Prop} :
    (∃ q ∈ mirV Q, p q) ↔ ∃ q ∈ Q, p (mir q.1, q.2) := by
  simp only [mirV, Finset.exists_mem_image, Prod.map, id]

theorem ex_neg {p : ℝ → Prop} : (∃ b, p b) ↔ ∃ b, p (-b) := neg_surjective.exists
theorem all_neg {p : ℝ → Prop} : (∀ b, p b) ↔ ∀ b, p (-b) := neg_surjective.forall

theorem base_neg (n : ℕ) (b : ℝ) : Base n (-b) ↔ Base n b := by
  unfold Base
  split_ifs
  · exact neg_eq_zero
  · rw [neg_inj, neg_eq_iff_eq_neg, or_comm]

theorem abs_neg_sub_neg' (u b : ℝ) : |(-u) - (-b)| = |u - b| := by
  rw [← abs_neg]; congr 1; ring

theorem near_neg (u b : ℝ) : Near (-u) (-b) ↔ Near u b := by
  unfold Near; rw [abs_neg_sub_neg']

theorem foll_neg (n : ℕ) (u : ℝ) : Foll n (-u) ↔ Foll n u := by
  unfold Foll; rw [all_neg]; simp only [base_neg, near_neg]

theorem own_neg (b u : ℝ) : Own (-b) (-u) ↔ Own b u := by unfold Own; rw [neg_mul_neg]

theorem right_mir (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    Right K Ξ (mir q.1, q.2) ↔ Right K Ξ q := Iff.rfl

theorem good_mir (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    Good K Ξ (mir q.1, q.2) ↔ Good K Ξ q := Iff.rfl

theorem off_mir (K : Finset (Fin m)) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    off K Ξ (mir q.1, q.2) = off K Ξ q := rfl

theorem ang_neg (n κ : ℕ) (b u : ℝ) (k : ℕ) : ang n κ (-b) (-u) k = ang n κ b u k := by
  unfold ang; rw [abs_neg_sub_neg']

theorem sig_neg (n κ : ℕ) (b Ξ u : ℝ) (k : ℕ) : sig n κ (-b) Ξ (-u) k = mir (sig n κ b Ξ u k) := by
  have h : -u - -b = -(u - b) := by ring
  unfold sig mir
  rw [ang_neg, h, Real.sign_neg]
  ext
  · simp; ring
  · simp

theorem signals_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ)
    (T : ℝ × ℝ) (k : ℕ) :
    Signals n K (mirV Q) (-b) (mir l) Ξ (mir T) k ↔ Signals n K Q b l Ξ T k := by
  unfold Signals
  rw [all_mirV]
  have e : (mir T).1 = -T.1 := rfl
  have e' : ∀ q : ℝ × ℝ, (mir q).1 = -q.1 := fun _ => rfl
  simp only [e', sig_neg, mir_inj, own_neg, foll_neg, good_mir, ne_eq]

theorem activeAt_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) :
    ActiveAt n K (mirV Q) (-b) (mir l) Ξ ↔ ActiveAt n K Q b l Ξ := by
  unfold ActiveAt
  rw [ex_mirV]
  simp only [signals_mir]
  rfl

theorem mir_fst (q : ℝ × ℝ) : (mir q).1 = -q.1 := rfl
theorem mir_snd (q : ℝ × ℝ) : (mir q).2 = q.2 := rfl

theorem closest_mir (n : ℕ) (Q : GridView m) (q : (ℝ × ℝ) × Fin m) (b : ℝ) :
    Closest n (mirV Q) (mir q.1, q.2) (-b) ↔ Closest n Q q b := by
  unfold Closest
  rw [all_mirV]
  simp only [mir_fst, foll_neg, abs_neg_sub_neg']

theorem calls_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) (q : (ℝ × ℝ) × Fin m)
    (b : ℝ) : Calls n K (mirV Q) Ξ (mir q.1, q.2) (-b) ↔ Calls n K Q Ξ q b := by
  unfold Calls
  simp only [closest_mir, off_mir, mir_fst, own_neg, base_neg]

theorem pattern_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    Pattern n K (mirV Q) Ξ ↔ Pattern n K Q Ξ := by
  unfold Pattern
  rw [ex_mirV, all_mirV, all_mirV]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [mir_fst, foll_neg, right_mir]
  · refine forall₂_congr fun q _ => ?_
    rw [ex_neg]
    simp only [mir_fst, foll_neg, off_mir, calls_mir]
  · refine forall₂_congr fun q _ => ?_
    rw [all_mirV]
    refine forall₂_congr fun q' _ => ?_
    rw [all_neg]
    simp only [mir_fst, foll_neg, calls_mir]

theorem legit_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    Legit n K (mirV Q) Ξ ↔ Legit n K Q Ξ := by
  unfold Legit
  rw [all_mirV]
  refine forall₂_congr fun q _ => ?_
  rw [all_neg]
  simp only [all_mirV, mir_fst, foll_neg, calls_mir, near_neg]

theorem final_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ : ℝ) :
    Final n K (mirV Q) Ξ ↔ Final n K Q Ξ := by
  unfold Final; simp only [pattern_mir, legit_mir]

theorem mk_neg (u v : ℝ) : ((-u, v) : ℝ × ℝ) = mir (u, v) := rfl

theorem obey_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    Obey n K (mirV Q) (-u) (mir t) ↔ Obey n K Q u t := by
  unfold Obey
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, near_neg, base_neg, mk_neg, signals_mir, mir_inj]

theorem insert_mirV (Q : GridView m) (u v : ℝ) (c : Fin m) :
    insert (((-u, v) : ℝ × ℝ), c) (mirV Q) = mirV (insert ((u, v), c) Q) := by
  unfold mirV; rw [Finset.image_insert]; rfl

theorem needs_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (Ξ u : ℝ) (c : Fin m) (b : ℝ) :
    Needs n K (mirV Q) Ξ (-u) c (-b) ↔ Needs n K Q Ξ u c b := by
  have h := closest_mir n Q ((u, 0), c) b
  unfold Needs
  rw [ex_mirV, base_neg, mk_neg, h]
  simp only [mir_fst, mir_snd, neg_inj]

theorem lastAs_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (c : Fin m) (Ξ : ℝ)
    (t : ℝ × ℝ) : LastAs n K (mirV Q) (-u) c Ξ (mir t) ↔ LastAs n K Q u c Ξ t := by
  unfold LastAs
  refine and_congr (final_mir ..) (and_congr ?_ (sel_congr ?_ ?_ (sel_congr ?_ ?_ ?_)))
  · rw [all_neg]
    simp only [all_mirV, mir_fst, base_neg, near_neg, activeAt_mir]
  · rw [ex_neg]; simp only [needs_mir, own_neg]
  · rw [mk_neg, mir_inj]
  · rw [ex_neg]; simp only [needs_mir]
  · rw [mk_neg, mir_inj]
  · rw [mk_neg, mir_inj]

theorem ex_mir {p : ℝ × ℝ → Prop} : (∃ t, p t) ↔ ∃ t, p (mir t) :=
  Function.Surjective.exists fun t => ⟨mir t, mir_mir t⟩

theorem followerStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    FollowerStep n K (mirV Q) (-u) (mir t) ↔ FollowerStep n K Q u t := by
  unfold FollowerStep
  refine sel_congr ?_ (obey_mir ..) ?_
  · rw [ex_mir]; simp only [obey_mir]
  · simp only [insert_mirV, lastAs_mir]

theorem sideOK_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b : ℝ) (l : ℝ × ℝ) (Ξ : ℝ) :
    SideOK n K (mirV Q) (-b) (mir l) Ξ ↔ SideOK n K Q b l Ξ := by
  unfold SideOK
  rw [all_mirV]
  simp only [mir_fst, mir_snd, foll_neg, own_neg, good_mir, abs_neg_sub_neg', neg_inj]

theorem otherActive_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) :
    OtherActive n K (mirV Q) (-b) Ξ ↔ OtherActive n K Q b Ξ := by
  unfold OtherActive
  rw [ex_neg]
  simp only [ex_mirV, mir_fst, base_neg, near_neg, activeAt_mir, ne_eq, neg_inj]

theorem service_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) :
    Service n K (mirV Q) (-b) (-u) Ξ ↔ Service n K Q b u Ξ := by
  unfold Service
  refine and_congr (by rw [mk_neg, sideOK_mir]) (sel_congr ?_ (otherActive_mir ..)
    (and_congr ?_ ?_))
  · simp only [otherActive_mir]
  · rw [all_neg]
    simp only [all_mirV, mir_fst, base_neg, near_neg, sideOK_mir, ne_eq, neg_inj]
  · rw [ex_mirV]; simp only [mir_fst, foll_neg, right_mir]

theorem todo_mir (n : ℕ) (K : Finset (Fin m)) (b Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    Todo n K (-b) Ξ (mir q.1, q.2) ↔ Todo n K b Ξ q := by
  unfold Todo; simp only [mir_fst, foll_neg, own_neg, right_mir]

theorem sigOf_mir (n : ℕ) (K : Finset (Fin m)) (b Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    sigOf n K (-b) Ξ (mir q.1, q.2) = mir (sigOf n K b Ξ q) := sig_neg ..

theorem onRay_mir (n : ℕ) (K : Finset (Fin m)) (b u Ξ : ℝ) (q : (ℝ × ℝ) × Fin m) :
    OnRay n K (-b) (-u) Ξ (mir q.1, q.2) ↔ OnRay n K b u Ξ q := by
  unfold OnRay
  rw [sigOf_mir]
  refine exists_congr fun s => and_congr_right fun _ => and_congr ?_ Iff.rfl
  rw [mir_fst]
  constructor <;> intro h <;> linarith

theorem before_mir (σ b : ℝ) (q q' : (ℝ × ℝ) × Fin m) :
    Before σ (-b) (mir q.1, q.2) (mir q'.1, q'.2) ↔ Before (-σ) b q q' := by
  unfold Before
  simp only [mir_fst, abs_neg_sub_neg', mul_neg, neg_mul]

theorem signalStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ)
    (t : ℝ × ℝ) :
    SignalStep σ n K (mirV Q) (-b) (-u) Ξ (mir t) ↔ SignalStep (-σ) n K Q b u Ξ t := by
  unfold SignalStep
  simp only [ex_mirV, all_mirV, todo_mir, before_mir, sigOf_mir, onRay_mir, mk_neg, mir_inj, neg_inj]

theorem called_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b Ξ : ℝ) (k : ℕ) :
    Called n K (mirV Q) (-b) Ξ k ↔ Called n K Q b Ξ k := by
  unfold Called
  rw [ex_mirV]
  simp only [mir_fst, foll_neg, own_neg, off_mir]

theorem finalStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u Ξ : ℝ) (t : ℝ × ℝ) :
    FinalStep n K (mirV Q) (-b) (-u) Ξ (mir t) ↔ FinalStep n K Q b u Ξ t := by
  unfold FinalStep
  refine sel_congr (by rw [ne_eq, neg_inj]) (by rw [mk_neg, mir_inj]) (sel_congr ?_ ?_ ?_)
  · rw [ex_neg]
    simp only [ex_mirV, all_mirV, mir_fst, base_neg, near_neg, foll_neg, ne_eq, neg_inj]
  · rw [mk_neg, mir_inj]
  · simp only [called_mir, mk_neg, mir_inj]

theorem down_mir (n : ℕ) (Q : GridView m) (v : ℝ) : Down n (mirV Q) v ↔ Down n Q v := by
  unfold Down; rw [all_mirV]; simp only [mir_fst, mir_snd, foll_neg]

theorem outward_neg (σ b u : ℝ) : outward σ (-b) (-u) = -outward (-σ) b u := by
  unfold outward
  simp only [neg_eq_zero, Real.sign_neg]
  split_ifs <;> simp

theorem breakStep_mir (σ : ℝ) (n : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    BreakStep σ n (mirV Q) (-b) (-u) (mir t) ↔ BreakStep (-σ) n Q b u t := by
  have h : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  unfold BreakStep
  rw [h]
  simp only [ex_mirV, all_mirV, down_mir, mir_fst, mir_snd, foll_neg, mk_neg, mir_inj, ne_eq,
    neg_inj]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ)
    (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  simp only [mk_neg, activeAt_mir, service_mir, signalStep_mir, otherActive_mir, final_mir,
    finalStep_mir, breakStep_mir, mir_inj]

/-- **P1 in grid units**: the rules commute with the reflection, which exchanges the two sides `σ`. -/
theorem gridStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    GridStep σ n K (mirV Q) (-u) (mir t) ↔ GridStep (-σ) n K Q u t := by
  unfold GridStep
  refine sel_congr (foll_neg ..) (followerStep_mir ..) ?_
  rw [ex_neg]
  simp only [base_neg, near_neg, leaderStep_mir]

/-! ## P1, second part: the changes of coordinates with a common vertical axis -/

/-- A change of coordinates that keeps the vertical axis: a translation by `(a, b)`, a scaling by
`s > 0`, and the reflection `x ↦ -x` if `ε = -1`. -/
structure AxisMap where
  /-- the map -/
  f : P → P
  /-- the orientation of the horizontal axis -/
  ε : ℝ
  /-- the scale -/
  s : ℝ
  /-- the horizontal translation -/
  a : ℝ
  /-- the vertical translation -/
  b : ℝ
  hε : ε = 1 ∨ ε = -1
  hs : 0 < s
  h0 : ∀ p, f p 0 = a + ε * s * p 0
  h1 : ∀ p, f p 1 = b + s * p 1

namespace AxisMap

variable (g : AxisMap)

theorem es_ne : g.ε * g.s ≠ 0 := by
  rcases g.hε with h | h <;> rw [h] <;> simp [g.hs.ne']

theorem ext_P {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem x_eq (p q : P) : g.f p 0 = g.f q 0 ↔ p 0 = q 0 := by
  rw [g.h0, g.h0, add_right_inj, mul_right_inj' g.es_ne]

theorem y_eq (p q : P) : g.f p 1 = g.f q 1 ↔ p 1 = q 1 := by
  rw [g.h1, g.h1, add_right_inj, mul_right_inj' g.hs.ne']

theorem y_le (p q : P) : g.f p 1 ≤ g.f q 1 ↔ p 1 ≤ q 1 := by
  rw [g.h1, g.h1, add_le_add_iff_left, mul_le_mul_iff_right₀ g.hs]

theorem y_lt (p q : P) : g.f p 1 < g.f q 1 ↔ p 1 < q 1 := by
  rw [g.h1, g.h1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ g.hs]

theorem inj : Function.Injective g.f := fun p q h =>
  ext_P ((g.x_eq p q).1 (by rw [h])) ((g.y_eq p q).1 (by rw [h]))

theorem surj : Function.Surjective g.f := fun q => by
  refine ⟨!₂[(q 0 - g.a) / (g.ε * g.s), (q 1 - g.b) / g.s], ext_P ?_ ?_⟩
  · rw [g.h0]
    show g.a + g.ε * g.s * ((q 0 - g.a) / (g.ε * g.s)) = q 0
    rw [mul_div_cancel₀ _ g.es_ne]; ring
  · rw [g.h1]
    show g.b + g.s * ((q 1 - g.b) / g.s) = q 1
    rw [mul_div_cancel₀ _ g.hs.ne']; ring

theorem x_sub (p q : P) : g.f p 0 - g.f q 0 = g.ε * g.s * (p 0 - q 0) := by
  rw [g.h0, g.h0]; ring

theorem y_sub (p q : P) : g.f p 1 - g.f q 1 = g.s * (p 1 - q 1) := by
  rw [g.h1, g.h1]; ring

theorem abs_es : |g.ε * g.s| = g.s := by
  rcases g.hε with h | h <;> rw [h] <;> simp [abs_of_pos g.hs]

theorem abs_x_sub (p q : P) : |g.f p 0 - g.f q 0| = g.s * |p 0 - q 0| := by
  rw [x_sub, abs_mul, abs_es]

/-- The view in the new coordinates. -/
def map (O : Seen m) : Seen m := O.image (Prod.map g.f id)

theorem all_map {O : Seen m} {p : P × Fin m → Prop} :
    (∀ q ∈ g.map O, p q) ↔ ∀ q ∈ O, p (g.f q.1, q.2) := by
  simp only [map, Finset.forall_mem_image, Prod.map, id]

theorem ex_map {O : Seen m} {p : P × Fin m → Prop} :
    (∃ q ∈ g.map O, p q) ↔ ∃ q ∈ O, p (g.f q.1, q.2) := by
  simp only [map, Finset.exists_mem_image, Prod.map, id]

theorem pos_map (own : P) (O : Seen m) : pos (g.f own) (g.map O) = (pos own O).image g.f := by
  unfold pos map
  rw [Finset.image_insert, Finset.image_image, Finset.image_image]
  rfl

theorem pal_map (O : Seen m) : pal (g.map O) = pal O := by
  unfold pal map
  rw [Finset.image_image]
  rfl

theorem card_map (O : Seen m) : (g.map O).card = O.card :=
  Finset.card_image_of_injective _ (g.inj.prodMap Function.injective_id)

theorem all_pos {own : P} {O : Seen m} {p : P → Prop} :
    (∀ q ∈ pos (g.f own) (g.map O), p q) ↔ ∀ q ∈ pos own O, p (g.f q) := by
  rw [pos_map, Finset.forall_mem_image]

theorem ex_pos {own : P} {O : Seen m} {p : P → Prop} :
    (∃ q ∈ pos (g.f own) (g.map O), p q) ↔ ∃ q ∈ pos own O, p (g.f q) := by
  rw [pos_map, Finset.exists_mem_image]

theorem allRow_map (own : P) (O : Seen m) : AllRow (g.f own) (g.map O) ↔ AllRow own O := by
  unfold AllRow; rw [all_map]; simp only [y_eq]

theorem allCol_map (own : P) (O : Seen m) : AllCol (g.f own) (g.map O) ↔ AllCol own O := by
  unfold AllCol; rw [all_map]; simp only [x_eq]

theorem shared_map (own : P) (O : Seen m) : Shared (g.f own) (g.map O) ↔ Shared own O := by
  unfold Shared; simp only [ex_pos, x_eq, ne_eq, g.inj.eq_iff]

theorem rise_map (own : P) (O : Seen m) (t : P) :
    Rise (g.f own) (g.map O) (g.f t) ↔ Rise own O t := by
  unfold Rise; simp only [ex_pos, all_pos, x_eq, y_eq, y_le]

theorem nearer_map (σ : ℝ) (own q q' : P) :
    Nearer σ (g.f own) (g.f q) (g.f q') ↔ Nearer (σ * g.ε) own q q' := by
  unfold Nearer
  rw [abs_x_sub, abs_x_sub, x_sub, x_sub, mul_lt_mul_iff_right₀ g.hs, mul_right_inj' g.hs.ne']
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  have e : ∀ z : ℝ, σ * (g.ε * g.s * z) = g.s * (σ * g.ε * z) := fun z => by ring
  rw [e, e, mul_le_mul_iff_right₀ g.hs]

theorem spread_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    Spread σ (g.f own) (g.map O) (g.f t) ↔ Spread (σ * g.ε) own O t := by
  unfold Spread
  refine sel_congr ?_ (and_congr (y_eq ..) (sel_congr (allCol_map ..) ?_ ?_)) g.inj.eq_iff
  · simp only [ex_map, all_map, x_eq, y_lt]
  · simp only [ex_map, all_map, y_le, x_sub, y_sub]
    refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hh : g.ε * g.ε = 1 := by rcases g.hε with h | h <;> rw [h] <;> norm_num
    constructor <;> intro h
    · apply mul_left_cancel₀ g.es_ne
      rw [h]
      linear_combination (-(σ * g.s * (q.1 1 - own 1))) * hh
    · rw [h]
      linear_combination (σ * g.s * (q.1 1 - own 1)) * hh
  · simp only [ex_map, all_map, x_eq, ne_eq, nearer_map, x_sub]
    refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    rw [mul_div_assoc, mul_right_inj' g.es_ne]

theorem ownColour_map (O : Seen m) (c : Fin m) : OwnColour (g.map O) c ↔ OwnColour O c := by
  unfold OwnColour; simp only [ex_map, all_map, g.inj.eq_iff]

theorem insert_map (own : P) (c : Fin m) (O : Seen m) :
    insert (g.f own, c) (g.map O) = g.map (insert (own, c) O) := by
  unfold map; rw [Finset.image_insert]; rfl

theorem four_map (own : P) (O : Seen m) (t : P) :
    Four (g.f own) (g.map O) (g.f t) ↔ Four own O t := by
  unfold Four
  simp only [insert_map, ex_map, all_map, ownColour_map, pal_map, ex_pos, all_pos, x_eq, y_eq, y_le,
    abs_x_sub, mul_le_mul_iff_right₀ g.hs]
  have e : ∀ (r : P) (z : ℝ), g.f t 1 = g.f r 1 - g.s * z ↔ t 1 = r 1 - z := fun r z => by
    rw [g.h1, g.h1]
    constructor <;> intro h
    · apply mul_left_cancel₀ g.hs.ne'; linarith
    · rw [h]; ring
  simp only [e]

/-- The new abscissa of the line of symmetry. -/
theorem ex_line {p : ℝ → Prop} : (∃ c, p c) ↔ ∃ c, p (g.a + g.ε * g.s * c) := by
  refine Function.Surjective.exists fun c => ⟨(c - g.a) / (g.ε * g.s), ?_⟩
  show g.a + g.ε * g.s * ((c - g.a) / (g.ε * g.s)) = c
  rw [mul_div_cancel₀ _ g.es_ne]; ring

theorem ex_spacing {p : ℝ → Prop} : (∃ α, p α) ↔ ∃ α, p (g.s * α) :=
  Function.Surjective.exists fun α => ⟨α / g.s, mul_div_cancel₀ _ g.hs.ne'⟩

theorem x_unit (α c : ℝ) (p : P) :
    (g.f p 0 - (g.a + g.ε * g.s * c)) / (g.s * α) = g.ε * ((p 0 - c) / α) := by
  rw [g.h0, show g.a + g.ε * g.s * p 0 - (g.a + g.ε * g.s * c) = g.s * (g.ε * (p 0 - c)) by ring,
    mul_div_mul_left _ _ g.hs.ne', mul_div_assoc]

theorem y_unit (α : ℝ) (p q : P) :
    (g.f p 1 - g.f q 1) / (g.s * α) = (p 1 - q 1) / α := by
  rw [y_sub, mul_div_mul_left _ _ g.hs.ne']

/-- The columns of a reflected grid are counted from the other end. -/
theorem all_column (n : ℕ) {p : ℝ → Prop} :
    (∀ i < n, p (-((i : ℝ) - half n))) ↔ ∀ i < n, p ((i : ℝ) - half n) := by
  have key : ∀ q : ℝ → Prop, (∀ i < n, q ((i : ℝ) - half n)) → ∀ i < n, q (-((i : ℝ) - half n)) := by
    intro q h i hi
    have h' := h (n - 1 - i) (by omega)
    have e : (((n - 1 - i : ℕ) : ℝ)) - half n = -((i : ℝ) - half n) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      unfold half; push_cast; ring
    rwa [e] at h'
  refine ⟨fun h => ?_, key p⟩
  have := key (fun z => p (-z)) h
  simpa only [neg_neg] using this

theorem equi_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    Equi n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔ Equi n α c (pos own O) := by
  unfold Equi
  rw [mul_pos_iff_of_pos_left g.hs]
  refine and_congr Iff.rfl ?_
  simp only [ex_pos, x_unit]
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [← all_column (p := fun d => ∃ q ∈ pos own O, (q 0 - c) / α = d)]
    simp only [neg_mul, one_mul, neg_eq_iff_eq_neg]

theorem isGrid_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    IsGrid n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔
      IsGrid n α c (pos own O) := by
  unfold IsGrid
  rw [mul_pos_iff_of_pos_left g.hs]
  refine and_congr Iff.rfl ?_
  simp only [ex_pos, x_unit]
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [← all_column (p := fun d => ∃ q ∈ pos own O, Sel (Base n d) (Near ((q 0 - c) / α) d)
      ((q 0 - c) / α = d))]
    refine forall₂_congr fun i _ => exists_congr fun q => and_congr_right fun _ => ?_
    refine sel_congr (base_neg ..).symm ?_ ?_
    · rw [← near_neg]; simp only [neg_mul, one_mul, neg_neg]
    · simp only [neg_mul, one_mul, neg_eq_iff_eq_neg]

theorem leftOf_map (hp : g.ε = 1) (own o : P) (O : Seen m) :
    leftOf (pos (g.f own) (g.map O)) (g.f o 0) = leftOf (pos own O) (o 0) := by
  unfold leftOf
  rw [pos_map, Finset.filter_image, Finset.card_image_of_injective _ g.inj]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [g.h0, g.h0, hp, one_mul, add_lt_add_iff_left, mul_lt_mul_iff_right₀ g.hs]

theorem rightOf_map (hp : g.ε = 1) (own o : P) (O : Seen m) :
    rightOf (pos (g.f own) (g.map O)) (g.f o 0) = rightOf (pos own O) (o 0) := by
  unfold rightOf
  rw [pos_map, Finset.filter_image, Finset.card_image_of_injective _ g.inj]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [g.h0, g.h0, hp, one_mul, add_lt_add_iff_left, mul_lt_mul_iff_right₀ g.hs]

theorem leftOf_mir (hp : g.ε = -1) (own o : P) (O : Seen m) :
    leftOf (pos (g.f own) (g.map O)) (g.f o 0) = rightOf (pos own O) (o 0) := by
  unfold leftOf rightOf
  rw [pos_map, Finset.filter_image, Finset.card_image_of_injective _ g.inj]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  have := g.hs
  rw [g.h0, g.h0, hp]
  constructor <;> intro h <;> nlinarith

theorem rightOf_mir (hp : g.ε = -1) (own o : P) (O : Seen m) :
    rightOf (pos (g.f own) (g.map O)) (g.f o 0) = leftOf (pos own O) (o 0) := by
  unfold leftOf rightOf
  rw [pos_map, Finset.filter_image, Finset.card_image_of_injective _ g.inj]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  have := g.hs
  rw [g.h0, g.h0, hp]
  constructor <;> intro h <;> nlinarith

theorem line_map (own : P) (O : Seen m) (t : P) :
    Line (g.f own) (g.map O) (g.f t) ↔ Line own O t := by
  have hs := g.hs
  have hsel : ∀ z, Sel (∃ q ∈ g.map O, (q.1 0 - g.f own 0) * (q.1 0 - (g.a + g.ε * g.s * z)) ≤ 0)
      (g.f t 0 = g.f own 0) (g.f t 0 = g.a + g.ε * g.s * z) ↔
      Sel (∃ q ∈ O, (q.1 0 - own 0) * (q.1 0 - z) ≤ 0) (t 0 = own 0) (t 0 = z) := by
    intro z
    refine sel_congr ?_ (x_eq ..) ?_
    · rw [ex_map]
      refine exists_congr fun q => and_congr_right fun _ => ?_
      have e : (g.f q.1 0 - g.f own 0) * (g.f q.1 0 - (g.a + g.ε * g.s * z)) =
          (g.s * g.s) * ((q.1 0 - own 0) * (q.1 0 - z)) := by
        have hh : g.ε * g.ε = 1 := by rcases g.hε with h | h <;> rw [h] <;> norm_num
        rw [g.h0, g.h0]
        linear_combination (g.s * g.s * ((q.1 0 - own 0) * (q.1 0 - z))) * hh
      show (g.f q.1 0 - g.f own 0) * (g.f q.1 0 - (g.a + g.ε * g.s * z)) ≤ 0 ↔ _
      rw [e]
      exact mul_nonpos_iff_pos_imp_nonpos.trans
        ⟨fun h => h.1 (by positivity), fun h => ⟨fun _ => h, fun _ => by positivity⟩⟩
    · rw [g.h0, add_right_inj, mul_right_inj' g.es_ne]
  unfold Line
  refine and_congr (y_eq ..) ?_
  simp only [ex_pos, all_pos]
  rcases g.hε with h | h
  · refine exists_congr fun p => and_congr_right fun _ => exists_congr fun p' =>
      and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun z _ => ?_
      rw [g.h0, g.h0, g.h0, h, one_mul, add_le_add_iff_left, add_le_add_iff_left,
        mul_le_mul_iff_right₀ hs, mul_le_mul_iff_right₀ hs]
    · rw [g.ex_line]
      refine exists_congr fun z => and_congr ?_ (hsel z)
      unfold IsSpot
      rw [g.leftOf_map h, g.rightOf_map h, g.h0, g.h0]
      constructor <;> intro e
      · apply mul_left_cancel₀ g.es_ne; linear_combination e
      · linear_combination (g.ε * g.s) * e
  · have swap : ∀ {X : P → P → Prop}, (∃ p ∈ pos own O, ∃ p' ∈ pos own O, X p p') ↔
        ∃ p ∈ pos own O, ∃ p' ∈ pos own O, X p' p := fun {X} =>
      ⟨fun ⟨p, hp, p', hp', x⟩ => ⟨p', hp', p, hp, x⟩, fun ⟨p, hp, p', hp', x⟩ => ⟨p', hp', p, hp, x⟩⟩
    rw [swap]
    refine exists_congr fun p => and_congr_right fun _ => exists_congr fun p' =>
      and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun z _ => ?_
      rw [g.h0, g.h0, g.h0, h]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    · rw [g.ex_line]
      refine exists_congr fun z => and_congr ?_ (hsel z)
      unfold IsSpot
      rw [g.leftOf_mir h, g.rightOf_mir h, g.h0, g.h0]
      constructor <;> intro e
      · apply mul_left_cancel₀ g.es_ne; linear_combination e
      · linear_combination (g.ε * g.s) * e

theorem onGrid_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    OnGrid σ (g.f own) (g.map O) (g.f t) ↔ OnGrid (σ * g.ε) own O t := by
  unfold OnGrid
  rw [card_map, pal_map, g.ex_spacing]
  refine exists_congr fun α => ?_
  rw [g.ex_line]
  refine exists_congr fun c => and_congr (isGrid_map ..) ?_
  have hu : ∀ p, unit (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
      (g.ε * (unit α c (own 1) p).1, (unit α c (own 1) p).2) := fun p =>
    Prod.ext (g.x_unit α c p) (g.y_unit α p own)
  have hv : unitView (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
      (unitView α c (own 1) O).image
        (Prod.map (fun p : ℝ × ℝ => (g.ε * p.1, p.2)) id) := by
    unfold unitView map
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun q _ => ?_
    exact Prod.ext (hu q.1) rfl
  rw [hu, hu, hv]
  rcases g.hε with h | h
  · simp only [h, one_mul, mul_one]
    have : (Prod.map (fun p : ℝ × ℝ => (p.1, p.2)) id : (ℝ × ℝ) × Fin m → _) = id := rfl
    rw [this, Finset.image_id]
  · have e : (fun p : ℝ × ℝ => (g.ε * p.1, p.2)) = mir := by
      funext p; rw [h, neg_one_mul]; rfl
    rw [e]
    simp only [h, neg_one_mul, mul_neg_one]
    exact gridStep_mir ..

/-- **P1, the relation**: the rules commute with every change of coordinates that keeps the vertical
axis; a reflection only exchanges the preferred sides `σ`. -/
theorem step_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    Step σ (g.f own) (g.map O) (g.f t) ↔ Step (σ * g.ε) own O t := by
  unfold Step
  rw [card_map, pal_map]
  refine sel_congr (and_congr Iff.rfl (or_congr (allRow_map ..) (allCol_map ..))) g.inj.eq_iff
    (sel_congr (shared_map ..) (spread_map ..) (sel_congr Iff.rfl (rise_map ..)
      (sel_congr Iff.rfl (four_map ..) (sel_congr (and_congr (allRow_map ..) (not_congr ?_))
        (line_map ..) (sel_congr ?_ (onGrid_map ..) (rise_map ..))))))
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => equi_map ..
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => isGrid_map ..

theorem worldDest_map (σ : ℝ) (own : P) (O : Seen m) :
    worldDest σ (g.f own) (g.map O) = g.f (worldDest (σ * g.ε) own O) := by
  by_cases h : ∃! t, Step (σ * g.ε) own O t
  · obtain ⟨t, ht, hu⟩ := h
    rw [worldDest_eq ht hu]
    refine worldDest_eq ((g.step_map ..).2 ht) fun t' ht' => ?_
    obtain ⟨z, rfl⟩ := g.surj t'
    rw [hu z ((g.step_map ..).1 ht')]
  · have h' : ¬ ∃! t, Step σ (g.f own) (g.map O) t := by
      rintro ⟨t', ht', hu⟩
      obtain ⟨z, rfl⟩ := g.surj t'
      exact h ⟨z, (g.step_map ..).1 ht', fun y hy => g.inj (hu _ ((g.step_map ..).2 hy))⟩
    rw [worldDest, worldDest, dite_eq_right h, dite_eq_right h']

/-- The local coordinates of a frame of the axes. -/
def ofFrame (F : Frame) (hF : F.similarity ∈ Common.Plane.oneAxisFrames) : AxisMap := by
  have h := mem_oneAxisFrames_similarity.1 hF
  have ho : ∀ i j, (F.R.transpose * F.R) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    rw [F.orthogonal]
  have h10 : F.R 1 0 = 0 := by
    have := ho 0 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2] using this
  have h00 : F.R 0 0 = 1 ∨ F.R 0 0 = -1 := by
    have := ho 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h10,
      Matrix.one_apply_eq] at this
    exact mul_self_eq_one_iff.1 (by linarith)
  exact
    { f := F.toLocal, ε := F.R 0 0, s := F.scale
      a := -(F.R 0 0 * F.scale * F.origin 0), b := -(F.scale * F.origin 1)
      hε := h00, hs := F.scale_pos
      h0 := fun p => by
        simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1]; ring
      h1 := fun p => by
        simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h.2]; ring }

end AxisMap

/-- **P1 for one frame**: the destination that the program computes in a one-axis frame `F` is, in the
plane, `worldDest` of the true positions; only the robot's own right, `F.R 0 0 = ±1`, is left of
the frame. -/
theorem program_frame (F : Frame) (hF : F.similarity ∈ Common.Plane.oneAxisFrames) (own : P)
    (O : Seen m) :
    F.toGlobal (worldDest 1 (F.toLocal own) (O.image (Prod.map F.toLocal id))) =
      worldDest (F.R 0 0) own O := by
  exact MobilityMatters.Survey.Separation.Shared.program_frame_of_map worldDest F own O
    ((AxisMap.ofFrame F hF).worldDest_map (m := m) 1 own O)

/-- The coloured positions of the other robots. -/
def othersOf {n : ℕ} (cfg : Fin n → P × Fin m) (i : Fin n) : Seen m :=
  (Finset.univ.filter (· ≠ i)).image cfg

/-- **P1 in the model** `modelAt δ`: under every frame of the axes, the computed destination of
robot `i` is `worldDest` of the configuration of its *Look*. -/
theorem program_look (δ : ℝ) {n : ℕ} (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n)
    (hF : FramesOk (framesValue (axesAt δ).frames) adv) :
    (adv.frames i).toGlobal (program.dest m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i))) =
      worldDest ((adv.frames i).R 0 0) (cfg i).1 (othersOf cfg i) := by
  exact MobilityMatters.Survey.Separation.Shared.program_look_of_dest worldDest δ adv cfg i
    (othersOf cfg i) rfl
    (program_frame (adv.frames i) (hF i) (cfg i).1 (othersOf cfg i))

/-! ## Repair D5: why the rows are at half-integer distances -/

/-- With rows at `Ξ - k` (p. 188), a robot on row `2 k` of a reading `Ξ + k` is on row `k` of `Ξ`, and
the robots on `Ξ` are on row `k` of `Ξ + k`: the two readings agree on all these robots. -/
theorem printed_rows_ambiguous (Ξ : ℝ) (k : ℕ) :
    Ξ = (Ξ + k) - k ∧ Ξ - k = (Ξ + k) - ((2 * k : ℕ) : ℝ) := by
  constructor <;> push_cast <;> ring

/-- With rows at `Ξ - (k + 1/2)`: if `Ξ` is a row of the reading `Ξ'`, then no row of `Ξ` is within
`1/4` of a row of `Ξ'`. -/
theorem rows_not_confused {Ξ Ξ' : ℝ} {j : ℕ} (h : Ξ = row Ξ' j) (k k' : ℕ) :
    1 / 4 < |row Ξ k - row Ξ' k'| := by
  have e : row Ξ k - row Ξ' k' = ((k' : ℤ) - j - k - 1 : ℤ) + 1 / 2 := by
    rw [h]; unfold row; push_cast; ring
  rw [e]
  rcases le_or_gt 0 ((k' : ℤ) - j - k - 1) with hz | hz
  · have : (0 : ℝ) ≤ ((k' : ℤ) - j - k - 1 : ℤ) := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (((k' : ℤ) - j - k - 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz
    rw [abs_of_neg (by linarith)]; linarith

end

end MobilityMatters.Survey.Separation.Async
