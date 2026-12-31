module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoSight

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: rule, invariants, obligations, assembly
Hub task 6931 (split parent).  **The rule is our own repaired program, not the printed Algorithm 3**;
no survey row is booked here.  It replaces [Bose2020Fat] Algorithm 3 and Thm 6 for `PhaseTwoTwo`.

*Idea.*  The paper compares whole batches; here **symmetric pairs** are peeled off.  Two robots, the
*eyes*, are mirror images in the axis `L` and alone in their column, so each knows `L` from the other
and sees the whole next column (`sees_facing`).  If a robot of that column is on `L`, it is chosen.
If the column is not symmetric, the eye on the side of its outermost unmatched robot is chosen.  If it
is symmetric, its two ends walk left to distance `pairGap = 2 + 2/n` from the eyes and become the next
eyes.  If everybody were paired off, the start would be mirror paired.  The `n + 3` of Phase 1 leaves
room for all pairs.

*Lights.*  An eye is `terminal` (first pair) or `ready`; its verdict is `symmetry` (somebody is on
`L`), `failed` (symmetric) or `switchOff` (it is chosen itself).  Two `failed` eyes make both ends of
the next column `ready`; then the eyes turn `move`, and then the ends walk.  The chosen robot
is `switchOff`: it waits until `ready` and `symmetry` have turned `move`, climbs past everybody by
`4`, goes left column by column, and each time waits until everybody in sight on its right is `off`.
A `move` robot turns `off` only when the chosen robot is strictly to its left; so an `off` robot
always has somebody on its left and never starts Phase 1 again.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2020Fat Algorithm 3 p.7 (replaced) | `pairGap`, `phaseTwoRule` and the rules above it | DEFINED (our own rule) |
| proof of Bose2020Fat Thm 6 pp.14-15 (replaced) | `Round`, `Round.EyeInv`, `Round.WalkInv`, `SwitchInv` | DEFINED (our invariants) |
| what a *Look* gives in these states | `Round.table`, `EyeLook`, `WalkLook`, `SwitchLook` | STATED ONLY (obligations) |
| one event keeps the invariants | `EyeStep`, `WalkStep`, `SwitchStep` | STATED ONLY (obligations) |
| no invariant lasts for ever | `EyeProgress`, `WalkProgress`, `SwitchProgress` | STATED ONLY (obligations) |
| one event changes one robot | `event_cases` | PROVED (hypothesis: `Fresh g`) |
| sight | `sees_near_group`, `sees_neighbour` | PROVED (hypotheses in the statements: `FatConfig`; position of the other robots) |
| reading a view | `mem_viewTwo`, `look_phaseTwo`, `look_quiet` | PROVED (hypotheses: `FatConfig`, nobody `leader` or `done`; `look_quiet` also a unit frame, light `off`, somebody on the left, no Phase 2 colour in sight, no `interior` in the column) |
| moves | `swept_of_one`, `stop_gain` | PROVED |
| the first round | `exists_eyeInv_of_boundary` | PROVED (hypotheses: `TwoBoundary`, `Fresh`) |
| the next round | `Round.Walk.next` | PROVED (hypotheses: `Walk`, both ends arrived, `F.card = n`) |
| not everybody is paired off | `Round.Geo.exists_out` | PROVED (from `Geo`, which holds `¬ MirrorPaired`) |
| Bose2020Fat Thm 6 for our program | `phaseTwoTwo_of` | PROVED (CONDITIONAL: `PhaseTwoFacts`, the six step and progress obligations) |

**Tests** (evidence, not proof; `ownscratch/lane3/t6931`): ASYNC runs of this rule from states of
`TwoBoundary`, exhaustive for sampled starts with 3 to 7 robots and random for 3 to 9 robots; the
three invariants are kept by all successors of random states that satisfy them, and the three *Look* tables hold in those states, for 3 to 9 robots.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## The rule -/

/-- The distance `C = 2 + 2 / n` between two consecutive columns of pairs that were already compared
(the paper's `1 + 1/n` units). -/
def pairGap (F : Multiset P) : ℝ := 2 + 2 / (F.card : ℝ)

/-- The robots in sight in the own column. -/
def ownCol {n : ℕ} (v : FView n) : Finset (P × Fin 10) := (lights v).filter fun q => q.1 1 = v.own 1

/-- The nearest column in sight on the left. -/
def leftCol {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  (leftOf v).filter fun q => ∀ r ∈ leftOf v, r.1 1 ≤ q.1 1

/-- The nearest column in sight on the right. -/
def rightCol {n : ℕ} (v : FView n) : Finset (P × Fin 10) :=
  (rightOf v).filter fun q => ∀ r ∈ rightOf v, q.1 1 ≤ r.1 1

/-- The robot does not move and shows the light `c`. -/
def showing {n : ℕ} (v : FView n) (c : Fin 10) : Fin 10 × P := (c, v.own)

/-- `q` has no mirror image in the right column (`s` is twice the height of the axis). -/
def Lonely {n : ℕ} (v : FView n) (s : ℝ) (q : P × Fin 10) : Prop :=
  q ∈ rightCol v ∧ ∀ r ∈ rightCol v, q.1 0 + r.1 0 ≠ s

/-- What an eye with mate at height `s - v.own 0` decides about the right column: `symmetry` if a
robot of it is on the axis, `failed` if it is symmetric, `switchOff` if its outermost lonely robot
is on the own side, else `ready`. -/
def verdict {n : ℕ} (v : FView n) (s : ℝ) : Fin 10 :=
  if ∃ q ∈ rightCol v, 2 * q.1 0 = s then symmetry
  else if ∀ q, ¬ Lonely v s q then failed
  else if ∃ q, Lonely v s q ∧ 0 < (2 * v.own 0 - s) * (2 * q.1 0 - s) ∧
      ∀ r, Lonely v s r → |2 * r.1 0 - s| ≤ |2 * q.1 0 - s| then switchOff
  else ready

/-- The mate `b` of an eye that may decide. -/
def EyeMate {n : ℕ} (v : FView n) (b : P × Fin 10) : Prop :=
  ownCol v = {b} ∧ (b.2 = ready ∨ b.2 = symmetry ∨ b.2 = failed) ∧ (rightCol v).Nonempty ∧
    ∀ q ∈ rightCol v, q.2 = off

/-- A `ready` robot at its place: decide if it is an eye, else wait. -/
def eyeRule {n : ℕ} (v : FView n) : Fin 10 × P :=
  if h : ∃ b, EyeMate v b then showing v (verdict v (v.own 0 + h.choose.1 0)) else showing v ready

/-- A `ready` robot: wait for both eyes on the left to be `move`, go to distance `pairGap` from
them, then decide. -/
def readyRule (F : Multiset P) {n : ℕ} (v : FView n) : Fin 10 × P :=
  if (leftOf v).Nonempty then
    if ∃ q ∈ leftOf v, q.2 = failed then showing v ready
    else if h : ((leftOf v).filter fun q => q.2 = move).Nonempty then
      let x := ((leftOf v).filter fun q => q.2 = move).sup' h (fun q => q.1 1) + pairGap F
      if x < v.own 1 then (ready, pt2 (v.own 0) x) else eyeRule v
    else showing v ready
  else eyeRule v

/-- An `off` robot: an end of its column turns `ready` when the left column is two `failed` robots;
a robot at mid-height of two `symmetry` robots turns `switchOff`. -/
def offRule {n : ℕ} (v : FView n) : Fin 10 × P :=
  if (leftCol v).card = 2 ∧ (∀ q ∈ leftCol v, q.2 = failed) ∧
      ((∀ q ∈ ownCol v, q.1 0 < v.own 0) ∨ ∀ q ∈ ownCol v, v.own 0 < q.1 0) then showing v ready
  else if (leftCol v).card = 2 ∧ (∀ q ∈ leftCol v, q.2 = symmetry) ∧
      (∀ q ∈ leftCol v, ∀ r ∈ leftCol v, q ≠ r → q.1 0 + r.1 0 = 2 * v.own 0) then
    showing v switchOff
  else showing v off

/-- A `failed` eye turns `move` when both ends of the right column are `ready`. -/
def failedRule {n : ℕ} (v : FView n) : Fin 10 × P :=
  if (rightCol v).Nonempty ∧ ∀ q ∈ rightCol v,
      ((∀ r ∈ rightCol v, r.1 0 ≤ q.1 0) ∨ ∀ r ∈ rightCol v, q.1 0 ≤ r.1 0) → q.2 = ready then
    showing v move
  else showing v failed

/-- The `switchOff` robot leaves downwards: away from its mate, or from the middle of the left
column. -/
def GoesDown {n : ℕ} (v : FView n) : Prop :=
  ((ownCol v).Nonempty ∧ ∀ q ∈ ownCol v, v.own 0 < q.1 0) ∨
    (ownCol v = ∅ ∧ ∃ q ∈ leftCol v, ∃ r ∈ leftCol v, q ≠ r ∧ 2 * v.own 0 ≤ q.1 0 + r.1 0)

/-- The `switchOff` robot: wait for `symmetry` and `ready` to vanish; leave to distance `pairGap`
from the left column; climb past everybody by `4`; then go left column by column, each time waiting
until everybody in sight strictly on the right is `off`; at last turn `leader`. -/
def switchRule (F : Multiset P) {n : ℕ} (v : FView n) : Fin 10 × P :=
  if sees v symmetry ∨ sees v ready then showing v switchOff
  else if leaderReady v then
    if ∃ q ∈ rightOf v, q.2 ≠ off then showing v switchOff
    else if h : (leftOf v).Nonempty then
      (switchOff, pt2 (v.own 0) ((leftOf v).sup' h (fun q => q.1 1)))
    else if minX v ≤ v.own 1 + 2 then (switchOff, pt2 (v.own 0) (minX v - 3))
    else showing v leader
  else if ∃ q ∈ leftCol v, q.1 1 + pairGap F < v.own 1 then
    (switchOff, pt2 (v.own 0) (v.own 1 - (gapLeft v - pairGap F)))
  else if GoesDown v then (switchOff, pt2 (min (bottomY v - 4) (v.own 0 - 1)) (v.own 1))
  else (switchOff, pt2 (max (topY v + 4) (v.own 0 + 1)) (v.own 1))
where
  /-- The distance to the nearest column in sight on the left. -/
  gapLeft {n : ℕ} (v : FView n) : ℝ :=
    if h : (leftOf v).Nonempty then v.own 1 - (leftOf v).sup' h (fun q => q.1 1) else 0

/-- **Our Phase 2 rule** (a replacement of [Bose2020Fat] Algorithm 3, p. 7; not the printed one). -/
def phaseTwoRule : PatternRule := fun F v =>
  if light v = terminal then showing v ready
  else if light v = interior then showing v off
  else if light v = switchOff then switchRule F v
  else if light v = move then
    if ∃ q ∈ lights v, q.2 = switchOff ∧ q.1 1 < v.own 1 then showing v off else showing v move
  else if sees v switchOff then
    if light v = ready ∨ light v = symmetry then showing v move else stay v
  else if light v = off then offRule v
  else if light v = failed then failedRule v
  else if light v = ready then readyRule F v
  else stay v

/-- The rule that the robots run in this file. -/
abbrev ruleTwo (s2 : PatternRule) (F : Multiset P) (n : ℕ) : Rule n := runRuleTwo phaseTwoRule s2 F

/-! ## One round: the eyes, the processed pairs and the next column -/

/-- The data of a round.  `p`: the start; `D`: the robots already paired off; `a`, `b`: the current
eyes, in the column `X`; `L`: the height of the axis. -/
structure Round (n : ℕ) where
  /-- The start configuration. -/
  p : Config n
  /-- The height of the axis. -/
  L : ℝ
  /-- The column of the eyes. -/
  X : ℝ
  /-- The robots already paired off, the eyes included. -/
  D : Finset (Fin n)
  /-- The lower eye. -/
  a : Fin n
  /-- The upper eye. -/
  b : Fin n

namespace Round

variable {n : ℕ} (R : Round n)

/-- `e` is an eye and `f` the other one. -/
def Eyes (e f : Fin n) : Prop := (e = R.a ∧ f = R.b) ∨ (e = R.b ∧ f = R.a)

/-- `i` is in the next column, the leftmost one of the robots outside `D`. -/
def Next (i : Fin n) : Prop := i ∉ R.D ∧ ∀ j, j ∉ R.D → R.p i 1 ≤ R.p j 1

/-- `i` is an end of the next column. -/
def IsEnd (i : Fin n) : Prop :=
  R.Next i ∧ ((∀ j, R.Next j → R.p j 0 ≤ R.p i 0) ∨ ∀ j, R.Next j → R.p i 0 ≤ R.p j 0)

/-- Some robot of the next column is on the axis. -/
def OnAxis : Prop := ∃ i, R.Next i ∧ R.p i 0 = R.L

/-- `i` is in the next column and its mirror image is not. -/
def Unmatched (i : Fin n) : Prop := R.Next i ∧ ∀ j, R.Next j → R.p i 0 + R.p j 0 ≠ 2 * R.L

/-- The next column is symmetric with nobody on the axis. -/
def Balanced : Prop := ¬ R.OnAxis ∧ ∀ i, ¬ R.Unmatched i

/-- The outermost unmatched robot of the next column is on the side of `e`. -/
def Heavy (e : Fin n) : Prop :=
  ¬ R.OnAxis ∧ ∃ i, R.Unmatched i ∧ 0 < (R.p e 0 - R.L) * (R.p i 0 - R.L) ∧
    ∀ j, R.Unmatched j → |R.p j 0 - R.L| ≤ |R.p i 0 - R.L|

/-- The next round: `r`, `s` are paired off and become the eyes at distance `pairGap`. -/
def succ (F : Multiset P) (r s : Fin n) : Round n :=
  { R with X := R.X + pairGap F, D := insert r (insert s R.D), a := r, b := s }

/-- **Geometry of a round.**  All moves were horizontal; `D` is a union of mirror pairs of the
start; its columns are `pairGap` apart, the last one is the column of the eyes; there is room for
the remaining pairs. -/
structure Geo (F : Multiset P) (rule : Rule n) (g : GS n (Fin 10)) : Prop where
  fat : FatConfig g.pos
  fresh : Fresh g
  fatStart : FatConfig R.p
  noMirror : ¬ MirrorPaired R.p
  memA : R.a ∈ R.D
  memB : R.b ∈ R.D
  below : R.p R.a 0 < R.L
  mirror : R.p R.a 0 + R.p R.b 0 = 2 * R.L
  height : ∀ i, g.pos i 0 = R.p i 0
  paired : ∀ i ∈ R.D, R.p i 0 ≠ R.L ∧ ∃ j ∈ R.D, R.p j 1 = R.p i 1 ∧ R.p i 0 + R.p j 0 = 2 * R.L
  eyeA : g.pos R.a 1 = R.X
  eyeB : g.pos R.b 1 = R.X
  old : ∀ i ∈ R.D, i ≠ R.a → i ≠ R.b → g.pos i 1 + pairGap F ≤ R.X ∧ g.lt i = move ∧
    heldLight rule g i = move ∧ heldDest rule g i = g.pos i
  gaps : ∀ i ∈ R.D, ∀ j ∈ R.D, g.pos i 1 < g.pos j 1 → g.pos i 1 + pairGap F ≤ g.pos j 1
  prev : (∀ i ∈ R.D, i = R.a ∨ i = R.b) ∨ ∃ i ∈ R.D, g.pos i 1 + pairGap F = R.X
  room : ∀ i, i ∉ R.D →
    R.X + pairGap F + gapD F ≤ R.p i 1 + (1 + 1 / (F.card : ℝ)) * (R.D.card : ℝ)

/-- The next column has only `off` robots. -/
def AllOff (g : GS n (Fin 10)) : Prop := ∀ i, R.Next i → g.lt i = off

/-- **State of an eye `e` with mate `f`**: present light, light after the pending *Compute*, and
what each verdict says about the next column. -/
structure EyeLight (rule : Rule n) (g : GS n (Fin 10)) (e f : Fin n) : Prop where
  dest : heldDest rule g e = g.pos e
  lights : (g.lt e = terminal ∧ (heldLight rule g e = terminal ∨ heldLight rule g e = ready)) ∨
    (g.lt e = ready ∧ (heldLight rule g e = ready ∨ heldLight rule g e = symmetry ∨
      heldLight rule g e = failed ∨ heldLight rule g e = switchOff)) ∨
    (g.lt e = symmetry ∧ heldLight rule g e = symmetry) ∨
    (g.lt e = failed ∧ (heldLight rule g e = failed ∨ heldLight rule g e = move)) ∨
    (g.lt e = move ∧ heldLight rule g e = move)
  first : g.lt e = terminal → ∀ i ∈ R.D, i = R.a ∨ i = R.b
  axis : heldLight rule g e = symmetry → R.OnAxis ∧ R.AllOff g ∧ g.lt f ≠ terminal
  balanced : heldLight rule g e = failed →
    R.Balanced ∧ (∀ i, R.Next i → g.lt i ≠ interior) ∧ g.lt f ≠ terminal
  go : heldLight rule g e = move →
    R.Balanced ∧ (∀ i, R.Next i → g.lt i ≠ interior) ∧ ∀ i, R.IsEnd i → g.lt i = ready
  elected : heldLight rule g e = switchOff → R.Heavy e ∧ R.AllOff g ∧ g.lt f = ready

/-- **Invariant while the eyes decide**: everybody is at rest. -/
structure EyeInv (F : Multiset P) (rule : Rule n) (g : GS n (Fin 10)) : Prop where
  geo : R.Geo F rule g
  eye : ∀ e f, R.Eyes e f → R.EyeLight rule g e f
  rest : ∀ i, i ∉ R.D → g.pos i = R.p i ∧ heldDest rule g i = R.p i
  out : ∀ i, i ∉ R.D →
    (g.lt i = off ∧ (heldLight rule g i = off ∨ heldLight rule g i = ready ∨
      heldLight rule g i = switchOff)) ∨
    (g.lt i = interior ∧ (heldLight rule g i = interior ∨ heldLight rule g i = off)) ∨
    (g.lt i = ready ∧ heldLight rule g i = ready)
  ends : ∀ i, i ∉ R.D → g.lt i = ready ∨ heldLight rule g i = ready → R.IsEnd i ∧
    (g.lt R.a = failed ∨ g.lt R.a = move) ∧ (g.lt R.b = failed ∨ g.lt R.b = move)
  inter : ∀ i, i ∉ R.D → g.lt i = interior → R.Next i ∧ ∀ j ∈ R.D, j = R.a ∨ j = R.b
  middle : ∀ i, i ∉ R.D → heldLight rule g i = switchOff →
    R.Next i ∧ R.p i 0 = R.L ∧ g.lt R.a = symmetry ∧ g.lt R.b = symmetry
  start : g.lt R.a = terminal → g.lt R.b = terminal → ∃ col : Fin 10, (col = off ∨ col = interior) ∧
    ∀ i, i ∉ R.D → g.lt i = (if R.Next i then col else off) ∧ heldLight rule g i = g.lt i
  notBoth : ¬ (g.lt R.a = move ∧ g.lt R.b = move)

/-- **The two ends `r`, `s` of the next column walk left** to distance `pairGap` from the eyes. -/
structure Walk (F : Multiset P) (rule : Rule n) (r s : Fin n) (g : GS n (Fin 10)) : Prop where
  geo : R.Geo F rule g
  eye : ∀ e, e = R.a ∨ e = R.b →
    g.lt e = move ∧ heldLight rule g e = move ∧ heldDest rule g e = g.pos e
  balanced : R.Balanced
  endR : R.IsEnd r
  endS : R.IsEnd s
  belowR : R.p r 0 < R.L
  mirrorRS : R.p r 0 + R.p s 0 = 2 * R.L
  walk : ∀ q, q = r ∨ q = s → g.lt q = ready ∧ heldLight rule g q = ready ∧
    heldDest rule g q 0 = R.p q 0 ∧ R.X + pairGap F ≤ heldDest rule g q 1 ∧
    heldDest rule g q 1 ≤ g.pos q 1 ∧ g.pos q 1 ≤ R.p q 1
  rest : ∀ i, i ∉ R.D → i ≠ r → i ≠ s → g.pos i = R.p i ∧ heldDest rule g i = R.p i ∧
    g.lt i = off ∧ heldLight rule g i = off

/-- **Invariant of the walk**: `Walk`, and not both ends have arrived. -/
structure WalkInv (F : Multiset P) (rule : Rule n) (r s : Fin n) (g : GS n (Fin 10)) : Prop where
  base : R.Walk F rule r s g
  far : ¬ (g.pos r 1 = R.X + pairGap F ∧ g.pos s 1 = R.X + pairGap F)

end Round

/-! ## The robot that becomes leader -/

/-- Where the `switchOff` robot comes from: an eye with mate `f`, or the robot on the axis `L` of the
next column `Y` with eyes `a`, `b`. -/
inductive Origin (n : ℕ)
  | mate (f : Fin n)
  | axis (a b : Fin n) (L Y : ℝ)

/-- The column `X` of the eyes, and what lies on its right. -/
def Origin.Fits {n : ℕ} (F : Multiset P) (h : Config n) (e : Fin n) (X : ℝ) : Origin n → Prop
  | .mate f => f ≠ e ∧ h f 1 = X ∧ ∀ i, i ≠ e → h i 1 = X → i = f
  | .axis a b L Y => a ≠ e ∧ b ≠ e ∧ h a 1 = X ∧ h b 1 = X ∧ h a 0 < L ∧ h a 0 + h b 0 = 2 * L ∧
      (∀ i, i ≠ e → h i 1 = X → i = a ∨ i = b) ∧ X + pairGap F + 3 < Y ∧
      ∀ i, i ≠ e → X < h i 1 → Y ≤ h i 1

/-- The place where the `switchOff` robot was chosen. -/
def Origin.AtStart {n : ℕ} (X : ℝ) (x : P) : Origin n → Prop
  | .mate _ => x 1 = X
  | .axis _ _ L Y => x 0 = L ∧ x 1 = Y

/-- The way out of the `switchOff` robot, at `x` with destination `y`: vertically away from its mate;
or along the axis to distance `pairGap` from `X`, then vertically away from the axis. -/
def Origin.Leaves {n : ℕ} (F : Multiset P) (h : Config n) (X : ℝ) (x y : P) : Origin n → Prop
  | .mate f => x 1 = X ∧ y 1 = X ∧ ((h f 0 < x 0 ∧ x 0 ≤ y 0) ∨ (x 0 < h f 0 ∧ y 0 ≤ x 0))
  | .axis _ _ L Y => (x 0 = L ∧ y 0 = L ∧ X + pairGap F ≤ y 1 ∧ y 1 ≤ x 1 ∧ x 1 ≤ Y) ∨
      (x 1 = X + pairGap F ∧ y 1 = X + pairGap F ∧
        ((L ≤ x 0 ∧ x 0 ≤ y 0) ∨ (x 0 ≤ L ∧ y 0 ≤ x 0)))

/-- At height `y` everybody but `e` is `4` above, or everybody is `4` below. -/
def ClearOf {n : ℕ} (h : Config n) (e : Fin n) (y : ℝ) : Prop :=
  (∀ i, i ≠ e → y + 4 ≤ h i 0) ∨ ∀ i, i ≠ e → h i 0 + 4 ≤ y

/-- Some robot has not yet reacted to the `switchOff` robot. -/
def Unaware {n : ℕ} (e : Fin n) (g : GS n (Fin 10)) (i : Fin n) : Prop :=
  i ≠ e ∧ (g.lt i = ready ∨ g.lt i = symmetry)

/-- **Invariant with one `switchOff` robot `e`**; the others stand at `h` and only lose lights.
`prev`: nobody is left of `X`, or some column is at distance exactly `pairGap` left of it.
`front`: a lit robot is never to the right of a column strictly right of the destination of `e`.
`first`: a robot of the first column that is `off` has `e` strictly on its left. -/
structure SwitchInv {n : ℕ} (F : Multiset P) (rule : Rule n) (h : Config n) (e : Fin n) (X : ℝ)
    (o : Origin n) (g : GS n (Fin 10)) : Prop where
  fat : FatConfig g.pos
  fresh : Fresh g
  fits : o.Fits F h e X
  light : g.lt e = switchOff
  rest : ∀ i, i ≠ e → g.pos i = h i ∧ heldDest rule g i = h i
  lights : ∀ i, i ≠ e → (g.lt i = off ∧ heldLight rule g i = off) ∨
    (g.lt i = move ∧ (heldLight rule g i = move ∨ heldLight rule g i = off)) ∨
    ((g.lt i = ready ∨ g.lt i = symmetry) ∧
      (heldLight rule g i = g.lt i ∨ heldLight rule g i = move))
  right : ∀ i, i ≠ e → X < h i 1 → X + pairGap F + 3 < h i 1 ∧ g.lt i = off
  gaps : ∀ i j, i ≠ e → j ≠ e → h i 1 < h j 1 → h j 1 ≤ X → h i 1 + pairGap F ≤ h j 1
  prev : (∀ i, i ≠ e → X ≤ h i 1) ∨ ∃ i, i ≠ e ∧ h i 1 + pairGap F = X
  front : ∀ i j, i ≠ e → j ≠ e → g.lt i ≠ off → heldDest rule g e 1 < h j 1 → h i 1 ≤ h j 1
  first : ∀ i, i ≠ e → g.lt i = off ∨ heldLight rule g i = off → (∀ j, j ≠ e → h i 1 ≤ h j 1) →
    g.pos e 1 < h i 1
  unaware : ∀ i, Unaware e g i → h i 1 = X ∧ o.AtStart X (g.pos e) ∧
    heldDest rule g e = g.pos e ∧ heldLight rule g e = switchOff
  stage : (heldLight rule g e = leader ∧ heldDest rule g e = g.pos e ∧ ClearOf h e (g.pos e 0) ∧
      ∀ i, i ≠ e → g.lt i = off ∧ g.pos e 1 < h i 1) ∨
    (heldLight rule g e = switchOff ∧
      ((ClearOf h e (g.pos e 0) ∧ g.pos e 1 ≤ X + pairGap F ∧ heldDest rule g e 0 = g.pos e 0 ∧
          heldDest rule g e 1 ≤ g.pos e 1) ∨
        o.Leaves F h X (g.pos e) (heldDest rule g e)))

/-! ## What each robot computes -/

/-- A one-axis frame of scale `1`. -/
def UnitFrame (Fr : Frame) : Prop := Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1

/-- The light computed by robot `i` on a *Look* at `g` in the frame `Fr`. -/
def lookLight {n : ℕ} (rule : Rule n) (Fr : Frame) (g : GS n (Fin 10)) (i : Fin n) : Fin 10 :=
  (rule (oview .unlimited (fatSight n) Fr (cur g) i)).1

/-- The destination, in global coordinates, computed by robot `i` on a *Look* at `g`. -/
def lookDest {n : ℕ} (rule : Rule n) (Fr : Frame) (g : GS n (Fin 10)) (i : Fin n) : P :=
  Fr.toGlobal (rule (oview .unlimited (fatSight n) Fr (cur g) i)).2

/-- The light computed in a state of `EyeInv`. -/
def Round.table {n : ℕ} (R : Round n) (g : GS n (Fin 10)) (i : Fin n) : Fin 10 :=
  if i ∈ R.D then
    if g.lt i = terminal then ready
    else if g.lt i = ready then
      if (∀ f, R.Eyes i f → g.lt f = ready ∨ g.lt f = symmetry ∨ g.lt f = failed) ∧ R.AllOff g then
        if R.OnAxis then symmetry else if R.Balanced then failed
        else if R.Heavy i then switchOff else ready
      else ready
    else if g.lt i = failed then if ∀ j, R.IsEnd j → g.lt j = ready then move else failed
    else g.lt i
  else if g.lt i = interior then
    if g.lt R.a = terminal ∧ g.lt R.b = terminal then interior else off
  else if g.lt i = off then
    if R.IsEnd i ∧ g.lt R.a = failed ∧ g.lt R.b = failed then ready
    else if R.Next i ∧ R.p i 0 = R.L ∧ g.lt R.a = symmetry ∧ g.lt R.b = symmetry then switchOff
    else off
  else g.lt i

/-- **Obligation 1.**  In a state of `EyeInv` a *Look* gives `Round.table`, and nobody moves. -/
def EyeLook : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (R : Round n) (g : GS n (Fin 10)) (Fr : Frame) (i : Fin n), UnitFrame Fr →
    R.EyeInv F (ruleTwo s2 F n) g →
    lookLight (ruleTwo s2 F n) Fr g i = R.table g i ∧ lookDest (ruleTwo s2 F n) Fr g i = g.pos i

/-- **Obligation 2.**  In a state of `WalkInv` a *Look* keeps the light, sends the two walking ends to
distance `pairGap` from the eyes, and moves nobody else. -/
def WalkLook : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (R : Round n) (r s : Fin n) (g : GS n (Fin 10)) (Fr : Frame) (i : Fin n), UnitFrame Fr →
    R.WalkInv F (ruleTwo s2 F n) r s g →
    lookLight (ruleTwo s2 F n) Fr g i = g.lt i ∧
      lookDest (ruleTwo s2 F n) Fr g i =
        if i = r ∨ i = s then pt2 (R.p i 0) (R.X + pairGap F) else g.pos i

/-- What the `switchOff` robot computes when it is not yet clear: along the axis to distance
`pairGap`, else at least `1` further away from its mate or from the axis. -/
def Origin.Goes {n : ℕ} (F : Multiset P) (h : Config n) (X : ℝ) (x y : P) : Origin n → Prop
  | .mate f => y 1 = x 1 ∧ ((h f 0 < x 0 ∧ x 0 + 1 ≤ y 0) ∨ (x 0 < h f 0 ∧ y 0 + 1 ≤ x 0))
  | .axis _ _ L _ => (X + pairGap F < x 1 ∧ y 0 = x 0 ∧ y 1 = X + pairGap F) ∨
      (x 1 = X + pairGap F ∧ y 1 = x 1 ∧
        ((L ≤ x 0 ∧ x 0 + 1 ≤ y 0) ∨ (x 0 ≤ L ∧ y 0 + 1 ≤ x 0)))

/-- What the clear `switchOff` robot computes: wait for a lit robot in sight on the right; go to the
nearest column on the left; go `3` to the left of the first column; or turn `leader`. -/
def ClearGoes {n : ℕ} (h : Config n) (e : Fin n) (g : GS n (Fin 10)) (c : Fin 10) (y : P) : Prop :=
  y 0 = g.pos e 0 ∧
    ((c = switchOff ∧ y 1 = g.pos e 1 ∧
        ∃ i, i ≠ e ∧ g.pos e 1 < h i 1 ∧ g.lt i ≠ off ∧ SeesFatBoundary g.pos i e) ∨
      ((∀ i j, i ≠ e → j ≠ e → g.lt i ≠ off → y 1 < h j 1 → h i 1 ≤ h j 1) ∧ c = switchOff ∧
        ((∃ j, j ≠ e ∧ h j 1 < g.pos e 1 ∧ y 1 = h j 1 ∧
            ∀ l, l ≠ e → h l 1 < g.pos e 1 → h l 1 ≤ h j 1) ∨
          (∃ j, j ≠ e ∧ (∀ l, l ≠ e → h j 1 ≤ h l 1) ∧ g.pos e 1 ≤ h j 1 ∧ y 1 = h j 1 - 3 ∧
            h j 1 ≤ g.pos e 1 + 2))) ∨
      (c = leader ∧ y 1 = g.pos e 1 ∧ ∀ i, i ≠ e → g.lt i = off ∧ g.pos e 1 < h i 1))

/-- **Obligation 3.**  What a *Look* gives in a state of `SwitchInv`. -/
def SwitchLook : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (h : Config n) (e : Fin n) (X : ℝ) (o : Origin n) (g : GS n (Fin 10)) (Fr : Frame),
    UnitFrame Fr → SwitchInv F (ruleTwo s2 F n) h e X o g →
    (∀ i, i ≠ e → lookDest (ruleTwo s2 F n) Fr g i = g.pos i ∧
      (g.lt i = off → lookLight (ruleTwo s2 F n) Fr g i = off) ∧
      (g.lt i = move → lookLight (ruleTwo s2 F n) Fr g i =
        if SeesFatBoundary g.pos i e ∧ g.pos e 1 < h i 1 then off else move) ∧
      (g.lt i = ready ∨ g.lt i = symmetry → lookLight (ruleTwo s2 F n) Fr g i = move)) ∧
    (g.ph e = .idle → (∃ i, Unaware e g i) → lookLight (ruleTwo s2 F n) Fr g e = switchOff ∧
      lookDest (ruleTwo s2 F n) Fr g e = g.pos e) ∧
    (g.ph e = .idle → (∀ i, ¬ Unaware e g i) → ¬ ClearOf h e (g.pos e 0) →
      lookLight (ruleTwo s2 F n) Fr g e = switchOff ∧
        o.Goes F h X (g.pos e) (lookDest (ruleTwo s2 F n) Fr g e)) ∧
    (g.ph e = .idle → (∀ i, ¬ Unaware e g i) → ClearOf h e (g.pos e 0) →
      ClearGoes h e g (lookLight (ruleTwo s2 F n) Fr g e) (lookDest (ruleTwo s2 F n) Fr g e))

/-! ## The obligations about runs -/

/-- One event of the fat model. -/
abbrev eventTwo {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) (fr : Fin n → Frame) (tr : Fin n → ℝ)
    (e : Ev n P) : GS n (Fin 10) := gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e

/-- **Obligation 4.**  One event from `EyeInv` is swept collision free and gives `EyeInv`, a walk, or
a `switchOff` robot. -/
def EyeStep : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (R : Round n) (g : GS n (Fin 10)) (fr : Fin n → Frame) (tr : Fin n → ℝ) (ev : Ev n P),
    (∀ i, UnitFrame (fr i)) → R.EyeInv F (ruleTwo s2 F n) g →
    SweptFree .touchAllowed g.pos (eventTwo (ruleTwo s2 F n) g fr tr ev).pos ∧
      (R.EyeInv F (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev) ∨
        (∃ r s, R.WalkInv F (ruleTwo s2 F n) r s (eventTwo (ruleTwo s2 F n) g fr tr ev)) ∨
        ∃ h e X o, SwitchInv F (ruleTwo s2 F n) h e X o (eventTwo (ruleTwo s2 F n) g fr tr ev))

/-- **Obligation 5.**  One event from `WalkInv` is swept collision free and gives `WalkInv` or a state
with both ends arrived. -/
def WalkStep : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (R : Round n) (r s : Fin n) (g : GS n (Fin 10)) (fr : Fin n → Frame) (tr : Fin n → ℝ)
    (ev : Ev n P), (∀ i, UnitFrame (fr i)) → R.WalkInv F (ruleTwo s2 F n) r s g →
    SweptFree .touchAllowed g.pos (eventTwo (ruleTwo s2 F n) g fr tr ev).pos ∧
      R.Walk F (ruleTwo s2 F n) r s (eventTwo (ruleTwo s2 F n) g fr tr ev)

/-- **Obligation 6.**  One event from `SwitchInv` is swept collision free and gives `SwitchInv` or the
leader boundary. -/
def SwitchStep : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (h : Config n) (e : Fin n) (X : ℝ) (o : Origin n) (g : GS n (Fin 10)) (fr : Fin n → Frame)
    (tr : Fin n → ℝ) (ev : Ev n P), (∀ i, UnitFrame (fr i)) →
    SwitchInv F (ruleTwo s2 F n) h e X o g →
    SweptFree .touchAllowed g.pos (eventTwo (ruleTwo s2 F n) g fr tr ev).pos ∧
      (SwitchInv F (ruleTwo s2 F n) h e X o (eventTwo (ruleTwo s2 F n) g fr tr ev) ∨
        LeaderBoundary (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev))

/-- A run of the program with this Phase 2 does not satisfy `I` for ever. -/
def LeavesInv (s2 : PatternRule) (F : Multiset P) (n : ℕ) (I : GS n (Fin 10) → Prop) : Prop :=
  ∀ (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
    FatRun (ruleTwo s2 F n) g fr tr ev → OneAxisUnit fr → ¬ ∀ t, I (g t)

/-- **Obligation 7.**  The eyes come to a verdict that ends their round. -/
def EyeProgress : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ R : Round n, LeavesInv s2 F n (R.EyeInv F (ruleTwo s2 F n))

/-- **Obligation 8.**  Both ends arrive. -/
def WalkProgress : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (R : Round n) (r s : Fin n), LeavesInv s2 F n (R.WalkInv F (ruleTwo s2 F n) r s)

/-- **Obligation 9.**  The `switchOff` robot becomes leader. -/
def SwitchProgress : Prop := ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ), F.card = n → 3 ≤ n →
  ∀ (h : Config n) (e : Fin n) (X : ℝ) (o : Origin n),
    LeavesInv s2 F n (SwitchInv F (ruleTwo s2 F n) h e X o)

/-! ## Events -/

/-- Two states that agree on a robot hold the same light and destination for it. -/
theorem held_congr {n : ℕ} {rule : Rule n} {g g' : GS n (Fin 10)} {j : Fin n}
    (h1 : g'.pos j = g.pos j) (h2 : g'.lt j = g.lt j) (h3 : g'.ph j = g.ph j) :
    heldLight rule g' j = heldLight rule g j ∧ heldDest rule g' j = heldDest rule g j := by
  unfold heldLight heldDest
  rw [h3]
  cases g.ph j <;> simp [h1, h2]

/-- **One event of a fresh state** changes at most one robot `i`.  Either `i` was idle and takes a
*Look*, or `i` takes its held light and goes towards its held destination, perhaps shortened. -/
theorem event_cases {n : ℕ} (rule : Rule n) {g : GS n (Fin 10)} (hf : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P) :
    eventTwo rule g fr tr e = g ∨ ∃ i,
      (∀ j, j ≠ i → (eventTwo rule g fr tr e).pos j = g.pos j ∧
        (eventTwo rule g fr tr e).lt j = g.lt j ∧
        heldLight rule (eventTwo rule g fr tr e) j = heldLight rule g j ∧
        heldDest rule (eventTwo rule g fr tr e) j = heldDest rule g j) ∧
      ((g.ph i = .idle ∧ (eventTwo rule g fr tr e).pos i = g.pos i ∧
          (eventTwo rule g fr tr e).lt i = g.lt i ∧
          heldLight rule (eventTwo rule g fr tr e) i = lookLight rule (fr i) g i ∧
          heldDest rule (eventTwo rule g fr tr e) i = lookDest rule (fr i) g i) ∨
        ((eventTwo rule g fr tr e).lt i = heldLight rule g i ∧
          heldLight rule (eventTwo rule g fr tr e) i = heldLight rule g i ∧
          heldDest rule (eventTwo rule g fr tr e) i ∈ segment ℝ (g.pos i) (heldDest rule g i) ∧
          (eventTwo rule g fr tr e).pos i ∈
            segment ℝ (g.pos i) (heldDest rule (eventTwo rule g fr tr e) i))) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · cases hp : g.ph i with
    | looked _ _ _ => left; simp [eventTwo, gstep, hp]
    | moving _ => left; simp [eventTwo, gstep, hp]
    | idle =>
      right
      have e1 : eventTwo rule g fr tr (.look i) =
          { g with ph := Function.update g.ph i (.looked (fr i) (tr i) (cur g)) } := by
        simp [eventTwo, gstep, hp]
      rw [e1]
      refine ⟨i, fun j hj => ⟨rfl, rfl, held_congr rfl rfl (Function.update_of_ne hj _ _)⟩,
        Or.inl ⟨hp, rfl, rfl, ?_, ?_⟩⟩
      · simp [heldLight, lookLight]
      · simp [heldDest, lookDest]
  · cases hp : g.ph i with
    | idle => left; simp [eventTwo, gstep, hp]
    | moving _ => left; simp [eventTwo, gstep, hp]
    | looked Fr τ cf =>
      right
      have hpos := hf i Fr τ cf hp
      set out := rule (oview .unlimited (fatSight n) Fr cf i) with hout
      have e1 : eventTwo rule g fr tr (.compute i) =
          { g with lt := Function.update g.lt i out.1
                   ph := Function.update g.ph i
                    (.moving (stopPoint (cf i).1 (Fr.toGlobal out.2) τ 1)) } := by
        simp only [eventTwo, gstep, hp]; rfl
      have hl : heldLight rule g i = out.1 := by simp only [heldLight, hp]; rfl
      have hd : heldDest rule g i = Fr.toGlobal out.2 := by simp only [heldDest, hp]; rfl
      rw [e1]
      refine ⟨i, fun j hj => ⟨rfl, Function.update_of_ne hj _ _,
        held_congr rfl (Function.update_of_ne hj _ _) (Function.update_of_ne hj _ _)⟩,
        Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · simp [hl]
      · rw [hl]; simp [heldLight]
      · rw [hd, ← hpos]
        simpa [heldDest] using stopPoint_mem_segment (cf i).1 (Fr.toGlobal out.2) τ 1
      · exact left_mem_segment ℝ _ _
  · cases hp : g.ph i with
    | idle => left; simp [eventTwo, gstep, hp]
    | looked _ _ _ => left; simp [eventTwo, gstep, hp]
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · right
        have e1 : eventTwo rule g fr tr (.progress i q) =
            { g with pos := Function.update g.pos i q } := by
          simp [eventTwo, gstep, hp, hq]
        rw [e1]
        refine ⟨i, fun j hj => ⟨Function.update_of_ne hj _ _, rfl,
          held_congr (Function.update_of_ne hj _ _) rfl rfl⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [heldLight, hp]
        · simp [heldLight, hp]
        · simpa [heldDest, hp] using right_mem_segment ℝ (g.pos i) y
        · simpa [heldDest, hp] using hq
      · left; simp [eventTwo, gstep, hp, hq]
  · cases hp : g.ph i with
    | idle => left; simp [eventTwo, gstep, hp]
    | looked _ _ _ => left; simp [eventTwo, gstep, hp]
    | moving y =>
      right
      have e1 : eventTwo rule g fr tr (.arrive i) =
          { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle } := by
        simp [eventTwo, gstep, hp]
      rw [e1]
      refine ⟨i, fun j hj => ⟨Function.update_of_ne hj _ _, rfl,
        held_congr (Function.update_of_ne hj _ _) rfl (Function.update_of_ne hj _ _)⟩,
        Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · simp [heldLight, hp]
      · simp [heldLight, hp]
      · simpa [heldDest, hp] using right_mem_segment ℝ (g.pos i) y
      · simpa [heldDest] using right_mem_segment ℝ (g.pos i) y

/-! ## Sight -/

/-- Sight is symmetric. -/
theorem sees_comm {n : ℕ} {c : Config n} {i j : Fin n} :
    SeesFatBoundary c i j ↔ SeesFatBoundary c j i := by
  constructor <;>
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, fun l hj hi => by rw [segment_symm]; exact h l hi hj⟩

/-- **Some robot of the near group is in sight.**  On the side `d` of `i` every robot is at horizontal
distance at most `o` or at least `T`, with `o < T` and `2 < T`.  If the near group is not empty, `i`
sees one of it.  So the nearest column in sight belongs to it. -/
theorem sees_near_group {n : ℕ} {c : Config n} (hc : FatConfig c) {i j : Fin n} {d o T : ℝ}
    (hd : d = 1 ∨ d = -1) (hT : 2 < T) (hoT : o < T)
    (h : ∀ l, l ≠ i → 0 < d * (c l 1 - c i 1) →
      d * (c l 1 - c i 1) ≤ o ∨ T ≤ d * (c l 1 - c i 1))
    (hj0 : 0 < d * (c j 1 - c i 1)) (hj : d * (c j 1 - c i 1) ≤ o) :
    ∃ m, m ≠ i ∧ 0 < d * (c m 1 - c i 1) ∧ d * (c m 1 - c i 1) ≤ o ∧ SeesFatBoundary c i m := by
  obtain ⟨Z, h1, h2⟩ := exists_between
    (show max 1 (d * (c j 1 - c i 1) - 1) < min (d * (c j 1 - c i 1) + 1) (T - 1) from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h2
  have hne : ∀ l, 0 < d * (c l 1 - c i 1) → l ≠ i := fun l hl he => by
    rw [he] at hl; simp at hl
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := sees_first_blocker hc (i := i) (j := j) (d := d) (X := Z) hd
    (fun l => 0 < d * (c l 1 - c i 1) ∧ d * (c l 1 - c i 1) ≤ o) h3 (hne j hj0)
    (abs_lt.2 ⟨by linarith, by linarith⟩) fun l hl hK => by
      by_cases h0 : 0 < d * (c l 1 - c i 1)
      · rcases h l hl h0 with h' | h'
        · exact absurd ⟨h0, h'⟩ hK
        · exact Or.inr (by linarith)
      · exact Or.inl (not_lt.1 h0)
  exact ⟨m, hne m hm1, hm1, hm2, hm⟩

/-- **Neighbours in a column see each other** along the left tangent, when every third robot is in
the column but not between them, to the right of it, or at least `2` to the left. -/
theorem sees_neighbour {n : ℕ} {c : Config n} {i j : Fin n}
    (hij : c i 1 = c j 1) (hlt : c i 0 < c j 0)
    (h : ∀ l, l ≠ i → l ≠ j → c l 1 + 2 < c i 1 ∨
      (c i 1 ≤ c l 1 ∧ (c l 1 = c i 1 → c l 0 < c i 0 ∨ c j 0 < c l 0))) :
    SeesFatBoundary c i j := by
  have hn : ‖pt2 0 (-1)‖ = 1 := norm_pt2 (by norm_num)
  refine ⟨c i + pt2 0 (-1), by simp [hn], c j + pt2 0 (-1), by simp [hn], fun l hi hj =>
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro x ⟨hs, hx⟩
  obtain ⟨s, h0, h1, e⟩ := mem_segment_coord hs
  have e0 := e 0; have e1 := e 1
  simp [pt2] at e0 e1
  have hx1 : x 1 = c i 1 - 1 := by rw [e1, hij]; ring
  have hq' : (x 0 - c l 0) ^ 2 + (x 1 - c l 1) ^ 2 ≤ 1 := by
    rw [← Shared.dist_sq_coordinates]
    have := Metric.mem_closedBall.1 hx
    nlinarith [dist_nonneg (x := x) (y := c l)]
  have hlo : c i 0 ≤ x 0 := by nlinarith
  have hhi : x 0 ≤ c j 0 := by nlinarith
  rcases h l hi hj with hl | ⟨hl, hb⟩
  · nlinarith [sq_nonneg (x 0 - c l 0)]
  · have a1 : 1 ≤ (x 1 - c l 1) ^ 2 := by nlinarith
    have a2 : (x 0 - c l 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have a3 : c l 1 = c i 1 := by nlinarith [sq_nonneg (x 0 - c l 0)]
    have a4 : x 0 - c l 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 a2
    rcases hb a3 with hb | hb <;> linarith

/-! ## Moves -/

/-- When only `i` moves and its path keeps distance `2` from every other robot, the step is swept
collision free. -/
theorem swept_of_one {n : ℕ} {c d : Config n} (hc : FatConfig c) (i : Fin n)
    (h : ∀ j, j ≠ i → d j = c j)
    (hi : ∀ j, j ≠ i → ∀ x ∈ segment ℝ (c i) (d i), 2 ≤ dist x (c j)) :
    SweptFree .touchAllowed c d := by
  intro j k hjk x hx y hy
  show 2 ≤ dist x y
  by_cases h1 : j = i
  · subst h1
    have h2 : k ≠ j := Ne.symm hjk
    rw [h k h2, segment_same, Set.mem_singleton_iff] at hy
    subst hy; exact hi k h2 x hx
  · rw [h j h1, segment_same, Set.mem_singleton_iff] at hx
    subst hx
    by_cases h2 : k = i
    · subst h2; rw [dist_comm]; exact hi j h1 y hy
    · rw [h k h2, segment_same, Set.mem_singleton_iff] at hy
      subst hy; exact hc j k hjk

/-- After a swept step the discs are still apart. -/
theorem fat_of_swept {n : ℕ} {c d : Config n} (h : SweptFree .touchAllowed c d) : FatConfig d :=
  fun i j hij => h i j hij _ (right_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)

/-- A distance of at least `2` in coordinates. -/
theorem two_le_dist_iff {x y : P} : 2 ≤ dist x y ↔ 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [← Shared.dist_sq_coordinates]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith [dist_nonneg (x := x) (y := y)]⟩

/-- **A non-rigid move along one coordinate** `k` ends at its destination or gains at least `1`. -/
theorem stop_gain {p D : P} {τ : ℝ} {k k' : Fin 2} (hk : k ≠ k') (h : p k' = D k') :
    stopPoint p D τ 1 = D ∨ 1 ≤ |stopPoint p D τ 1 k - p k| := by
  have hd : dist p D = |D k - p k| := by
    have e : dist p D ^ 2 = (D k - p k) ^ 2 := by
      rw [Shared.dist_sq_coordinates]
      fin_cases k <;> fin_cases k' <;> simp_all <;> ring
    rw [← abs_of_nonneg (dist_nonneg (x := p) (y := D))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 e
  have key : ∀ r : ℝ, 0 ≤ r → 1 ≤ r * dist p D → 1 ≤ |(p + r • (D - p)) k - p k| := by
    intro r hr h1
    have e : (p + r • (D - p)) k - p k = r * (D k - p k) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [e, abs_mul, abs_of_nonneg hr, ← hd]; exact h1
  simp only [stopPoint]
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr (key τ h2.1 h2.2)
  · have : 0 < dist p D := lt_of_lt_of_le one_pos h3.2
    exact Or.inr (key _ (by positivity) (by rw [div_mul_cancel₀ _ this.ne']))
  · exact Or.inl rfl

/-! ## Reading a view -/

/-- The view that robot `i` reads on a *Look* at `g` in the frame `Fr`. -/
abbrev viewTwo {n : ℕ} (Fr : Frame) (g : GS n (Fin 10)) (i : Fin n) : FView 0 :=
  reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr (cur g) i)

/-- A one-axis frame of scale `1` is a translation up to the sign `σ` of the vertical axis. -/
theorem UnitFrame.coord {Fr : Frame} (h : UnitFrame Fr) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    (∀ x : P, Fr.toLocal x 0 = σ * (x 0 - Fr.origin 0) ∧ Fr.toLocal x 1 = x 1 - Fr.origin 1) ∧
    ∀ y x : ℝ, Fr.toGlobal (pt2 y x) 0 = Fr.origin 0 + σ * y ∧
      Fr.toGlobal (pt2 y x) 1 = Fr.origin 1 + x := by
  obtain ⟨h0, h1, hs⟩ := h
  have h := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at h
  have h' := congrFun (congrFun Fr.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h] at h'
  refine ⟨Fr.R 0 0, mul_self_eq_one_iff.1 h', fun x => ⟨?_, toLocal_axis h0 h1 hs x⟩,
    fun y x => ⟨?_, ?_⟩⟩
  · simp [Frame.toLocal, h0, hs]
  · simp [Frame.toGlobal, pt2, h, hs]
  · simp [Frame.toGlobal, pt2, h0, h1, hs]

section View

variable {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}

/-- The own position and light in a view. -/
theorem viewTwo_own : (viewTwo Fr g i).own = Fr.toLocal (g.pos i) ∧ light (viewTwo Fr g i) = g.lt i :=
  ⟨rfl, rfl⟩

/-- The robots in sight, by name. -/
theorem mem_viewTwo (hg : FatConfig g.pos) {q : P × Fin 10} : q ∈ lights (viewTwo Fr g i) ↔
    ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  refine mem_lights.trans ⟨fun h => h.1, ?_⟩
  rintro ⟨j, hj, hs, rfl⟩
  exact ⟨⟨j, hj, hs, rfl⟩, fun he => hj (hg.injective
    ((Function.LeftInverse.injective Fr.toGlobal_toLocal) he))⟩

/-- `showing` moves nobody. -/
theorem toGlobal_own : Fr.toGlobal (viewTwo Fr g i).own = g.pos i := Fr.toGlobal_toLocal _

/-- **A robot with or in sight of a Phase 2 colour runs `phaseTwoRule`** as long as nobody is `leader`
or `done`. -/
theorem look_phaseTwo (hg : FatConfig g.pos) (s2 : PatternRule) (F : Multiset P)
    (hl : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done)
    (h : phaseTwoColour (g.lt i) ∨ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ phaseTwoColour (g.lt j)) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) =
      phaseTwoRule F (viewTwo Fr g i) := by
  show dispatchTwo phaseTwoRule s2 F (viewTwo Fr g i) = _
  have hst : ¬ stageTwoRoute (viewTwo Fr g i) := by
    rintro (h | h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact (hl i).1 h
    · exact (hl i).2 h
    · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (hl j).1 h
    · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (hl j).2 h
  have h2 : phaseTwoRouteTwo F (viewTwo Fr g i) := by
    rcases h with h | ⟨j, hj, hs, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, (mem_viewTwo hg).2 ⟨j, hj, hs, rfl⟩, h⟩)
  simp only [dispatchTwo, ite_eq_right hst, ite_eq_left h2]

/-- **An `off` robot that sees no Phase 2 colour stays**, when some robot is strictly to its left and
nobody in its column is `interior`. -/
theorem look_quiet (hU : UnitFrame Fr) (hg : FatConfig g.pos) (s2 : PatternRule) (F : Multiset P)
    (hl : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done) (hi : g.lt i = off)
    (h : ∀ j, j ≠ i → SeesFatBoundary g.pos i j → ¬ phaseTwoColour (g.lt j))
    (hleft : ∃ j, g.pos j 1 < g.pos i 1)
    (hint : ∀ j, g.pos j 1 = g.pos i 1 → g.lt j ≠ interior) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) = showing (viewTwo Fr g i) off := by
  show dispatchTwo phaseTwoRule s2 F (viewTwo Fr g i) = _
  have hlv : light (viewTwo Fr g i) = off := hi
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have hst : ¬ stageTwoRoute (viewTwo Fr g i) := by
    rintro (h | h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact (hl i).1 h
    · exact (hl i).2 h
    · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (hl j).1 h
    · obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hq; exact (hl j).2 h
  have h2 : ¬ phaseTwoRouteTwo F (viewTwo Fr g i) := by
    rintro (⟨h', -⟩ | h' | ⟨q, hq, h'⟩)
    · rw [hlv] at h'; exact absurd h' (by decide)
    · rw [hlv] at h'; revert h'; unfold phaseTwoColour; decide
    · obtain ⟨j, hj, hs, rfl⟩ := (mem_viewTwo hg).1 hq; exact h j hj hs h'
  obtain ⟨j, hj, hs⟩ := seesSomeLeft n _ i hg hleft
  have hfb : ¬ firstBatch (viewTwo Fr g i) := fun hf => by
    have := hf _ ((mem_viewTwo hg).2 ⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj, hs, rfl⟩)
    have e : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
    rw [e, ax] at this; linarith
  have hin : ¬ onLineWith (viewTwo Fr g i) interior := by
    rintro ⟨q, hq, h1, h2⟩
    obtain ⟨k, -, -, rfl⟩ := (mem_viewTwo hg).1 hq
    have e : (viewTwo Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
    rw [e, ax] at h1
    exact hint k (by linarith) h2
  have hter : ¬ (off : Fin 10) = terminal := by decide
  simp only [dispatchTwo, ite_eq_right hst, ite_eq_right h2, phaseOneTwo, phaseOne, hlv, hfb, hin, hter,
    false_and, and_false, ite_false, ite_true]
  exact Prod.ext hlv rfl

end View

/-! ## Transitions of the invariants -/

/-- `2 < pairGap F` for a nonempty pattern. -/
theorem two_lt_pairGap {F : Multiset P} (h : 0 < F.card) : 2 < pairGap F := by
  have : (0 : ℝ) < F.card := by exact_mod_cast h
  unfold pairGap
  linarith [div_pos two_pos this]

/-- **Somebody is not yet paired off**: otherwise the start would be mirror paired. -/
theorem Round.Geo.exists_out {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} (h : R.Geo F rule g) : ∃ i, i ∉ R.D := by
  by_contra hall
  push Not at hall
  choose σ hσ using fun i => (h.paired i (hall i)).2
  have hinv : ∀ i, σ (σ i) = i := fun i => h.fatStart.injective (ext2
    (by linarith [(hσ i).2.2, (hσ (σ i)).2.2]) (by rw [(hσ (σ i)).2.1, (hσ i).2.1]))
  refine h.noMirror ⟨R.L, ⟨σ, σ, hinv, hinv⟩, fun i he => ?_, hinv, fun i => (h.paired i (hall i)).1,
    fun i => ?_⟩
  · have he' : σ i = i := he
    have := (hσ i).2.2
    rw [he'] at this
    exact (h.paired i (hall i)).1 (by linarith)
  · refine ext2 ?_ ?_
    · show R.p (σ i) 0 = 2 * R.L - R.p i 0
      linarith [(hσ i).2.2]
    · exact (hσ i).2.1

/-- **Start**: at the end of Phase 1 the two terminal robots are the eyes of the first round. -/
theorem exists_eyeInv_of_boundary {n : ℕ} {F : Multiset P} {rule : Rule n} {g : GS n (Fin 10)}
    (h : TwoBoundary F rule g) (hf : Fresh g) :
    ∃ R : Round n, R.EyeInv F rule g := by
  obtain ⟨⟨a, b, hab, hx, ha, hb, hfar, col, hcol, hlt⟩, hmir, hfat, hpend⟩ := h
  rw [pendingNoops_iff] at hpend
  -- the lower one of the two is called `a`
  wlog hlow : g.pos a 0 < g.pos b 0 generalizing a b
  · refine this b a hab.symm hx.symm hb ha (fun i h1 h2 => by rw [← hx]; exact hfar i h2 h1)
      (fun i h1 h2 => ?_) ?_
    · rw [hlt i h2 h1]
      exact if_congr ⟨fun h j h3 h4 => h j h4 h3, fun h j h3 h4 => h j h4 h3⟩ rfl rfl
    · refine lt_of_le_of_ne (not_lt.1 hlow) fun he => ?_
      exact hab (hfat.injective (ext2 he.symm hx))
  have hD : ∀ i, i ∉ ({a, b} : Finset (Fin n)) ↔ i ≠ a ∧ i ≠ b := fun i => by simp
  have hcard : ((({a, b} : Finset (Fin n)).card : ℕ) : ℝ) = 2 := by
    rw [Finset.card_pair hab]; norm_num
  let R : Round n := ⟨g.pos, (g.pos a 0 + g.pos b 0) / 2, g.pos a 1, {a, b}, a, b⟩
  have hNext : ∀ i, i ≠ a → i ≠ b → (R.Next i ↔ ∀ j, j ≠ a → j ≠ b → g.pos i 1 ≤ g.pos j 1) :=
    fun i h1 h2 => ⟨fun h j h3 h4 => h.2 j ((hD j).2 ⟨h3, h4⟩),
      fun h => ⟨(hD i).2 ⟨h1, h2⟩, fun j hj => h j ((hD j).1 hj).1 ((hD j).1 hj).2⟩⟩
  have hltR : ∀ i, i ∉ R.D → g.lt i = if R.Next i then col else off := fun i hi => by
    obtain ⟨h1, h2⟩ := (hD i).1 hi
    rw [hlt i h1 h2]; exact if_congr (hNext i h1 h2).symm rfl rfl
  have hE : ∀ e f, R.Eyes e f → g.lt e = terminal ∧ (e = a ∨ e = b) := by
    rintro e f (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ⟨ha, Or.inl rfl⟩
    · exact ⟨hb, Or.inr rfl⟩
  refine ⟨R, ⟨⟨hfat, hf, hfat, hmir, by simp [R], by simp [R], ?_, ?_, fun _ => rfl,
    ?_, rfl, hx.symm, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show g.pos a 0 < (g.pos a 0 + g.pos b 0) / 2; linarith
  · show g.pos a 0 + g.pos b 0 = 2 * ((g.pos a 0 + g.pos b 0) / 2); ring
  · intro i hi
    show g.pos i 0 ≠ (g.pos a 0 + g.pos b 0) / 2 ∧ ∃ j ∈ ({a, b} : Finset (Fin n)),
      g.pos j 1 = g.pos i 1 ∧ g.pos i 0 + g.pos j 0 = 2 * ((g.pos a 0 + g.pos b 0) / 2)
    rcases (by simpa [R] using hi : i = a ∨ i = b) with rfl | rfl
    · exact ⟨fun h => by linarith, b, by simp, hx.symm, by ring⟩
    · exact ⟨fun h => by linarith, a, by simp, hx, by ring⟩
  · intro i hi h1 h2
    rcases (by simpa [R] using hi : i = a ∨ i = b) with rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
  · intro i hi j hj hij
    exfalso
    have hc : ∀ k ∈ R.D, g.pos k 1 = g.pos a 1 := fun k hk => by
      rcases (by simpa [R] using hk : k = a ∨ k = b) with rfl | rfl
      · rfl
      · exact hx.symm
    rw [hc i hi, hc j hj] at hij; exact lt_irrefl _ hij
  · exact Or.inl fun i hi => by simpa [R] using hi
  · intro i hi
    obtain ⟨h1, h2⟩ := (hD i).1 hi
    show g.pos a 1 + pairGap F + gapD F ≤ g.pos i 1 + (1 + 1 / (F.card : ℝ)) *
      ((({a, b} : Finset (Fin n)).card : ℕ) : ℝ)
    rw [hcard]
    have := hfar i h1 h2
    have e : pairGap F = (1 + 1 / (F.card : ℝ)) * 2 := by unfold pairGap; ring
    linarith
  · intro e f hef
    obtain ⟨h1, -⟩ := hE e f hef
    have hh := (hpend e).1.trans h1
    refine ⟨(hpend e).2, Or.inl ⟨h1, Or.inl hh⟩, fun _ i hi => by simpa [R] using hi, ?_, ?_, ?_, ?_⟩
    all_goals intro h; rw [hh] at h; exact absurd h (by decide)
  · exact fun i _ => ⟨rfl, (hpend i).2⟩
  · intro i hi
    have hl := hltR i hi
    rw [(hpend i).1]
    rcases hcol with rfl | rfl
    · exact Or.inl (by simp [hl])
    · split_ifs at hl
      · exact Or.inr (Or.inl ⟨hl, Or.inl hl⟩)
      · exact Or.inl ⟨hl, Or.inl hl⟩
  · intro i hi h
    exfalso
    have hl := hltR i hi
    rw [(hpend i).1, or_self, hl] at h
    rcases hcol with rfl | rfl <;> split_ifs at h <;> exact absurd h (by decide)
  · intro i hi h
    refine ⟨?_, fun j hj => by simpa [R] using hj⟩
    by_contra hN
    rw [hltR i hi, ite_eq_right hN] at h; exact absurd h (by decide)
  · intro i hi h
    exfalso
    rw [(hpend i).1, hltR i hi] at h
    rcases hcol with rfl | rfl <;> split_ifs at h <;> exact absurd h (by decide)
  · exact fun _ _ => ⟨col, hcol, fun i hi => ⟨hltR i hi, (hpend i).1⟩⟩
  · rintro ⟨h, -⟩
    rw [show g.lt R.a = terminal from ha] at h; exact absurd h (by decide)

/-- **New round**: when both ends have arrived they are the eyes of the next round. -/
theorem Round.Walk.next {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (hn : F.card = n) (h : R.Walk F rule r s g)
    (hr : g.pos r 1 = R.X + pairGap F) (hs : g.pos s 1 = R.X + pairGap F) :
    (R.succ F r s).EyeInv F rule g := by
  have G := h.geo
  have hC : 2 < pairGap F := two_lt_pairGap (by rw [hn]; exact r.pos)
  have hrs : r ≠ s := fun he => by
    have := h.mirrorRS; rw [← he] at this; linarith [h.belowR]
  have hrD : r ∉ R.D := h.endR.1.1
  have hsD : s ∉ R.D := h.endS.1.1
  have hcol : R.p r 1 = R.p s 1 := le_antisymm (h.endR.1.2 s hsD) (h.endS.1.2 r hrD)
  have hmem : ∀ i, i ∈ (R.succ F r s).D ↔ i = r ∨ i = s ∨ i ∈ R.D := fun i => by simp [Round.succ]
  have hout : ∀ i, i ∉ (R.succ F r s).D → i ∉ R.D ∧ i ≠ r ∧ i ≠ s := fun i hi => by
    rw [hmem] at hi; push Not at hi; exact ⟨hi.2.2, hi.1, hi.2.1⟩
  have hold : ∀ i ∈ R.D, g.pos i 1 ≤ R.X ∧ g.lt i = move ∧ heldLight rule g i = move ∧
      heldDest rule g i = g.pos i := fun i hi => by
    by_cases h1 : i = R.a
    · subst h1; exact ⟨G.eyeA.le, h.eye _ (Or.inl rfl)⟩
    by_cases h2 : i = R.b
    · subst h2; exact ⟨G.eyeB.le, h.eye _ (Or.inr rfl)⟩
    obtain ⟨h3, h4⟩ := G.old i hi h1 h2
    exact ⟨by linarith, h4⟩
  have hdest : ∀ q, q = r ∨ q = s → heldDest rule g q = g.pos q := fun q hq => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := h.walk q hq
    have hx : g.pos q 1 = R.X + pairGap F := by rcases hq with rfl | rfl <;> assumption
    exact ext2 (by rw [h1, G.height]) (by linarith)
  have hcard : (((R.succ F r s).D.card : ℕ) : ℝ) = R.D.card + 2 := by
    have : (R.succ F r s).D.card = R.D.card + 2 := by
      show (insert r (insert s R.D)).card = _
      rw [Finset.card_insert_of_notMem (by simp [hrs, hrD]), Finset.card_insert_of_notMem hsD]
    rw [this]; push_cast; ring
  refine ⟨⟨G.fat, G.fresh, G.fatStart, G.noMirror, by simp [Round.succ], by simp [Round.succ],
    h.belowR, h.mirrorRS, G.height, ?_, hr, hs, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show R.p i 0 ≠ R.L ∧ ∃ j ∈ (R.succ F r s).D, R.p j 1 = R.p i 1 ∧ R.p i 0 + R.p j 0 = 2 * R.L
    rcases (hmem i).1 hi with rfl | rfl | hi
    · exact ⟨h.belowR.ne, s, (hmem s).2 (Or.inr (Or.inl rfl)), hcol.symm, h.mirrorRS⟩
    · exact ⟨fun he => by linarith [h.mirrorRS, h.belowR], r, (hmem r).2 (Or.inl rfl), hcol, by
        linarith [h.mirrorRS]⟩
    · obtain ⟨h1, j, hj, h2⟩ := G.paired i hi
      exact ⟨h1, j, (hmem j).2 (Or.inr (Or.inr hj)), h2⟩
  · intro i hi h1 h2
    rcases (hmem i).1 hi with rfl | rfl | hi
    · exact absurd rfl h1
    · exact absurd rfl h2
    · obtain ⟨h3, h4⟩ := hold i hi
      exact ⟨by show _ ≤ R.X + pairGap F; linarith, h4⟩
  · intro i hi j hj hij
    have hx : ∀ k, k = r ∨ k = s → g.pos k 1 = R.X + pairGap F := by
      rintro k (rfl | rfl) <;> assumption
    rcases (or_assoc.2 ((hmem i).1 hi)) with hi | hi <;>
      rcases (or_assoc.2 ((hmem j).1 hj)) with hj | hj
    · rw [hx i hi, hx j hj] at hij; exact absurd hij (lt_irrefl _)
    · rw [hx i hi] at hij; linarith [(hold j hj).1]
    · rw [hx j hj]; linarith [(hold i hi).1]
    · exact G.gaps i hi j hj hij
  · exact Or.inr ⟨R.a, (hmem _).2 (Or.inr (Or.inr G.memA)), by
      show _ = R.X + pairGap F; rw [G.eyeA]⟩
  · intro i hi
    have := G.room i (hout i hi).1
    show R.X + pairGap F + pairGap F + gapD F ≤ R.p i 1 + _
    rw [hcard]
    have e : pairGap F = (1 + 1 / (F.card : ℝ)) * 2 := by unfold pairGap; ring
    linarith
  · intro e f hef
    have he : e = r ∨ e = s := by
      rcases hef with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    obtain ⟨h1, h2, -⟩ := h.walk e he
    refine ⟨hdest e he, Or.inr (Or.inl ⟨h1, Or.inl h2⟩), ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h1] at h; exact absurd h (by decide)
    all_goals intro h; rw [h2] at h; exact absurd h (by decide)
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := hout i hi
    exact ⟨(h.rest i h1 h2 h3).1, (h.rest i h1 h2 h3).2.1⟩
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := hout i hi
    exact Or.inl ⟨(h.rest i h1 h2 h3).2.2.1, Or.inl (h.rest i h1 h2 h3).2.2.2⟩
  · intro i hi hc
    obtain ⟨h1, h2, h3⟩ := hout i hi
    rw [(h.rest i h1 h2 h3).2.2.1, (h.rest i h1 h2 h3).2.2.2] at hc
    exact absurd hc (by decide)
  · intro i hi hc
    obtain ⟨h1, h2, h3⟩ := hout i hi
    rw [(h.rest i h1 h2 h3).2.2.1] at hc; exact absurd hc (by decide)
  · intro i hi hc
    obtain ⟨h1, h2, h3⟩ := hout i hi
    rw [(h.rest i h1 h2 h3).2.2.2] at hc; exact absurd hc (by decide)
  · intro hc
    rw [show g.lt (R.succ F r s).a = ready from (h.walk r (Or.inl rfl)).1] at hc
    exact absurd hc (by decide)
  · rintro ⟨hc, -⟩
    rw [show g.lt (R.succ F r s).a = ready from (h.walk r (Or.inl rfl)).1] at hc
    exact absurd hc (by decide)

/-! ## The assembly -/

/-- The six facts about runs. -/
structure PhaseTwoFacts : Prop where
  eyeStep : EyeStep
  eyeProgress : EyeProgress
  walkStep : WalkStep
  walkProgress : WalkProgress
  switchStep : SwitchStep
  switchProgress : SwitchProgress

/-- A state of Phase 2 before the leader boundary. -/
def PhaseTwoInv {n : ℕ} (F : Multiset P) (rule : Rule n) (g : GS n (Fin 10)) : Prop :=
  (∃ R : Round n, R.EyeInv F rule g) ∨ (∃ (R : Round n) (r s : Fin n), R.WalkInv F rule r s g) ∨
    ∃ h e X o, SwitchInv F rule h e X o g

/-- The last time at which an invariant that is not kept for ever still holds. -/
theorem exists_last {Q : ℕ → Prop} {t : ℕ} (h0 : Q t) (h : ¬ ∀ k, Q (k + t)) :
    ∃ s ≥ t, Q s ∧ ¬ Q (s + 1) := by
  by_contra hc
  push Not at hc
  refine h fun k => ?_
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [Nat.add_right_comm]; exact hc _ (by omega) ih

section Assembly

variable {s2 : PatternRule} {F : Multiset P} {n : ℕ} {g : ℕ → GS n (Fin 10)}
  {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}

/-- One event keeps `PhaseTwoInv` or gives the leader boundary, swept collision free. -/
theorem PhaseTwoFacts.step (H : PhaseTwoFacts) (hn : F.card = n) (h3 : 3 ≤ n)
    (hR : FatRun (ruleTwo s2 F n) g fr tr ev) (hfr : OneAxisUnit fr) (t : ℕ)
    (h : PhaseTwoInv F (ruleTwo s2 F n) (g t)) :
    SweptFree .touchAllowed (g t).pos (g (t + 1)).pos ∧
      (PhaseTwoInv F (ruleTwo s2 F n) (g (t + 1)) ∨
        LeaderBoundary (ruleTwo s2 F n) (g (t + 1))) := by
  rw [hR.step t]
  rcases h with ⟨R, h⟩ | ⟨R, r, s, h⟩ | ⟨h', e, X, o, h⟩
  · obtain ⟨h1, h2 | h2 | h2⟩ := H.eyeStep s2 F n hn h3 R _ (fr t) (tr t) (ev t) (hfr t) h
    · exact ⟨h1, Or.inl (Or.inl ⟨R, h2⟩)⟩
    · exact ⟨h1, Or.inl (Or.inr (Or.inl ⟨R, h2⟩))⟩
    · exact ⟨h1, Or.inl (Or.inr (Or.inr h2))⟩
  · obtain ⟨h1, h2⟩ := H.walkStep s2 F n hn h3 R r s _ (fr t) (tr t) (ev t) (hfr t) h
    refine ⟨h1, Or.inl ?_⟩
    by_cases hf : (eventTwo (ruleTwo s2 F n) (g t) (fr t) (tr t) (ev t)).pos r 1 =
        R.X + pairGap F ∧ (eventTwo (ruleTwo s2 F n) (g t) (fr t) (tr t) (ev t)).pos s 1 =
        R.X + pairGap F
    · exact Or.inl ⟨_, h2.next hn hf.1 hf.2⟩
    · exact Or.inr (Or.inl ⟨R, r, s, h2, hf⟩)
  · obtain ⟨h1, h2 | h2⟩ := H.switchStep s2 F n hn h3 h' e X o _ (fr t) (tr t) (ev t) (hfr t) h
    · exact ⟨h1, Or.inl (Or.inr (Or.inr ⟨h', e, X, o, h2⟩))⟩
    · exact ⟨h1, Or.inr h2⟩

/-- A `switchOff` robot leads to the leader boundary. -/
theorem PhaseTwoFacts.of_switch (H : PhaseTwoFacts) (hn : F.card = n) (h3 : 3 ≤ n)
    (hR : FatRun (ruleTwo s2 F n) g fr tr ev) (hfr : OneAxisUnit fr) {t : ℕ}
    (h : ∃ h e X o, SwitchInv F (ruleTwo s2 F n) h e X o (g t)) :
    ∃ t', LeaderBoundary (ruleTwo s2 F n) (g t') := by
  obtain ⟨h', e, X, o, h⟩ := h
  obtain ⟨u, -, h1, h2⟩ := exists_last (Q := fun t => SwitchInv F (ruleTwo s2 F n) h' e X o (g t)) h
    (H.switchProgress s2 F n hn h3 h' e X o _ _ _ _ (isRun_shift hR t) (oneAxisUnit_shift hfr t))
  have := (H.switchStep s2 F n hn h3 h' e X o _ (fr u) (tr u) (ev u) (hfr u) h1).2
  rw [show eventTwo (ruleTwo s2 F n) (g u) (fr u) (tr u) (ev u) = g (u + 1) from
      (hR.step u).symm] at this
  exact ⟨u + 1, this.resolve_left h2⟩

/-- **Every round ends**: from the eyes of any round the leader boundary is reached.  Induction on
the number of robots that are not yet paired off. -/
theorem PhaseTwoFacts.of_eye (H : PhaseTwoFacts) (hn : F.card = n) (h3 : 3 ≤ n)
    (hR : FatRun (ruleTwo s2 F n) g fr tr ev) (hfr : OneAxisUnit fr) :
    ∀ (m : ℕ) (R : Round n) (t : ℕ), n - R.D.card ≤ m → R.EyeInv F (ruleTwo s2 F n) (g t) →
      ∃ t', LeaderBoundary (ruleTwo s2 F n) (g t') := by
  intro m
  induction m with
  | zero =>
    intro R t hm h
    exfalso
    obtain ⟨i, hi⟩ := h.geo.exists_out
    have : R.D.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff (s := R.D) |>.2 fun he => hi (by rw [he]; exact Finset.mem_univ i))
    omega
  | succ m ih =>
    intro R t hm h
    obtain ⟨u, -, h1, h2⟩ := exists_last (Q := fun t => R.EyeInv F (ruleTwo s2 F n) (g t)) h
      (H.eyeProgress s2 F n hn h3 R _ _ _ _ (isRun_shift hR t) (oneAxisUnit_shift hfr t))
    have hu := (H.eyeStep s2 F n hn h3 R _ (fr u) (tr u) (ev u) (hfr u) h1).2
    rw [show eventTwo (ruleTwo s2 F n) (g u) (fr u) (tr u) (ev u) = g (u + 1) from
      (hR.step u).symm] at hu
    rcases hu.resolve_left h2 with ⟨r, s, hw⟩ | hw
    · obtain ⟨w, -, w1, w2⟩ := exists_last
        (Q := fun t => R.WalkInv F (ruleTwo s2 F n) r s (g t)) hw
        (H.walkProgress s2 F n hn h3 R r s _ _ _ _ (isRun_shift hR (u + 1))
          (oneAxisUnit_shift hfr (u + 1)))
      have hv := (H.walkStep s2 F n hn h3 R r s _ (fr w) (tr w) (ev w) (hfr w) w1).2
      rw [show eventTwo (ruleTwo s2 F n) (g w) (fr w) (tr w) (ev w) = g (w + 1) from
      (hR.step w).symm] at hv
      have hf : (g (w + 1)).pos r 1 = R.X + pairGap F ∧ (g (w + 1)).pos s 1 = R.X + pairGap F := by
        by_contra hf; exact w2 ⟨hv, hf⟩
      refine ih (R.succ F r s) (w + 1) ?_ (hv.next hn hf.1 hf.2)
      have : R.D.card < (R.succ F r s).D.card := Finset.card_lt_card
        ⟨fun i hi => by simp [Round.succ, hi], fun hs => hv.endR.1.1 (hs (by simp [Round.succ]))⟩
      omega
    · exact H.of_switch hn h3 hR hfr hw

end Assembly

/-- **Assembly**: the six facts about runs give `PhaseTwoTwo` with the rule `phaseTwoRule`. -/
theorem phaseTwoTwo_of (H : PhaseTwoFacts) : PhaseTwoTwo := by
  refine ⟨phaseTwoRule, fun s2 F n hn h3 g fr tr ev hR hfr hB hf => ?_⟩
  obtain ⟨R, h0⟩ := exists_eyeInv_of_boundary hB hf
  exact first_boundary (I := PhaseTwoInv F (ruleTwo s2 F n))
    (B := LeaderBoundary (ruleTwo s2 F n)) (Or.inl ⟨R, h0⟩) hB.2.2.1
    (fun t h _ => H.step hn h3 hR hfr t h) (H.of_eye hn h3 hR hfr _ R 0 le_rfl h0)

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
