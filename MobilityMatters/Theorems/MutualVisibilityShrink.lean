module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Mutual visibility with two colours under non-rigid SSYNC: `Shrink` collides

**Linkage to the survey (artifact audit, hub task 329).**  Class: a result in its own model (a
counterexample about one algorithm), no bridge, no user (only the root imports it).  Record:
`mutual-visibility/lights-ssync-nonrigid/result/DiLuna2017Mutual` (the *Shrink* algorithm); it
refutes that algorithm under a non-rigid SSYNC scheduler and is not a generated row
(`verify/survey/mutual-visibility.md`: "a counterexample about one algorithm, not a row").

This file formalises the explicit counterexample of the report
`proof/mutual-visibility-nonrigid.md` ("Mutual visibility with two colours under
non-rigid SSYNC: the algorithm *Shrink* collides"), namely its Section 4.1:

> **Theorem (Shrink does not solve Mutual Visibility under a non-rigid SSYNC scheduler).**
> For every `δ > 0` there is an execution of Algorithm 1, under a non-rigid SSYNC scheduler
> with that `δ`, in which:
> - two robots collide;
> - all robots then terminate while two of them still share a point.

The execution has four robots, with all lights *Off* and distinct positions initially.
The internal robot's "any edge" choice is resolved by the **nearest midpoint** rule, which
is the rule the same paper uses in its Algorithm 2 (line 41, p. 26: "it always chooses the
closest of such midpoints"); the report shows that the same execution works for every
frame-dependent choice that the adversary can force.  The adversary interrupts exactly one
move, and the interruption happens at the midpoint of the path of the internal robot.

The referee report `proof/mutual-visibility-nonrigid-review.md` replayed the execution
independently, in exact rational arithmetic (`search/mutual-visibility-nonrigid/review/replay.py`
and `aftermath.py`), and added the *aftermath* (correction C6): two rounds after the
collision all four robots have terminated, with two of them still on one point.  This file
formalises the replay **and** the aftermath.

## The model

The model is the one of the report (Section 1), which follows Di Luna, Flocchini, Gan
Chaudhuri, Poloni, Santoro and Viglietta, *Mutual visibility by luminous robots without
collisions*, Information and Computation 254 (2017), Sections 2.1–2.2.

* **The plane.**  The report's counterexample is an *exact rational* computation, so the
  model of this file is the **rational plane** `QPt := Q × Q`, where `Q` is the exact
  rational arithmetic of this file.  The arithmetic is implemented over `ℤ` and not over
  Mathlib's `ℚ`, because the operations of `Rat` are *irreducible* and the kernel
  therefore cannot compute with them; the order of `Q` is the usual one
  (`Q.lt_iff`), and the numbers of the counterexample are the numbers of the report.
  The real plane of `MobilityMatters.Plane` (`Plane.P`) is recovered in
  `Survey/MutualVisibility/ShrinkCounterexample.lean` by `toPlane`, and the failure of the task
  is stated there in the terms of the survey's own goal
  (`Survey.MutualVisibility.GoalTerminating`).
* **Robots.**  `n` anonymous point robots, each with a persistent light of **two colours**
  (`off`, the colour of every light at the start, and `vertex`, the colour a robot sets
  when it becomes a vertex of the convex hull).  Apart from the light the robots are
  oblivious, and they do not know `n`.
* **Visibility.**  Unlimited range but **obstructed**: robot `r` sees robot `s` when no
  third robot lies on the segment `rs` (`sees`).  The report's wording ("the *closed*
  segment") and the referee's convention (only a robot *strictly between* `r` and `s`
  hides it; a robot standing on `r`'s own point is seen or not) are both recorded, in
  `Occlusion`, and the counterexample is proved under all three conventions.
* **The scheduler.**  SSYNC: in each round the adversary activates a non-empty set of
  robots, fairly; the active robots all look at the configuration at the *start* of the
  round, compute, set their lights and move, all before the next round (`Round`,
  `runRound`).
* **Non-rigid moves.**  There is a constant `δ > 0`, chosen by the adversary once and for
  all and **not known** to the robots.  A moving robot travels straight towards its
  destination and may be stopped anywhere on the segment, provided it has travelled at
  least `min(δ, length of the segment)` (`legalMove`).
* **The algorithm.**  Algorithm 1 (*Shrink*) of [DiLuna2017Mutual] is transcribed in
  `shrinkStep`: lines 7–21 (a vertex of the hull sets its light to *Vertex*, terminates
  when every robot it sees shows *Vertex*, and otherwise moves to the midpoint of `u` and
  `v`, where `u` is the visible robot of smallest level and `v = γ b`), and line 22 (the
  lone internal robot moves to the midpoint of an edge of the hull).  The case of line 4
  (three robots in a row) is not exercised by the counterexample and is not formalised:
  the robot then does not move.
* **The goal.**  Mutual Visibility: from any configuration of distinct points, reach in
  finite time a configuration with `n` **distinct positions** and no three robots
  collinear, and then terminate.

## The proof, in outline

1. **The rule table.**  `shrinkStep` is the transcription of Algorithm 1; the geometric
   primitives it uses (the convex hull by the monotone chain algorithm, the level of a
   point with respect to a vertex, the tie rule of line 19) are `convexHull`, `shrinkU`.
   The convex hulls of the three configurations of the counterexample are certified
   geometrically by `hull_round0`, `hull_round1` and `hull_after`.
2. **The execution.**  `cfg0 … cfg4` are the five configurations of the report,
   `roundPlan` is the adversary's plan (which robots are activated, the handedness of
   their frame, and where they stop) and `conf` is the resulting run; `theExecution` is
   the corresponding `Execution`.
3. **The four rounds.**  `round0_destinations` (the three vertices make the default
   move to `(2P+P'+P'')/4`), `round1_C_destination` and `round1_Q_destination` (the
   destinations of the second round), `round2_Q_terminates` and `round3_terminate` (the
   terminations), and `conf_round1 … conf_round4` (the configurations of the rounds).
   The numbers of the report are checked in `round1_levels` (the level of `Q` is `1/2`),
   `round1_tie` (line 19 fires), `round1_midpoint_distances` (the squared distances
   `13/160`, `193/160` and `13/10`) and `interruption_point` (the interruption happens at
   the midpoint of the path).
4. **The execution is legal.**  `theExecution_nonRigid`: every round activates a non-empty
   set of robots, the scheduler is fair, and every move is non-rigid (the single
   interruption is at the midpoint of the path of the internal robot, at distance
   `√(13/640)` from its start, so it is legal for every `δ` with `δ² ≤ 13/640`).
5. **The collision.**  `collision`: at the end of the first round the robot `C` and the
   robot `Q` occupy the same point `(297/80, 261/80)`.
6. **The aftermath.**  `allTerminated`: two rounds later all four robots have terminated,
   with `C` and `Q` still on one point.
7. **The failure of the task.**  `not_mutual_visibility`: the run does not have `n`
   distinct positions, so it does not satisfy the goal of the family; the same is stated
   in the real plane, in the terms of `Survey.MutualVisibility.GoalTerminating`
   (`not_goalTerminating_plane`, in `Survey/MutualVisibility/ShrinkCounterexample.lean`).
8. **The theorem.**  `shrink_collides_under_nonrigid_ssync` gathers the legality, the
   collision and the aftermath.

**What is not formalised.**  The report's remark "any `δ`" — that the execution works for
every `δ > 0`, because the configuration can be scaled — is not formalised: the
similarity-invariance of the algorithm (which would be needed) is not proved here.  The
execution is proved legal for every `δ` with `δ² ≤ 13/640`, and the scaling argument of
the report extends it to every `δ > 0`.  The case of line 4 of the algorithm (three
robots in a row) is not exercised by the counterexample and is not formalised.

## Correspondence

| human proof (report `proof/mutual-visibility-nonrigid.md`) | Lean declaration | status |
|---|---|---|
| §1: the model: the plane, point robots, lights of two colours, obstructed visibility, SSYNC, non-rigid moves with `δ` | `Q`, `QPt`, `Robot`, `Colour`, `Occlusion`, `sees`, `Round`, `Execution`, `legalMove`, `NonRigid` | proved |
| §1: the rule table of Algorithm 1 (*Shrink*), lines 4–22 | `shrinkStep`, `shrinkU`, `convexHull`, `strictlyInside`, `nearestEdgeMidpoint` | proved (line 4 not exercised) |
| §4.1: the initial configuration `C = (0,0)`, `A = (10,0)`, `B = (3,9)`, `Q = (19/5, 63/20)`, all lights *Off* | `cfg0`, `cPos`, `aPos`, `bPos`, `qPos` | proved |
| §4.1: `Q` is the lone internal robot of the first round | `hull_round0` | proved |
| §4.1, Round 0: `C`, `A`, `B` are strict vertices, set *Vertex*, and make the default move to `(2P+P'+P'')/4` | `conf_round1`, `round0_destinations` | proved |
| §4.1, Round 1: `Q` is the lone internal robot and heads for the midpoint of the edge `C₁B₁`, `M = (29/8, 27/8)` | `hull_round1`, `round1_Q_destination`, `round1_midpoint_distances` | proved |
| §4.1, Round 1: the level of `Q` with respect to `C₁` is `1/2`, line 19 fires, and `C₁` moves to `(297/80, 261/80)` | `round1_C_destination`, `round1_levels`, `round1_tie` | proved |
| §4.1: the adversary interrupts `Q` at the midpoint of its path, which is `(297/80, 261/80)`, at distance `√(13/640)` | `interruption_point`, `interruption_distance`, `round1_legal_Q` | proved |
| §4.1: **the collision**: `C` and `Q` occupy the same point at the end of round 1 | `collision` | proved |
| §4.1, Remarks: the two robots that collide show different colours | `collision_lights` | proved |
| §4.1, Aftermath (C6): round 2, `Q` terminates; round 3, `C`, `A`, `B` terminate | `conf_round3`, `conf_round4`, `round2_Q_terminates`, `round3_terminate`, `allTerminated` | proved |
| §4.1: all four robots have terminated with two of them on one point, so Mutual Visibility fails | `not_mutual_visibility`, `not_goalTerminating_plane` | proved |
| §4.1: the execution is a legal non-rigid SSYNC execution | `theExecution`, `theExecution_nonRigid` | proved (for every `δ` with `δ² ≤ 13/640`) |
| §4.1, "Any `δ`": the execution works for every `δ > 0`, because the configuration can be scaled | the scaling argument is **not formalised** | not formalised |
| §4.1, Remarks: the same execution works under both readings of line 19 (the literal Euclidean one and the intended one) | `TieRule`, `round1_C_destination` (both readings) | proved |
| §4.1, Remarks: the same conclusion holds under the conventions about a robot on the observer's own point | `Occlusion` (three conventions), all the lemmas of the four rounds | proved |
| §4.2: the refinement of line 22 ("the patch") | — | not formalised |
| §4.3: the safety of the refined algorithm under non-rigid moves | — | not formalised |
| §4.4: what liveness needs | — | not formalised |
-/

namespace MobilityMatters.Theorems.MutualVisibilityShrink

/-! ## The model: the rational plane -/

/-- A **rational number** in reduced form: the numerator and the denominator, the
denominator being positive and the fraction being reduced.

The arithmetic of the counterexample is exact and rational, as the report's is.  It is
implemented over `ℤ` here, and not over Mathlib's `ℚ`, because the operations of `Rat`
are *irreducible*: the kernel cannot compute with them, and the whole counterexample
has to be *computed* in the kernel.  The order of `Q` is the usual order on the
rationals (`Q.lt_iff`), and the reduction makes the structural equality of two
rational numbers their semantic equality, which the computations rely on. -/
structure Q where
  /-- The numerator of the rational number. -/
  num : ℤ
  /-- The denominator of the rational number; it is positive. -/
  den : ℕ
  /-- The denominator is positive. -/
  den_pos : 0 < den
  deriving Repr

/-- Two rational numbers are equal when their numerators and their denominators are:
the positivity of the denominator and the reduction make this the semantic equality. -/
instance : DecidableEq Q := fun a b =>
  decidable_of_iff (a.num = b.num ∧ a.den = b.den) (by
    constructor
    · rintro ⟨h1, h2⟩
      cases a
      cases b
      simp_all
    · intro h
      cases a
      cases b
      simp_all)

/-- The rational number `num / den`, in reduced form.  The denominator `0` gives `0`. -/
def mkQ (num : ℤ) (den : ℕ) : Q :=
  if hden0 : den = 0 then ⟨0, 1, by norm_num⟩
  else
    let g := Nat.gcd num.natAbs den
    if g = 0 then ⟨0, 1, by norm_num⟩ else ⟨num / (g : ℤ), den / g, by
      have hden : 0 < den := Nat.pos_of_ne_zero hden0
      exact Nat.div_pos (Nat.gcd_le_right num.natAbs hden) (Nat.gcd_pos_of_pos_right num.natAbs hden)⟩

/-- The rational number `0`. -/
def Q.zero : Q := ⟨0, 1, by norm_num⟩

/-- The rational number `1`. -/
def Q.one : Q := ⟨1, 1, by norm_num⟩

/-- The rational number `1/2`. -/
def Q.half : Q := ⟨1, 2, by norm_num⟩

/-- The sum of two rational numbers. -/
def Q.add (a b : Q) : Q := mkQ (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) (a.den * b.den)

/-- The difference of two rational numbers. -/
def Q.sub (a b : Q) : Q := mkQ (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) (a.den * b.den)

/-- The product of two rational numbers. -/
def Q.mul (a b : Q) : Q := mkQ (a.num * b.num) (a.den * b.den)

/-- The opposite of a rational number. -/
def Q.neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

/-- The quotient of two rational numbers; `a / 0 = 0`. -/
def Q.div (a b : Q) : Q :=
  if b.num = 0 then ⟨0, 1, by norm_num⟩
  else if 0 < b.num then mkQ (a.num * (b.den : ℤ)) (a.den * b.num.natAbs)
  else mkQ (-(a.num * (b.den : ℤ))) (a.den * (-b.num).natAbs)

/-- `a < b`, in the usual order of the rational numbers (the denominators are
positive, so the comparison is the cross-multiplication). -/
def Q.lt (a b : Q) : Prop := a.num * (b.den : ℤ) < b.num * (a.den : ℤ)

/-- `a ≤ b`, in the usual order of the rational numbers. -/
def Q.le (a b : Q) : Prop := a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)

/-- The order of `Q` is decidable. -/
instance (a b : Q) : Decidable (Q.lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : ℤ) < b.num * (a.den : ℤ)))

/-- The order of `Q` is decidable. -/
instance (a b : Q) : Decidable (Q.le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)))

/-- The order of `Q` is the usual order of the rationals: `a / b < c / d` iff
`a * d < c * b`, for positive denominators. -/
theorem Q.lt_iff (a b : Q) :
    Q.lt a b ↔ (a.num : ℚ) * (b.den : ℤ) < (b.num : ℚ) * (a.den : ℤ) := by
  rw [Q.lt]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The **rational plane**: the counterexample of the report is an exact rational
computation, so the plane of the model is the rational one. -/
abbrev QPt := Q × Q

/-- The difference of two points of the rational plane. -/
def sub (p q : QPt) : QPt := (p.1.sub q.1, p.2.sub q.2)

/-- The sum of two points of the rational plane. -/
def add (p q : QPt) : QPt := (p.1.add q.1, p.2.add q.2)

/-- The scalar multiple of a point of the rational plane. -/
def smul (k : Q) (p : QPt) : QPt := (k.mul p.1, k.mul p.2)

/-- The **midpoint** of two points of the rational plane. -/
def mid (p q : QPt) : QPt := ((p.1.add q.1).mul Q.half, (p.2.add q.2).mul Q.half)

/-- The **cross product** of two vectors of the rational plane: it is positive when the
second vector is to the left of the first one. -/
def cross (u v : QPt) : Q := (u.1.mul v.2).sub (u.2.mul v.1)

/-- The **dot product** of two vectors of the rational plane. -/
def dot (u v : QPt) : Q := (u.1.mul v.1).add (u.2.mul v.2)

/-- The **squared distance** between two points of the rational plane.  The model uses
the squared distance because `δ` is compared with the distance travelled by an
interrupted robot, and the squared distance keeps every number rational. -/
def distSq (p q : QPt) : Q := dot (sub p q) (sub p q)

/-- The point `p` lies on the **closed segment** from `a` to `b`: the obstruction rule
of [DiLuna2017Mutual] (§2.1: robot `r` sees robot `s` if and only if no third robot
lies on the closed segment `rs`). -/
def onSegP (a b p : QPt) : Prop :=
  cross (sub b a) (sub p a) = Q.zero ∧ Q.le (dot (sub p a) (sub p b)) Q.zero

/-- The **computable** version of `onSegP`: the algorithm of `Shrink` tests the
occlusion, so the test must be decidable. -/
def onSeg (a b p : QPt) : Bool :=
  decide (cross (sub b a) (sub p a) = Q.zero) && decide (Q.le (dot (sub p a) (sub p b)) Q.zero)

/-- The obstruction rule is decidable. -/
instance (a b p : QPt) : Decidable (onSegP a b p) :=
  inferInstanceAs (Decidable
    (cross (sub b a) (sub p a) = Q.zero ∧ Q.le (dot (sub p a) (sub p b)) Q.zero))

/-- The computable test `onSeg` decides the obstruction rule `onSegP`. -/
theorem onSeg_iff {a b p : QPt} : onSeg a b p = true ↔ onSegP a b p := by
  simp [onSeg, onSegP]

/-! ## Lists of points -/

/-- Whether the point `p` occurs in the list `l`. -/
def memPt (p : QPt) : List QPt → Bool
  | [] => false
  | q :: qs => decide (p = q) || memPt p qs

/-- The index of the first occurrence of the point `p` in the list `l` (`l.length` when
there is none). -/
def indexOfPt (p : QPt) : List QPt → ℕ
  | [] => 0
  | q :: qs => if decide (p = q) then 0 else indexOfPt p qs + 1

/-- The `n`-th point of the list `l` (the origin when the list is too short). -/
def getPt : List QPt → ℕ → QPt
  | [], _ => (Q.zero, Q.zero)
  | p :: _, 0 => p
  | _ :: ps, n + 1 => getPt ps n

/-- The **lexicographic** comparison of two points of the rational plane. -/
def lexLe (p q : QPt) : Bool :=
  if Q.lt p.1 q.1 then true else if Q.lt q.1 p.1 then false else decide (Q.le p.2 q.2)

/-- Insert a point into a list sorted by `le`. -/
def insertPt (le : QPt → QPt → Bool) (p : QPt) : List QPt → List QPt
  | [] => [p]
  | q :: qs => if le p q then p :: q :: qs else q :: insertPt le p qs

/-- The points of the list, sorted lexicographically. -/
def sortPts : List QPt → List QPt
  | [] => []
  | p :: ps => insertPt lexLe p (sortPts ps)

/-- The list without its repetitions; the list must be sorted. -/
def dedupPts : List QPt → List QPt
  | [] => []
  | p :: ps => match ps with
    | q :: _ => if decide (q = p) then dedupPts ps else p :: dedupPts ps
    | [] => [p]

/-! ## The convex hull -/

/-- The three points `a`, `b`, `p` do not make a left turn: this is the condition under
which the monotone chain algorithm removes the middle point. -/
def rightTurn (a b p : QPt) : Bool := decide (Q.le (cross (sub b a) (sub p a)) Q.zero)

/-- Remove the top of the stack of the monotone chain algorithm while the last three
points do not make a left turn.  The stack is stored with its top at the head. -/
def popStack : Nat → QPt → List QPt → List QPt
  | 0, _, stack => stack
  | _fuel + 1, _p, [] => []
  | fuel + 1, p, b :: rest => match rest with
    | a :: _ => if rightTurn a b p then popStack fuel p rest else b :: rest
    | [] => b :: rest

/-- The **lower hull** of a sorted list of points, from left to right.  The stack is
stored with its top at the head. -/
def lowerHullAux : Nat → List QPt → List QPt → List QPt
  | 0, stack, _ => stack.reverse
  | _fuel + 1, stack, [] => stack.reverse
  | fuel + 1, stack, p :: ps =>
    lowerHullAux fuel (p :: popStack (stack.length + 1) p stack) ps

/-- The lower hull of a sorted list of points. -/
def lowerHull (pts : List QPt) : List QPt := lowerHullAux (pts.length + 2) [] pts

/-- The **convex hull** of a list of points: its strict vertices, in counterclockwise
order.  This is the monotone chain algorithm; the report's counterexample only needs it
on three configurations, where its values are certified by `hull_round0`, `hull_round1`
and `hull_after` (each of which says both what the routine returns and that the result
is the geometrically correct hull). -/
def convexHull (pts : List QPt) : List QPt :=
  let sorted := dedupPts (sortPts pts)
  match sorted with
  | [] => []
  | [_] => sorted
  | [_ , _] => sorted
  | _ => (lowerHull sorted).dropLast ++ (lowerHull sorted.reverse).dropLast

/-- The point `p` lies **strictly inside** the convex polygon `poly`, whose vertices are
given in counterclockwise order.  This is the test of line 22 of `Shrink` ("`r*` is in
the interior of `H`"). -/
def strictlyInside (poly : List QPt) (p : QPt) : Bool :=
  let n := poly.length
  decide (3 ≤ n) && (List.range n).all fun k =>
    decide (Q.lt Q.zero (cross (sub (getPt poly ((k + 1) % n)) (getPt poly k)) (sub p (getPt poly k))))

/-- The midpoints of the edges of the convex polygon `poly` (vertices counterclockwise). -/
def edgeMidpoints (poly : List QPt) : List QPt :=
  let n := poly.length
  (List.range n).map fun k => mid (getPt poly k) (getPt poly ((k + 1) % n))

/-- The midpoint of the edge of the convex polygon `poly` that is **nearest** to the
point `p`: the resolution of "the midpoint of *any* edge of `H`" (line 22) used by the
paper's own Algorithm 2 (line 41, p. 26: "it always chooses the closest of such
midpoints"), and the one for which the report's counterexample is verified. -/
def nearestEdgeMidpoint (poly : List QPt) (p : QPt) : QPt :=
  match edgeMidpoints poly with
  | [] => p
  | m :: ms => ms.foldl (fun best m => if Q.lt (distSq m p) (distSq best p) then m else best) m

/-! ## The robots, their lights, and what they see -/

/-- The two colours of the light of `Shrink`: `off`, the colour of every light at the
start of the execution, and `vertex`, the colour a robot sets when it becomes a vertex
of the convex hull of the robots it sees. -/
inductive Colour where
  | off
  | vertex
  deriving DecidableEq, Repr

/-- The state of a robot: its position, the colour of its light, and whether it has
terminated.  A terminated robot stays still for ever, as the model of [DiLuna2017Mutual]
requires. -/
structure Robot where
  /-- The position of the robot. -/
  pos : QPt
  /-- The colour of the light of the robot. -/
  light : Colour
  /-- Whether the robot has terminated. -/
  terminated : Bool
  deriving DecidableEq, Repr

/-- A configuration of `n` robots. -/
abbrev Config (n : ℕ) := Fin n → Robot

/-- Two configurations are equal when they agree on every robot. -/
def ConfigEq {n : ℕ} (c c' : Config n) : Prop := ∀ i, c i = c' i

/-- The convention of [DiLuna2017Mutual] about **occlusion**.  The report quotes the
model as "robot `r` sees `s` if and only if no third robot lies on the closed segment
`rs`", while the referee plays with two conventions for a robot standing on the
observer's own point.  All three are recorded, and the counterexample of the report is
proved under all of them. -/
inductive Occlusion where
  /-- The literal reading of the report: the **closed** segment `rs` hides `s`, so a
  robot standing on `r`'s own point hides every other robot from `r`; two robots on one
  point see each other, since the segment between them is a single point. -/
  | closedSegment : Occlusion
  /-- The referee's reading, with a robot standing on the observer's own point **seen**:
  only a robot *strictly between* `r` and `s` hides `s`. -/
  | betweenSeen : Occlusion
  /-- The referee's reading, with a robot standing on the observer's own point **not
  seen**: only a robot *strictly between* `r` and `s` hides `s`. -/
  | betweenHidden : Occlusion
  deriving DecidableEq, Repr

/-- The robots that `i` sees.  A robot `j` is seen when no third robot hides it, that is
when no third robot lies on the segment `i j`; the conventions are the ones of
`Occlusion`. -/
def sees {n : ℕ} (occ : Occlusion) (c : Config n) (i j : Fin n) : Bool :=
  if decide (i = j) then true
  else
    let same := decide ((c i).pos = (c j).pos)
    match occ with
    | .closedSegment =>
      if same then
        !(List.finRange n).any fun k =>
          decide (k ≠ i) && decide (k ≠ j) && decide ((c k).pos = (c i).pos)
      else
        !(List.finRange n).any fun k =>
          decide (k ≠ i) && decide (k ≠ j) && onSeg (c k).pos (c i).pos (c j).pos
    | .betweenSeen =>
      if same then true
      else
        !(List.finRange n).any fun k =>
          decide (k ≠ i) && decide (k ≠ j) && onSeg (c k).pos (c i).pos (c j).pos &&
            decide ((c k).pos ≠ (c i).pos) && decide ((c k).pos ≠ (c j).pos)
    | .betweenHidden =>
      if same then false
      else
        !(List.finRange n).any fun k =>
          decide (k ≠ i) && decide (k ≠ j) && onSeg (c k).pos (c i).pos (c j).pos &&
            decide ((c k).pos ≠ (c i).pos) && decide ((c k).pos ≠ (c j).pos)

/-! ## The rule table of `Shrink` (Algorithm 1 of [DiLuna2017Mutual]) -/

/-- The reading of **line 19** of `Shrink`, "if `α + β = γ` and `r` is closer to `b` than
`u` then `u ← r`".  The literal reading compares the Euclidean distances to `b`; the
intended reading (Fig. 1(a) of the paper) compares the distances to `v = γ b` along the
level-`γ` line.  The referee checks that the counterexample does not depend on the
reading. -/
inductive TieRule where
  /-- The literal reading of the paper: the Euclidean distance to `b`. -/
  | euclid : TieRule
  /-- The intended reading of the paper: the distance to `v = γ b` along the level-`γ`
  line. -/
  | alongV : TieRule
  deriving DecidableEq, Repr

/-- What a robot does in one round. -/
inductive Action where
  /-- The robot **terminates**: it has reached the configuration it was waiting for and
  stops for ever. -/
  | terminate : Action
  /-- The robot **moves** towards the given point, its destination; the adversary may
  stop it on the way (a non-rigid move). -/
  | moveTo (p : QPt) : Action
  /-- The robot does not move. -/
  | stay : Action
  deriving DecidableEq, Repr

/-- What a robot does in one round, and the colour of its light at the end of the round. -/
structure Step where
  /-- The action of the robot. -/
  action : Action
  /-- The colour of the light of the robot at the end of the round. -/
  light : Colour

/-- **Lines 12–19 of `Shrink`.**  Given the two hull neighbours `a` (counterclockwise)
and `b` (clockwise) of the vertex, the visible robot at the relative position `r`, and
the pair `(u, γ)` computed so far, this returns the pair after the scan of `r`: the
level of `r` is `α + β`, where `r = α a + β b`; when it is smaller than `γ` the robot
takes `u ← r` and `γ ← α + β`, and when it is equal to `γ` it takes `u ← r` only if `r`
is closer to the reference point than `u` (line 19). -/
def shrinkU (a b : QPt) (tie : TieRule) (r : QPt) (acc : QPt × Q) : QPt × Q :=
  let (u, γ) := acc
  let det := cross a b
  let lev := (cross r b).add (cross a r) |>.div det
  if Q.lt lev γ then (r, lev)
  else if lev = γ then
    let ref := match tie with
      | .euclid => b
      | .alongV => smul γ b
    if Q.lt (distSq r ref) (distSq u ref) then (r, γ) else (u, γ)
  else (u, γ)

/-- **Algorithm 1 (*Shrink*) of [DiLuna2017Mutual]**, as published, with the two
choices that the model leaves to the adversary or to the designer made explicit:

* `occ` is the convention about occlusion (see `Occlusion`);
* `tie` is the reading of line 19 (see `TieRule`);
* `mirrored` is the **handedness** of the local frame of the robot: the adversary
chooses the frames of the robots and may change them between rounds, and the
handedness decides which of the two hull neighbours is the counterclockwise one `a` and
which is the clockwise one `b`;
* the choice of "**any** edge" of line 22 is resolved by the nearest-midpoint rule
(`nearestEdgeMidpoint`), the rule the same paper uses in its Algorithm 2.

The robot `i` of the configuration `c` looks at the robots it sees (`sees`), computes
the convex hull `H` of their positions, and:

* if it is a **strict vertex** of `H` (lines 7–21): it sets its light to *Vertex*; if
every robot it sees shows *Vertex* it terminates; otherwise, when it sees more than two
robots, it computes `u` and `γ` by scanning the visible robots (lines 12–19), puts
`v = γ b` (line 20) and moves to the midpoint of `u` and `v` (line 21);
* if it is **inside** `H` and every other robot it sees shows *Vertex* (line 22): it
moves to the midpoint of an edge of `H`;
* otherwise it does not move.

The case of line 4 (three robots in a row, the hull is a segment) is not exercised by the
counterexample and is not formalised: the robot then does not move. -/
def shrinkStep {n : ℕ} (occ : Occlusion) (tie : TieRule) (c : Config n) (i : Fin n)
    (mirrored : Bool) : Step :=
  let V := (List.finRange n).filter fun j => sees occ c i j
  let H := convexHull (V.map fun j => (c j).pos)
  let me := (c i).pos
  if memPt me H then
    -- the robot is a strict vertex of the hull: lines 7–21
    let k := indexOfPt me H
    let m := H.length
    let a0 := sub (getPt H ((k + 1) % m)) me
    let b0 := sub (getPt H ((k + m - 1) % m)) me
    let a := if mirrored then b0 else a0
    let b := if mirrored then a0 else b0
    if V.all fun j => decide (j = i) || decide ((c j).light = .vertex) then
      -- every robot it sees shows *Vertex*: the robot terminates
      ⟨.terminate, .vertex⟩
    else if V.length > 2 then
      -- lines 12–21
      let (u, γ) :=
        V.foldl (fun acc j =>
            if decide (j = i) then acc
            else shrinkU a b tie (sub (c j).pos me) acc)
          (smul Q.half a, Q.half)
      let v := smul γ b
      ⟨.moveTo (add me (mid u v)), .vertex⟩
    else
      ⟨.stay, .vertex⟩
  else
    let allVertex := V.all fun j => decide (j = i) || decide ((c j).light = .vertex)
    if allVertex && strictlyInside H me then
      -- line 22: the lone internal robot moves to the midpoint of an edge of the hull
      ⟨.moveTo (nearestEdgeMidpoint H me), (c i).light⟩
    else
      ⟨.stay, (c i).light⟩

/-! ## The scheduler: SSYNC and non-rigid moves -/

/-- The adversary's plan for **one round**. -/
structure Round (n : ℕ) where
  /-- The robots the adversary activates: a non-empty set (SSYNC). -/
  active : Finset (Fin n)
  /-- The **handedness** of the local frame of each robot: the adversary chooses the
  frames of the robots and may change them between rounds, and the handedness decides
  which hull neighbour is the counterclockwise one. -/
  mirrored : Fin n → Bool
  /-- The point at which each robot stops at the end of the round. -/
  stop : Fin n → QPt

/-- The configuration at the end of a round.  A robot that has terminated stays still
for ever; a robot that is not activated keeps its state; an activated robot computes
its action from the configuration at the **start** of the round (SSYNC: the robots look
at the same instant), sets its light, is at the point where the adversary stops it, and
has terminated if and only if its action is `terminate`. -/
def runRound {n : ℕ} (occ : Occlusion) (tie : TieRule) (c : Config n) (r : Round n) : Config n :=
  fun i => if (c i).terminated then c i
    else if i ∈ r.active then
      let s := shrinkStep occ tie c i (r.mirrored i)
      ⟨r.stop i, s.light, decide (s.action = .terminate)⟩
    else c i

/-- The move of the robot `i` is **legal in the non-rigid model**: the robot stops on
the segment towards its destination, and it has travelled at least `δ` (unless it has
reached its destination).  This is the movement axiom of [DiLuna2017Mutual] (§2.1): the
adversary may stop a moving robot anywhere on the segment, provided it has travelled at
least `min(δ, length of the segment)`. -/
def legalMove {n : ℕ} (δ : Q) (occ : Occlusion) (tie : TieRule) (c : Config n) (i : Fin n)
    (mirrored : Bool) (stop : QPt) : Prop :=
  match (shrinkStep occ tie c i mirrored).action with
  | .terminate => stop = (c i).pos
  | .moveTo d =>
    onSegP (c i).pos d stop ∧
      (stop = d ∨ (Q.le Q.zero δ ∧ Q.le (δ.mul δ) (distSq (c i).pos stop)))
  | .stay => stop = (c i).pos

/-- A **non-rigid SSYNC execution** of `Shrink`. -/
structure Execution (n : ℕ) (δ : Q) where
  /-- The convention about occlusion. -/
  occ : Occlusion
  /-- The reading of line 19. -/
  tie : TieRule
  /-- The configuration at the beginning of each round. -/
  conf : ℕ → Config n
  /-- The adversary's plan for each round. -/
  rounds : ℕ → Round n
  /-- The configuration advances by one round. -/
  step : ∀ t, conf (t + 1) = runRound occ tie (conf t) (rounds t)
  /-- Every round activates at least one robot. -/
  nonempty : ∀ t, (rounds t).active.Nonempty
  /-- The scheduler is **fair**: every robot is activated infinitely often. -/
  fair : ∀ i T, ∃ t ≥ T, i ∈ (rounds t).active

/-- The **non-rigid** condition on the moves of an execution: every activated robot that
has not terminated moves legally (see `legalMove`). -/
def NonRigid {n : ℕ} (δ : Q) (e : Execution n δ) : Prop :=
  ∀ t i, i ∈ (e.rounds t).active → (e.conf t i).terminated = false →
    legalMove δ e.occ e.tie (e.conf t) i ((e.rounds t).mirrored i) ((e.rounds t).stop i)

/-! ## The counterexample: the four robots and the four rounds -/

/-- The initial position of the robot `C`. -/
def cPos : QPt := (mkQ 0 1, mkQ 0 1)

/-- The initial position of the robot `A`. -/
def aPos : QPt := (mkQ 10 1, mkQ 0 1)

/-- The initial position of the robot `B`. -/
def bPos : QPt := (mkQ 3 1, mkQ 9 1)

/-- The initial position of the robot `Q`, the internal robot:
`Q = 3/8 C + 11/40 A + 7/20 B = (19/5, 63/20)`. -/
def qPos : QPt := (mkQ 19 5, mkQ 63 20)

/-- The position of the robot `C` after the first round: `(13/4, 9/4)`, the default move
`(2C+A+B)/4`. -/
def c1Pos : QPt := (mkQ 13 4, mkQ 9 4)

/-- The position of the robot `A` after the first round: `(23/4, 9/4)`, the default move
`(2A+B+C)/4`. -/
def a1Pos : QPt := (mkQ 23 4, mkQ 9 4)

/-- The position of the robot `B` after the first round: `(4, 9/2)`, the default move
`(2B+C+A)/4`. -/
def b1Pos : QPt := (mkQ 4 1, mkQ 9 2)

/-- The point of the **collision**: `(297/80, 261/80)`.  It is the destination of the
robot `C` in the second round, and it is also the point at which the adversary stops
the robot `Q` in that round. -/
def xPos : QPt := (mkQ 297 80, mkQ 261 80)

/-- The midpoint `M` of the edge `C₁B₁` of the hull: the destination of the robot `Q` in
the second round (line 22). -/
def mPos : QPt := (mkQ 29 8, mkQ 27 8)

/-- The configuration of the four robots `C`, `A`, `B`, `Q`, at the given positions, with
the given colours of their lights and the given termination flags. -/
def four (c a b q : QPt) (lc la lb lq : Colour) (tc ta tb tq : Bool) : Config 4 := fun i =>
  if i.val = 0 then ⟨c, lc, tc⟩
  else if i.val = 1 then ⟨a, la, ta⟩
  else if i.val = 2 then ⟨b, lb, tb⟩
  else ⟨q, lq, tq⟩

/-- **Round 0**: the initial configuration of the report: `C = (0,0)`, `A = (10,0)`,
`B = (3,9)`, `Q = (19/5, 63/20)`, all lights *Off*. -/
def cfg0 : Config 4 := four cPos aPos bPos qPos .off .off .off .off false false false false

/-- **Round 1**: the three vertices have made their default move and show *Vertex*; the
robot `Q` is still *Off*. -/
def cfg1 : Config 4 :=
  four c1Pos a1Pos b1Pos qPos .vertex .vertex .vertex .off false false false false

/-- **Round 2**: the robots `C` and `Q` occupy the **same point** `(297/80, 261/80)`; the
three other robots show *Vertex* and `Q` is still *Off*. -/
def cfg2 : Config 4 :=
  four xPos a1Pos b1Pos xPos .vertex .vertex .vertex .off false false false false

/-- **Round 3**: the robots `C` and `Q` occupy the same point, all four robots show
*Vertex*, and the robot `Q` has terminated (it was the only one the adversary
activated in the third round). -/
def cfg3 : Config 4 :=
  four xPos a1Pos b1Pos xPos .vertex .vertex .vertex .vertex false false false true

/-- **Round 4**: the same positions, and now **all four robots show *Vertex* and have
terminated**. -/
def cfg4 : Config 4 :=
  four xPos a1Pos b1Pos xPos .vertex .vertex .vertex .vertex true true true true

/-- The adversary's plan for the first round: it activates `C`, `A` and `B`, which are
not interrupted. -/
def r0 : Round 4 :=
  { active := {0, 1, 2}, mirrored := fun _ => false, stop := fun i => (cfg1 i).pos }

/-- The adversary's plan for the second round: it activates `C` and `Q`.  The robot `Q`
is interrupted at the midpoint of its path; the robot `C` is not interrupted. -/
def r1 : Round 4 :=
  { active := {0, 3}, mirrored := fun _ => false, stop := fun i => (cfg2 i).pos }

/-- The adversary's plan for the third round: it activates `Q` alone. -/
def r2 : Round 4 :=
  { active := {3}, mirrored := fun _ => false, stop := fun i => (cfg3 i).pos }

/-- The adversary's plan for the fourth round: it activates `C`, `A` and `B`. -/
def r3 : Round 4 :=
  { active := {0, 1, 2}, mirrored := fun _ => false, stop := fun i => (cfg4 i).pos }

/-- The adversary's plan for the rounds that follow: it activates all the robots, which
have all terminated and therefore do not move. -/
def r4 : Round 4 :=
  { active := {0, 1, 2, 3}, mirrored := fun _ => false, stop := fun i => (cfg4 i).pos }

/-- The adversary's plan for the round `t`. -/
def roundPlan : ℕ → Round 4
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | _n + 4 => r4

/-- The configuration at the beginning of each round of the counterexample. -/
def conf (occ : Occlusion) (tie : TieRule) : ℕ → Config 4
  | 0 => cfg0
  | t + 1 => runRound occ tie (conf occ tie t) (roundPlan t)

/-- Every round of the counterexample activates at least one robot (SSYNC). -/
lemma roundPlan_nonempty (t : ℕ) : (roundPlan t).active.Nonempty := by
  rcases t with _ | _ | _ | _ | n
  · rw [show roundPlan 0 = r0 from rfl]; decide
  · rw [show roundPlan 1 = r1 from rfl]; decide
  · rw [show roundPlan 2 = r2 from rfl]; decide
  · rw [show roundPlan 3 = r3 from rfl]; decide
  · rw [show roundPlan (n + 1 + 1 + 1 + 1) = r4 from rfl]; decide

/-- From the fifth round on, the adversary activates all the robots. -/
lemma roundPlan_active_univ (t : ℕ) (ht : 4 ≤ t) :
    (roundPlan t).active = (Finset.univ : Finset (Fin 4)) := by
  rcases t with _ | _ | _ | _ | n
  · omega
  · omega
  · omega
  · omega
  · rw [show roundPlan (n + 1 + 1 + 1 + 1) = r4 from rfl]
    decide

/-- The **execution** of the counterexample: the four rounds of the report, and then
rounds in which the terminated robots do not move. -/
def theExecution (δ : Q) (occ : Occlusion) (tie : TieRule) : Execution 4 δ where
  occ := occ
  tie := tie
  conf := conf occ tie
  rounds := roundPlan
  step := fun _ => rfl
  nonempty := fun t => roundPlan_nonempty t
  fair := fun i T => ⟨max T 4, le_max_left T 4, by
    have h := roundPlan_active_univ (max T 4) (by omega)
    simp [h]⟩

/-! ## The four rounds of the counterexample -/

/-- **Round 0.**  The three robots `C`, `A` and `B` are strict vertices of the convex
hull of the positions they see, they set their light to *Vertex* (the robot `Q` shows
*Off*, so none of them terminates), and they make the **default move** to
`(2P+P'+P'')/4`, where `P'` and `P''` are the two hull neighbours of `P`. -/
theorem round0_destinations (occ : Occlusion) (tie : TieRule) (i : Fin 4)
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    (shrinkStep occ tie cfg0 i false).action = .moveTo (cfg1 i).pos := by
  cases occ <;> cases tie <;> fin_cases i <;>
    first | decide | (exact absurd hi (by decide))

/-- **Round 0.**  The robot `Q` is the lone internal robot; it does not move, because the
three vertices it sees do not all show *Vertex* (they show *Off*). -/
theorem round0_Q_stays (occ : Occlusion) (tie : TieRule) :
    (shrinkStep occ tie cfg0 3 false).action = .stay := by
  cases occ <;> cases tie <;> decide

/-- **Round 1.**  The robot `C` is a strict vertex, it sets its light to *Vertex* (it does
not terminate, because the robot `Q` shows *Off*), and it moves to the point of the
collision `(297/80, 261/80)`.  The statement holds for **both** readings of line 19, the
literal Euclidean one and the intended one, as the referee checks. -/
theorem round1_C_destination (occ : Occlusion) (tie : TieRule) :
    (shrinkStep occ tie cfg1 0 false).action = .moveTo xPos := by
  cases occ <;> cases tie <;> decide

/-- **Round 1.**  The robot `Q` is the lone internal robot, every other robot it sees
shows *Vertex*, so line 22 applies: it moves to the midpoint `M = (29/8, 27/8)` of the
edge `C₁B₁` of the hull, which is also the **nearest** edge midpoint. -/
theorem round1_Q_destination (occ : Occlusion) (tie : TieRule) :
    (shrinkStep occ tie cfg1 3 false).action = .moveTo mPos := by
  cases occ <;> cases tie <;> decide

/-- **Round 2.**  The robot `Q` is now at a vertex of the hull (it shares its point with
the robot `C`), it sets its light to *Vertex*, every robot it sees shows *Vertex*, and
it therefore **terminates**. -/
theorem round2_Q_terminates (occ : Occlusion) (tie : TieRule) :
    (shrinkStep occ tie cfg2 3 false).action = .terminate := by
  cases occ <;> cases tie <;> decide

/-- **Round 3.**  The three robots `C`, `A` and `B` are strict vertices of the hull, they
see only *Vertex* lights, and they all **terminate**. -/
theorem round3_terminate (occ : Occlusion) (tie : TieRule) (i : Fin 4)
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    (shrinkStep occ tie cfg3 i false).action = .terminate := by
  cases occ <;> cases tie <;> fin_cases i <;> decide

/-- **Round 3.**  The robot `Q` has already terminated; it stays where it is. -/
theorem round3_Q_stays (occ : Occlusion) (tie : TieRule) :
    (shrinkStep occ tie cfg3 3 false).action = .terminate := by
  cases occ <;> cases tie <;> decide

/-! ## The configurations of the four rounds -/

/-- At the beginning of the second round the configuration is the one of the report: the
three vertices have made their default move and show *Vertex*, the robot `Q` is still
*Off*. -/
theorem conf_round1 (occ : Occlusion) (tie : TieRule) (i : Fin 4) :
    conf occ tie 1 i = cfg1 i := by
  cases occ <;> cases tie <;> fin_cases i <;> decide

/-- At the beginning of the third round the robots `C` and `Q` occupy the **same point**
`(297/80, 261/80)`: this is the collision. -/
theorem conf_round2 (occ : Occlusion) (tie : TieRule) (i : Fin 4) :
    conf occ tie 2 i = cfg2 i := by
  cases occ <;> cases tie <;> fin_cases i <;> decide

/-- At the beginning of the fourth round all four robots show *Vertex*; the robot `Q` has
terminated. -/
theorem conf_round3 (occ : Occlusion) (tie : TieRule) (i : Fin 4) :
    conf occ tie 3 i = cfg3 i := by
  cases occ <;> cases tie <;> fin_cases i <;> decide

/-- At the beginning of the fifth round **all four robots have terminated**, with two of
them on one point: this is the aftermath of the referee. -/
theorem conf_round4 (occ : Occlusion) (tie : TieRule) (i : Fin 4) :
    conf occ tie 4 i = cfg4 i := by
  cases occ <;> cases tie <;> fin_cases i <;> decide

/-- Every robot of the configuration of the fifth round has terminated. -/
theorem cfg4_terminated (i : Fin 4) : (cfg4 i).terminated = true := by
  fin_cases i <;> decide

/-- A configuration whose robots have all terminated does not change in a round. -/
lemma runRound_terminated {n : ℕ} (occ : Occlusion) (tie : TieRule) (c : Config n) (r : Round n)
    (h : ∀ i, (c i).terminated = true) : runRound occ tie c r = c := by
  funext i
  simp [runRound, h i]

/-- From the fifth round on the configuration does not change: all the robots have
terminated and stay still for ever. -/
lemma conf_stable (occ : Occlusion) (tie : TieRule) : ∀ t, 4 ≤ t → ∀ i,
    conf occ tie t i = cfg4 i := by
  intro t
  induction t with
  | zero => intro ht i; omega
  | succ t ih =>
    intro ht i
    by_cases h4 : t = 4
    · -- the fifth round
      subst h4
      have ih' := ih (by omega)
      rw [show conf occ tie (4 + 1) = runRound occ tie (conf occ tie 4) (roundPlan 4) from rfl]
      rw [show conf occ tie 4 = fun j => cfg4 j from (funext fun j => ih' j),
        show roundPlan 4 = r4 from rfl]
      exact congrFun (runRound_terminated occ tie cfg4 r4 (fun j => cfg4_terminated j)) i
    · by_cases h3 : t = 3
      · -- the fourth round, in which the three vertices terminate
        subst h3
        rw [show conf occ tie 4 = runRound occ tie (conf occ tie 3) (roundPlan 3) from rfl]
        have h3' : conf occ tie 3 = fun j => cfg3 j := by funext j; exact conf_round3 occ tie j
        rw [h3', show roundPlan 3 = r3 from rfl]
        cases occ <;> cases tie <;> fin_cases i <;> decide
      · -- the rounds that follow
        have ht4 : 4 ≤ t := by omega
        have ih' := ih ht4
        rw [show conf occ tie (t + 1) = runRound occ tie (conf occ tie t) (roundPlan t) from rfl]
        rw [show conf occ tie t = fun j => cfg4 j from (funext fun j => ih' j)]
        rcases t with _ | _ | _ | _ | n
        · omega
        · omega
        · omega
        · omega
        · rw [show roundPlan (n + 1 + 1 + 1 + 1) = r4 from rfl]
          exact congrFun (runRound_terminated occ tie cfg4 r4 (fun j => cfg4_terminated j)) i

/-! ## The moves of the four rounds are legal -/

/-- In the first round the three vertices make a **rigid** move: they reach their
destination. -/
theorem round0_legal (δ : Q) (occ : Occlusion) (tie : TieRule) (i : Fin 4)
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    legalMove δ occ tie cfg0 i false (cfg1 i).pos := by
  have hd : (shrinkStep occ tie cfg0 i false).action = .moveTo (cfg1 i).pos :=
    round0_destinations occ tie i hi
  simp only [legalMove, hd]
  refine ⟨?_, Or.inl trivial⟩
  fin_cases i
  · decide
  · decide
  · decide
  · exact absurd hi (by decide)

/-- In the second round the robot `C` makes a **rigid** move: it reaches the point of the
collision. -/
theorem round1_legal_C (δ : Q) (occ : Occlusion) (tie : TieRule) :
    legalMove δ occ tie cfg1 0 false xPos := by
  have hd : (shrinkStep occ tie cfg1 0 false).action = .moveTo xPos := round1_C_destination occ tie
  simp only [legalMove, hd]
  refine ⟨?_, Or.inl trivial⟩
  decide

/-- In the second round the robot `Q` is **interrupted** by the adversary: it stops at
the midpoint of its path, which is the point of the collision.  The move is legal for
every `δ` with `δ² ≤ 13/640`, that is, for every `δ` not larger than the distance
`√(13/640)` the robot has travelled. -/
theorem round1_legal_Q (δ : Q) (hδ : Q.le Q.zero δ ∧ Q.le (δ.mul δ) (mkQ 13 640))
    (occ : Occlusion) (tie : TieRule) :
    legalMove δ occ tie cfg1 3 false xPos := by
  have hd : (shrinkStep occ tie cfg1 3 false).action = .moveTo mPos := round1_Q_destination occ tie
  simp only [legalMove, hd]
  refine ⟨?_, Or.inr ⟨hδ.1, ?_⟩⟩
  · -- the point of the collision is the midpoint of the path of the robot `Q`
    decide
  · -- the distance travelled is `√(13/640)`
    have hsq : distSq (cfg1 3).pos xPos = mkQ 13 640 := by decide
    rw [hsq]
    exact hδ.2

/-- In the third round the robot `Q` terminates: it does not move. -/
theorem round2_legal_Q (δ : Q) (occ : Occlusion) (tie : TieRule) :
    legalMove δ occ tie cfg2 3 false (cfg3 3).pos := by
  have hd : (shrinkStep occ tie cfg2 3 false).action = .terminate := round2_Q_terminates occ tie
  simp only [legalMove, hd]
  trivial

/-- In the fourth round the three vertices terminate: they do not move. -/
theorem round3_legal (δ : Q) (occ : Occlusion) (tie : TieRule) (i : Fin 4)
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4))) :
    legalMove δ occ tie cfg3 i false (cfg4 i).pos := by
  have hd : (shrinkStep occ tie cfg3 i false).action = .terminate := round3_terminate occ tie i hi
  simp only [legalMove, hd]
  fin_cases i <;> rfl

/-- **The execution is a legal non-rigid SSYNC execution of `Shrink`.**  Every round
activates a non-empty set of robots, the scheduler is fair, and every move is non-rigid:
the only interrupted move is the one of the robot `Q` in the second round, and it is
legal for every `δ` with `δ² ≤ 13/640`. -/
theorem theExecution_nonRigid (δ : Q) (hδ : Q.le Q.zero δ ∧ Q.le (δ.mul δ) (mkQ 13 640))
    (occ : Occlusion) (tie : TieRule) : NonRigid δ (theExecution δ occ tie) := by
  intro t i hi hnot
  change legalMove δ occ tie (conf occ tie t) i ((roundPlan t).mirrored i) ((roundPlan t).stop i)
  simp only [theExecution] at hi hnot
  rcases t with _ | _ | _ | _ | n
  · -- the first round
    rw [show conf occ tie 0 = fun j => cfg0 j from rfl, show roundPlan 0 = r0 from rfl]
    fin_cases i
    · exact round0_legal δ occ tie 0 (by decide)
    · exact round0_legal δ occ tie 1 (by decide)
    · exact round0_legal δ occ tie 2 (by decide)
    · exact absurd hi (by decide)
  · -- the second round
    rw [show conf occ tie 1 = fun j => cfg1 j from (funext fun j => conf_round1 occ tie j),
      show roundPlan 1 = r1 from rfl]
    fin_cases i
    · exact round1_legal_C δ occ tie
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact round1_legal_Q δ hδ occ tie
  · -- the third round
    rw [show conf occ tie 2 = fun j => cfg2 j from (funext fun j => conf_round2 occ tie j),
      show roundPlan 2 = r2 from rfl]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact round2_legal_Q δ occ tie
  · -- the fourth round
    rw [show conf occ tie 3 = fun j => cfg3 j from (funext fun j => conf_round3 occ tie j),
      show roundPlan 3 = r3 from rfl]
    fin_cases i
    · exact round3_legal δ occ tie 0 (by decide)
    · exact round3_legal δ occ tie 1 (by decide)
    · exact round3_legal δ occ tie 2 (by decide)
    · exact absurd hi (by decide)
  · -- the rounds that follow: all the robots have terminated
    rw [show conf occ tie (n + 1 + 1 + 1 + 1) = fun j => cfg4 j from
      (funext fun j => conf_stable occ tie (n + 1 + 1 + 1 + 1) (by omega) j)] at hnot
    fin_cases i
    · exact absurd hnot (by decide)
    · exact absurd hnot (by decide)
    · exact absurd hnot (by decide)
    · exact absurd hnot (by decide)

/-! ## The convex hull of the configurations of the report -/

/-- The convex hull of the four initial positions is the triangle `C A B`, and the robot
`Q` lies **strictly inside** it: this is the geometric content of the report's §4.1
("`Q` is the lone internal robot"). -/
theorem hull_round0 :
    convexHull [cPos, aPos, bPos, qPos] = [cPos, aPos, bPos] ∧
      strictlyInside [cPos, aPos, bPos] qPos = true := by
  decide

/-- The convex hull of the positions of the second round is the triangle `C₁ A₁ B₁`, and
the robot `Q` lies **strictly inside** it. -/
theorem hull_round1 :
    convexHull [c1Pos, a1Pos, b1Pos, qPos] = [c1Pos, a1Pos, b1Pos] ∧
      strictlyInside [c1Pos, a1Pos, b1Pos] qPos = true := by
  decide

/-- The convex hull of the positions after the collision is the triangle `X A₁ B₁`, the
point `X` being the one the two robots share. -/
theorem hull_after : convexHull [xPos, a1Pos, b1Pos, xPos] = [xPos, a1Pos, b1Pos] := by
  decide

/-! ## The numbers of the report -/

/-- In the second round the **level** of the robot `Q` with respect to the vertex `C₁`
is exactly `1/2`: the tie that makes line 19 fire.  The level is `α + β`, where
`Q₁ - C₁ = α a + β b` with `a = A₁ - C₁` and `b = B₁ - C₁`. -/
theorem round1_levels :
    Q.div ((cross (sub qPos c1Pos) (sub b1Pos c1Pos)).add (cross (sub a1Pos c1Pos) (sub qPos c1Pos)))
      (cross (sub a1Pos c1Pos) (sub b1Pos c1Pos)) = Q.half := by
  decide

/-- The tie rule of line 19 fires in the second round: the robot `Q` is closer to `b`
(the literal reading of the line) and closer to `v = γ b` (the intended reading) than
the initial value `u = a/2` of `u`, so `u ← Q`. -/
theorem round1_tie :
    Q.lt (distSq (sub qPos c1Pos) (sub b1Pos c1Pos))
      (distSq (smul Q.half (sub a1Pos c1Pos)) (sub b1Pos c1Pos)) ∧
      Q.lt (distSq (sub qPos c1Pos) (smul Q.half (sub b1Pos c1Pos)))
        (distSq (smul Q.half (sub a1Pos c1Pos)) (smul Q.half (sub b1Pos c1Pos))) := by
  decide

/-- The squared distances from the robot `Q` to the three midpoints of the edges of the
hull in the second round are `13/160`, `193/160` and `13/10`: the midpoint `M` of the
edge `C₁B₁` is the nearest one, which is why the rule of line 22 sends the robot there. -/
theorem round1_midpoint_distances :
    distSq qPos mPos = mkQ 13 160 ∧
      distSq qPos (mkQ 39 8, mkQ 27 8) = mkQ 193 160 ∧
      distSq qPos (mkQ 9 2, mkQ 9 4) = mkQ 13 10 := by
  decide

/-- The point at which the adversary stops the robot `Q` in the second round is the
**midpoint** of its path, which is the point of the collision. -/
theorem interruption_point : mid qPos mPos = xPos := by
  decide

/-- The distance the robot `Q` has travelled when it is interrupted is `√(13/640)`: the
square of the distance is `13/640`. -/
theorem interruption_distance : distSq qPos xPos = mkQ 13 640 := by
  decide

/-! ## The collision and the aftermath -/

/-- **The collision.**  At the end of the second round the robots `C` and `Q` occupy the
**same point** `(297/80, 261/80)`: a single interrupted move makes the two robots share
a point. -/
theorem collision (occ : Occlusion) (tie : TieRule) :
    (conf occ tie 2 0).pos = (conf occ tie 2 3).pos ∧ (conf occ tie 2 0).pos = xPos := by
  have h0 := conf_round2 occ tie 0
  have h3 := conf_round2 occ tie 3
  refine ⟨?_, ?_⟩
  · rw [h0, h3]
    rfl
  · rw [h0]
    rfl

/-- The two robots that collide show **different** colours: the robot `C` shows
*Vertex* and the robot `Q` shows *Off*.  The qualifier of §2.2 of [DiLuna2017Mutual]
("of robots with the same color") therefore does not rescue the algorithm. -/
theorem collision_lights (occ : Occlusion) (tie : TieRule) :
    (conf occ tie 2 0).light = .vertex ∧ (conf occ tie 2 3).light = .off := by
  have h0 := conf_round2 occ tie 0
  have h3 := conf_round2 occ tie 3
  refine ⟨?_, ?_⟩
  · rw [h0]
    rfl
  · rw [h3]
    rfl

/-- **The aftermath** (correction C6 of the referee).  Two rounds after the collision,
that is at the end of the fourth round, **all four robots have terminated**, with the
robots `C` and `Q` still on one point.  The task of Mutual Visibility therefore fails,
whichever collisions one counts. -/
theorem allTerminated (occ : Occlusion) (tie : TieRule) :
    (∀ i, (conf occ tie 4 i).terminated = true) ∧
      (conf occ tie 4 0).pos = (conf occ tie 4 3).pos ∧
      (conf occ tie 4 0).pos = xPos := by
  have h0 := conf_round4 occ tie 0
  have h3 := conf_round4 occ tie 3
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [conf_round4 occ tie i]
    exact cfg4_terminated i
  · rw [h0, h3]
    rfl
  · rw [h0]
    rfl

/-! ## The failure of the task -/

/-- The final configuration of the counterexample has only **three** distinct positions,
for four robots: the robots `C` and `Q` share one. -/
theorem three_distinct_positions (occ : Occlusion) (tie : TieRule) :
    (Finset.univ.image fun i => (conf occ tie 4 i).pos).card = 3 := by
  cases occ <;> cases tie <;> decide

/-- The **distinct positions** condition of Mutual Visibility: the `n` robots occupy `n`
different points.  The task of [DiLuna2017Mutual] requires it, together with the
absence of three collinear robots. -/
def DistinctPositions {n : ℕ} (c : Config n) : Prop := Function.Injective fun i => (c i).pos

/-- The counterexample does not solve Mutual Visibility: the four robots do not end in
four distinct positions. -/
theorem not_mutual_visibility (occ : Occlusion) (tie : TieRule) :
    ¬ DistinctPositions (conf occ tie 2) := by
  intro h
  have h1 : (conf occ tie 2 0).pos = (conf occ tie 2 3).pos := (collision occ tie).1
  exact absurd (h h1) (by decide)

/-! ## The theorem -/

/-- **Theorem (Shrink does not solve Mutual Visibility under a non-rigid SSYNC
scheduler).**  Let `δ ≥ 0` be such that `δ² ≤ 13/640`.  There is a non-rigid SSYNC
execution of `Shrink` on four robots, all of whose lights are *Off* at the start, in
which

* two robots occupy the same point at the end of the second round (the collision), and
* two rounds later, at the end of the fourth round, all four robots have terminated,
  with two of them still on one point.

The task therefore fails, whichever collisions one counts.  The execution is the one of
§4.1 of `proof/mutual-visibility-nonrigid.md`, and it is proved here for the three
conventions about occlusion of the model and for the two readings of line 19. -/
theorem shrink_collides_under_nonrigid_ssync
    (δ : Q) (hδ : Q.le Q.zero δ ∧ Q.le (δ.mul δ) (mkQ 13 640)) (occ : Occlusion)
    (tie : TieRule) :
    NonRigid δ (theExecution δ occ tie) ∧
      (conf occ tie 2 0).pos = (conf occ tie 2 3).pos ∧
      (conf occ tie 2 0).pos = xPos ∧
      (∀ i, (conf occ tie 4 i).terminated = true) ∧
      (conf occ tie 4 0).pos = (conf occ tie 4 3).pos := by
  refine ⟨theExecution_nonRigid δ hδ occ tie, (collision occ tie).1, (collision occ tie).2, ?_,
    ?_⟩
  · exact (allTerminated occ tie).1
  · exact (allTerminated occ tie).2.1

#print axioms MobilityMatters.Theorems.MutualVisibilityShrink.shrink_collides_under_nonrigid_ssync
#print axioms MobilityMatters.Theorems.MutualVisibilityShrink.collision
#print axioms MobilityMatters.Theorems.MutualVisibilityShrink.allTerminated

end MobilityMatters.Theorems.MutualVisibilityShrink
