module

public import MobilityMatters.Survey.Separation.OpaqueModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, step P0: the program and its equivariance

Hub task #6853, part of the plan of #6840 for [Pyati2026Separation], Theorem 1.  This file defines a
**repaired** version of Con-SemCirc-Separation as one program of the model `model_v_opaque`, and
proves that a round of the engine is an abstract step on `Config n` with one sign per robot and
round.  **No lemma of the paper, not Theorem 1 and not the survey's row is proved here**, and the
algorithm is not the printed one: every changed step is listed below.

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read), pp. 5 to 15.

| source | Lean name | status |
|---|---|---|
| terminal and diameter robots, p. 5 | `LeftTerm`, `RightTerm`, `leftEnd`, `rightEnd` | DEFINED |
| triangular configuration, p. 5, with the robots already on the semicircle | `InRegion`, `Hold`, `Shaped` | DEFINED |
| stage 1, Case A, pp. 6-7 (G2, G14) | `dropL`, `dropR` in `rule` | DEFINED (repaired) |
| stage 1, Case B, pp. 7-8 (G1, G5, G8) | `Inner`, `near`, `Hides`, `expose` | DEFINED (repaired) |
| stage 2, pp. 9-10 (G4, G5, G7) | `project`, `shapedDest` | DEFINED (repaired) |
| stage 3, pp. 10-11 (G4, G10) | `DiscView.grid`, `DiscView.pack` | DEFINED (repaired) |
| stage 4, pp. 11-14 (G3, G4, G9, G10) | `DiscView.cmd`, `DiscView.lead`, `DiscView.follow` | DEFINED (repaired) |
| stage 5, p. 15 (G11, G12, G13) | `DiscView.goIn`, `DiscView.innerPt`, `DiscView.unled` | DEFINED (repaired) |
| the program | `rule`, `program` | DEFINED |
| p. 3, no common unit or origin: the rule commutes with a change of both | `rule_tr` | PROVED |
| p. 3, one agreed axis: a frame is one sign, a unit and an origin | `toLocal_eq_tr` | PROVED |
| a round of the engine is an abstract step | `engine_round`, `run_eq_absStep` | PROVED |
| an epoch bound for all abstract runs is one for the model | `timeBound_of_abstract` | PROVED (the implication) |
| the same with `C * n` epochs gives `Theorem1` | `theorem1_of_abstract` | PROVED (the implication only) |
| a good candidate exists in `DiscView.innerPt` | none | NOT PROVED (for P6) |
| the positions stay distinct | none | NOT PROVED (for P2 to P6) |
| Lemmas 1 to 6, pp. 8 to 23 | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |
| row `obligation_Pyati2026Separation_v_opaque_0` | the claims file | STATED ONLY |

## The repairs, each with the changed step

G1 to G6 are the gaps of the contract of #6840.  G7 to G14 were added in this task.

* **G1** (Case B, p. 8).  An inner robot of the lowest level goes vertically up by a third of the
  distance to the nearest robot, instead of `v`; `v` is undefined if all robots are on one level.
* **G2** (p. 5).  A single lowest robot of a vertical line goes to its local `+x` side.
* **G3** (p. 14).  No robot has to share the colour of a leader.  Two leaders tell each other their
  colour numbers by a code; a single leader is told by the lowest robot of the semicircle, which goes
  to the marked slot of its own sector for that number.  This replaces the inference proposed in the
  contract: the teller sees the leader's colour, so it needs no knowledge of its own.
* **G4** (pp. 9, 10, 13).  "At random" is the local `+x` side, or the smallest index.
* **G5** (p. 8).  `h` is the least positive horizontal distance to any robot in sight.
* **G6** (p. 11).  With one colour the robots stop on the semicircle; this covers `n = 2, 3`.
* **G7** (Cases C.1 to C.4, p. 9).  The cases do not cover every occupancy of the semicircle: with one
  robot on it, neither lowest nor at the horizontal distance of the next one, everybody stays.  The
  projection of Case C.2 is used in every case.  A robot with another one vertically below first moves
  by `h / 3` to the side and half of the way to the diameter, and projects in a later cycle.  A robot
  inside the semicircle is projected too, and the diameter robots tolerate it.
* **G8** (p. 5, stage 1).  Both diameter robots may see a finished picture while a robot below is
  hidden from them by robots of the semicircle.  A robot that may hide one goes over the diameter
  (`expose`), and an inner robot on the level of an extreme robot moves up as in Case B.
* **G9** (p. 13).  Emptying the diameter points removes the reference of all other robots.  The
  colour of the diameter robots gets the number `k`.  If their colours differ, the leader makes a robot
  with one of the two colours the new diameter robot at the other end, outside and below all robots,
  and the stages 1 and 2 run once more.
* **G10** (pp. 11, 14).  A sector has `2 n` arcs.  Its upper half holds the slots of the sorted robots,
  its lower half the marks of G3, which replace the points on chords inside the semicircle.
* **G11** (p. 15).  The robots go **inwards**: number `j` to the radius `j / k` of the first semicircle,
  the highest first, instead of outwards to `(k - j + 1)` times it.  The first semicircle stays the
  outermost one, so the diameter robots stay extreme.  A leader stays on the signalling arc, with the
  code "all others are sorted", until all but the last robots are inside.
* **G12** (p. 22, "all the robots can see the two diameter robots").  The destination inside is the first
  of a sequence of points of the sector that is on no line through two robots or special places.
* **G13** (p. 15, the return of a "misinterpreted" robot).  A robot inside whose view is no legal state
  of the last stage projects back to the semicircle; a leader that sees such a state shows nothing.
  With exactly one misplaced robot, which may see nothing wrong itself, the next lowest robot becomes
  the leader.
* **G14** (Case A, pp. 6-7).  The horizontal and the downward move of a diameter robot are one move.

## Tests (scratch simulation, no proof)

SSYNC, opaque robots, floating point, frames with random, equal or mirrored signs, `n = 2, ..., 8`, one to
`n / 2` colours; starts: random, lattice, one horizontal line, one vertical line, the two robots of a
colour as leaders, semicircles, half discs, hidden robots, interrupted runs with new colours, and
states of the last stages with wrong colours; five kinds of schedules.  With the rules of this file
128 400 runs, none failing, at most 53 epochs.  This is evidence only.  The parameters, the failing
runs of earlier versions and the runs without single repairs are in the notes of #6853.

## How to use it

Prove an epoch bound for `absStep` and apply `timeBound_of_abstract` or `theorem1_of_abstract`.  The
sign only enters by `flip`, so a statement about `rule` that is invariant under the reflection has to
be proved once.  The stages 3 to 5 are functions of `discView`, in unit coordinates.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Program

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Schedule
open MobilityMatters.Survey.Separation.OpaqueModel

noncomputable section

open Classical in
/-- The least value of `f` on a finite set of points (`0` on the empty set). -/
def lowOf {A : Type} (S : Finset A) (f : A → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h f else 0

/-- The greatest value of `f` on a finite set of points (`0` on the empty set). -/
def highOf {A : Type} (S : Finset A) (f : A → ℝ) : ℝ := -lowOf S (fun q => -f q)

/-! ## Stages 3 to 5: the view in the unit coordinates of the semicircle

The two diameter robots stand at `(-1, 0)` and `(1, 0)`, the lower semicircle is the unit one. -/

/-- What a robot sees in the unit coordinates of the semicircle: its own place, and the places and
colours of the robots in sight, the two diameter robots included. -/
structure DiscView (m : ℕ) where
  /-- the robot's own place -/
  me : ℝ × ℝ
  /-- the robots in sight, with their colours -/
  seen : Finset ((ℝ × ℝ) × Fin m)

/-- What a robot does in the stages 3 to 5. -/
inductive Act where
  /-- stay -/
  | stay : Act
  /-- go back to the semicircle by the projection rule of stage 2 -/
  | project : Act
  /-- become the new diameter robot on the side `s` (repair G9) -/
  | jump (s : ℝ) : Act
  /-- go to the point `u` of the unit coordinates -/
  | go (u : ℝ × ℝ) : Act

/-- The left end of the diameter. -/
def endL : ℝ × ℝ := (-1, 0)
/-- The right end of the diameter. -/
def endR : ℝ × ℝ := (1, 0)
/-- The end of the diameter on the side `s`. -/
def endAt (s : ℝ) : ℝ × ℝ := if 0 < s then endR else endL

/-- The half of the semicircle a place is in: `1`, `-1`, or `0` for the vertical axis. -/
def side (z : ℝ × ℝ) : ℝ := if 0 < z.1 then 1 else if z.1 < 0 then -1 else 0
/-- The same, with the local `+x` half for the vertical axis (repair G4). -/
def ownSide (z : ℝ × ℝ) : ℝ := if side z = 0 then 1 else side z

/-- The place is on the unit circle. -/
def OnC (z : ℝ × ℝ) : Prop := z.1 ^ 2 + z.2 ^ 2 = 1

/-- The point at the angle `θ` below the diameter, on the side `s`, at distance `r`. -/
def polar (s θ r : ℝ) : ℝ × ℝ := (s * r * Real.cos θ, -(r * Real.sin θ))

/-- Three places are on one line. -/
def Coll (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (r.1 - p.1) * (q.2 - p.2)

namespace DiscView

open Classical

variable {m : ℕ} (D : DiscView m)

/-- The number of robots, the observer included (all robots are in sight in these stages). -/
def n : ℕ := D.seen.card + 1
/-- The number of present colours: every colour is on two robots, so one of them is seen. -/
def k : ℕ := (D.seen.image Prod.snd).card
/-- The number of grid arcs of one half: `2 n` per sector (the paper has `n`; repair G10). -/
def I : ℕ := 2 * D.n * D.k
/-- The angle between two neighbouring grid points. -/
def alpha : ℝ := Real.pi / (2 * (D.I : ℝ))
/-- The base in which a leader writes an address and a target. -/
def M : ℕ := D.I + 3
/-- The number of codes of a leader. -/
def G : ℕ := 2 + D.k + D.I * D.M

/-- The grid point with index `i` in the half `s`. -/
def grid (s : ℝ) (i : ℕ) : ℝ × ℝ := polar s (i * D.alpha) 1
/-- The point of the signalling arc that shows the code `g` in the half `s`. -/
def codePt (s : ℝ) (g : ℕ) : ℝ × ℝ :=
  polar s (Real.pi / 2 - D.alpha * (g + 1) / (D.G + 1)) 1
/-- The place is on the signalling arc: below the last grid point before the lowest point. -/
def Arc (z : ℝ × ℝ) : Prop := OnC z ∧ z.2 < -Real.sin (((D.I : ℝ) - 1) * D.alpha)

/-- The two diameter robots have one colour. -/
def SameEnds : Prop := ∃ c, (endL, c) ∈ D.seen ∧ (endR, c) ∈ D.seen
/-- The diameter robot of the half `s` has the smaller colour of the two. -/
def SmallerEnd (s : ℝ) : Prop :=
  ∃ c c', (endAt s, c) ∈ D.seen ∧ (endAt (-s), c') ∈ D.seen ∧ c < c'
/-- The robots in sight that are not diameter robots. -/
def others : Finset ((ℝ × ℝ) × Fin m) := D.seen.filter fun o => o.1 ≠ endL ∧ o.1 ≠ endR

/-- The number of a colour: `k` for the colour of the diameter robots, and `1, ..., k - 1` in the
colour order for the others (repair G9). -/
def rank (c : Fin m) : ℕ :=
  if (endL, c) ∈ D.seen then D.k
  else ((D.seen.image Prod.snd).filter fun c' => (endL, c') ∉ D.seen ∧ c' < c).card + 1

/-- The index of a grid point of the semicircle; `0` if the place is no grid point. -/
def idx (z : ℝ × ℝ) : ℕ :=
  if h : ∃ i : ℕ, 0 < i ∧ i < D.I ∧ z.2 = -Real.sin (i * D.alpha) then Nat.find h else 0
/-- The sector of an index, counted from the diameter. -/
def sect (i : ℕ) : ℕ := (i - 1) / (2 * D.n) + 1
/-- The place of an index in its sector, `1, ..., 2 n`. -/
def off (i : ℕ) : ℕ := (i - 1) % (2 * D.n) + 1
/-- The upper half of a sector: the plain slots. -/
def Plain (i : ℕ) : Prop := 1 ≤ i ∧ i + 1 < D.I ∧ D.off i ≤ D.n
/-- The colour number a slot of the lower half of a sector stands for; `0` if none. -/
def mark (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i + 1 < D.I ∧ D.n < D.off i ∧ D.off i ≤ D.n + D.k then D.off i - D.n else 0
/-- A plain slot or a marked one. -/
def Slot (i : ℕ) : Prop := D.Plain i ∨ 0 < D.mark i

/-- The code a leader shows; `0` ("nothing") if its place is no code point. -/
def code (z : ℝ × ℝ) : ℕ :=
  if h : ∃ g : ℕ, g < D.G ∧ z.1 ≠ 0 ∧
      z.2 = -Real.sin (Real.pi / 2 - D.alpha * (g + 1) / (D.G + 1)) then Nat.find h else 0
/-- The code "the robot at index `i` of this half goes to `t`". -/
def mv (i t : ℕ) : ℕ := 2 + D.k + i * D.M + t
/-- The code is `1` ("all others are sorted") or `1 + v` ("your colour has the number `v`"). -/
def Quiet (g : ℕ) : Prop := 1 ≤ g ∧ g ≤ 1 + D.k

/-- The leaders in sight. -/
def arcs : Finset ((ℝ × ℝ) × Fin m) := D.others.filter fun o => D.Arc o.1
/-- The robots in sight that are neither diameter robots nor leaders. -/
def rest : Finset ((ℝ × ℝ) × Fin m) := D.others.filter fun o => ¬ D.Arc o.1
/-- Those on the semicircle. -/
def onW : Finset ((ℝ × ℝ) × Fin m) := D.rest.filter fun o => OnC o.1
/-- Those inside. -/
def inner : Finset ((ℝ × ℝ) × Fin m) := D.rest.filter fun o => ¬ OnC o.1

/-- There is at most one leader in each half, and a robot at the lowest point is the only one. -/
def ArcsOK : Prop :=
  (D.Arc D.me ∧ (D.arcs = ∅ ∨ ∃ o, D.arcs = {o} ∧ side o.1 * side D.me = -1)) ∨
    (¬ D.Arc D.me ∧ (D.arcs.card ≤ 1 ∨ ∃ o o', D.arcs = {o, o'} ∧ side o.1 * side o'.1 = -1))
/-- All robots on the semicircle, except the leaders, are on grid points. -/
def GridOK : Prop :=
  D.ArcsOK ∧ (∀ o ∈ D.onW, 0 < D.idx o.1) ∧ (OnC D.me → ¬ D.Arc D.me → 0 < D.idx D.me)

/-- A robot of the semicircle is on a slot of the sector of its colour. -/
def Sorted (o : (ℝ × ℝ) × Fin m) : Prop :=
  D.Slot (D.idx o.1) ∧ D.sect (D.idx o.1) = D.rank o.2
/-- A robot inside is on the semicircle of its colour, of radius `rank / k` (repair G11). -/
def Settled (o : (ℝ × ℝ) × Fin m) : Prop :=
  D.rank o.2 < D.k ∧ o.1.1 ^ 2 + o.1.2 ^ 2 = ((D.rank o.2 : ℝ) / D.k) ^ 2

/-- All robots in sight that are not leaders are sorted or settled. -/
def OthersOK : Prop :=
  D.GridOK ∧ D.SameEnds ∧ (∀ o ∈ D.onW, D.Sorted o) ∧ ∀ o ∈ D.inner, D.Settled o
/-- The robot's own place is one of the final stages.  It does not see its own colour, so it takes
its place to be the right one. -/
def MeOK : Prop :=
  D.Arc D.me ∨ (OnC D.me ∧ D.Slot (D.idx D.me)) ∨
    (¬ OnC D.me ∧ ∃ j : ℕ, 1 ≤ j ∧ j < D.k ∧ D.me.1 ^ 2 + D.me.2 ^ 2 = ((j : ℝ) / D.k) ^ 2)
/-- No three robots are on one line. -/
def GeneralPos : Prop :=
  ∀ p ∈ insert D.me (D.seen.image Prod.fst), ∀ q ∈ insert D.me (D.seen.image Prod.fst),
    ∀ r ∈ insert D.me (D.seen.image Prod.fst), p ≠ q → p ≠ r → q ≠ r → ¬ Coll p q r
/-- The view is one of the final stages. -/
def Full : Prop := D.OthersOK ∧ D.MeOK ∧ D.GeneralPos

/-- The robots of the semicircle that still have to go inside. -/
def U : Finset ((ℝ × ℝ) × Fin m) := D.onW.filter fun o => D.rank o.2 < D.k
/-- The observer is on the semicircle and no leader. -/
def MeW : Prop := OnC D.me ∧ ¬ D.Arc D.me
/-- The observer still has to go inside, if its place is the right one. -/
def MeU : Prop := D.MeW ∧ D.sect (D.idx D.me) < D.k
/-- Without a leader: a marked robot has still to go inside, or nobody has. -/
def EndState : Prop :=
  (∃ o ∈ D.U, 0 < D.mark (D.idx o.1)) ∨ (D.MeU ∧ 0 < D.mark (D.idx D.me)) ∨
    (D.U = ∅ ∧ ¬ D.MeU ∧ (D.inner.Nonempty ∨ ¬ OnC D.me))
/-- Some robot can tell the leader its colour. -/
def Told : Prop := (D.Arc D.me ∧ D.arcs.Nonempty) ∨ 1 < D.arcs.card ∨ D.onW.Nonempty ∨ D.MeW
/-- The view is a stage of the last part of the algorithm in which robots may be inside. -/
def Legit : Prop :=
  D.Full ∧ if D.Arc D.me ∨ D.arcs.Nonempty then (∀ o ∈ D.arcs, D.Quiet (D.code o.1)) ∧ D.Told
    else D.EndState

/-- The first free plain slot of sector `j` in the half `s`. -/
def freeSlot (s : ℝ) (j : ℕ) : ℕ :=
  if h : ∃ t : ℕ, 1 ≤ t ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid s ((j - 1) * (2 * D.n) + t) then
    (j - 1) * (2 * D.n) + Nat.find h
  else 0
/-- The marked slot of sector `j` that stands for the colour number `v`. -/
def markSlot (j v : ℕ) : ℕ := (j - 1) * (2 * D.n) + D.n + v

/-- The places robots may take on the semicircle in the last stage. -/
def special : Finset (ℝ × ℝ) :=
  {endL, endR} ∪
    (((Finset.range D.I).filter D.Slot).image (D.grid 1) ∪
      ((Finset.range D.I).filter D.Slot).image (D.grid (-1))) ∪
    ((Finset.range (2 + D.k)).image (D.codePt 1) ∪ (Finset.range (2 + D.k)).image (D.codePt (-1)))
/-- The place `z` and its mirror image are on no line through two places of `special` or of robots,
and at the height of none (repair G12). -/
def GoodPt (z : ℝ × ℝ) : Prop :=
  ∀ z' ∈ ({z, (-z.1, z.2)} : Finset (ℝ × ℝ)),
    (∀ q ∈ D.special ∪ D.others.image Prod.fst, q.2 ≠ z'.2) ∧
      ∀ q ∈ D.special ∪ D.others.image Prod.fst, ∀ q' ∈ D.special ∪ D.others.image Prod.fst,
        q ≠ q' → ¬ Coll z' q q'
/-- The candidates on semicircle `j`, in the upper half of sector `j`. -/
def cand (j : ℕ) (s : ℝ) (t : ℕ) : ℝ × ℝ :=
  polar s (((j - 1) * (2 * D.n) : ℕ) * D.alpha + D.n * D.alpha / (t + 2)) ((j : ℝ) / D.k)
/-- The destination on semicircle `j` in the half `s`: the first good candidate. -/
def innerPt (j : ℕ) (s : ℝ) : ℝ × ℝ :=
  if h : ∃ t, D.GoodPt (D.cand j s t) then D.cand j s (Nat.find h) else D.cand j s 0

/-- Go inside, unless a robot of `T` is higher. -/
def goIn (T : Finset ((ℝ × ℝ) × Fin m)) : Act :=
  if ∃ o ∈ T, D.me.2 < o.1.2 then .stay else .go (D.innerPt (D.sect (D.idx D.me)) (side D.me))

/-! ### Stage 3: to the grid points -/

/-- The robots of the observer's half. -/
def half : Finset ((ℝ × ℝ) × Fin m) :=
  D.others.filter fun o => side o.1 = ownSide D.me ∨ (side o.1 = 0 ∧ side D.me ≠ 0)
/-- The grid point of the observer: its rank in its half, from the diameter robot on. -/
def packPt : ℝ × ℝ :=
  D.grid (ownSide D.me) ((D.half.filter fun o => D.me.2 < o.1.2).card + 1)
/-- **Stage 3** (p. 11): go to the grid point of the own rank if the arc to it is free. -/
def pack : Act :=
  if ∃ o ∈ D.half, min D.packPt.2 D.me.2 ≤ o.1.2 ∧ o.1.2 ≤ max D.packPt.2 D.me.2 then .stay
  else .go D.packPt

/-! ### Stage 4: the leaders -/

/-- The colour of the robot at `z`. -/
def colAt (z : ℝ × ℝ) : Option (Fin m) :=
  if h : ∃ c, (z, c) ∈ D.rest then some h.choose else none
/-- The command for the robot at index `i` of the half `s`; `0` if it needs none. -/
def task (s : ℝ) (i : ℕ) : ℕ :=
  match D.colAt (D.grid s i) with
  | none => 0
  | some c =>
    if D.SameEnds then
      if D.Slot i ∧ D.sect i = D.rank c then 0 else D.mv i (D.freeSlot s (D.rank c))
    else if (endAt (-s), c) ∈ D.seen then D.mv i (D.I + 1)
    else if (endAt s, c) ∈ D.seen then D.mv i (D.I + 2) else 0
/-- The leader may command the robot at index `i` of the half `s`; with two leaders (`two`) each
commands its own half. -/
def CanCmd (two : Prop) (s : ℝ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i < D.I ∧ (s = 1 ∨ s = -1) ∧ (two → s = ownSide D.me) ∧ 0 < D.task s i
/-- The command shown now is still useful, so the leader keeps it. -/
def Keep (two : Prop) : Prop :=
  D.Arc D.me ∧ ∃ i t, t < D.M ∧ D.code D.me = D.mv i t ∧ D.CanCmd two (side D.me) i ∧
    (D.code D.me = D.task (side D.me) i ∨
      (D.SameEnds ∧ ∃ c, D.colAt (D.grid (side D.me) i) = some c ∧ D.Plain t ∧
        D.sect t = D.rank c ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid (side D.me) t))
/-- **The signalling procedure** (pp. 12-13): the point of the signalling arc the leader goes to. -/
def cmd (two : Prop) : ℝ × ℝ :=
  if D.inner.Nonempty ∧
      ¬ (D.SameEnds ∧ (∀ o ∈ D.onW, D.Sorted o) ∧ ∀ o ∈ D.inner, D.Settled o) then
    D.codePt (ownSide D.me) 0
  else if D.Keep two then D.me
  else if h : ∃ i, ∃ s, D.CanCmd two s i then
    if D.CanCmd two (ownSide D.me) (Nat.find h) then
      D.codePt (ownSide D.me) (D.task (ownSide D.me) (Nat.find h))
    else D.codePt (-ownSide D.me) (D.task (-ownSide D.me) (Nat.find h))
  else if ¬ D.SameEnds ∨ ∃ o ∈ D.onW, ¬ D.Sorted o then D.codePt (ownSide D.me) 0
  else D.codePt (ownSide D.me) 1

/-- The other leader `o` has told the observer its number `j`, and the observer has told `o` its
own: go to the slot of sector `j` marked with the number of `o`, or to a free one. -/
def leaveTo (o : (ℝ × ℝ) × Fin m) (j : ℕ) : ℝ × ℝ :=
  if ∃ o' ∈ D.onW, o'.1 = D.grid (side D.me) (D.markSlot j (D.rank o.2)) then
    D.grid (side D.me) (D.freeSlot (side D.me) j)
  else D.grid (side D.me) (D.markSlot j (D.rank o.2))
/-- All others are sorted, and there are two leaders. -/
def leadTwo : Act :=
  if D.U = ∅ then
    if h : ∃ o, o ∈ D.arcs then
      if 2 ≤ D.code h.choose.1 ∧ D.code h.choose.1 ≤ 1 + D.k ∧
          D.code D.me = 1 + D.rank h.choose.2 then
        .go (D.leaveTo h.choose (D.code h.choose.1 - 1))
      else .go (D.codePt (side D.me) (1 + D.rank h.choose.2))
    else .stay
  else .go (D.codePt (side D.me) 1)
/-- The lowest robot on the semicircle is marked, and it is the last that has to go inside: its mark
is the number of the leader's colour. -/
def Mark (v : ℕ) : Prop :=
  (∀ o ∈ D.U, ∀ o' ∈ D.onW, o.1.2 ≤ o'.1.2) ∧
    ∃ o ∈ D.onW, (∀ o' ∈ D.onW, o.1.2 ≤ o'.1.2) ∧ 0 < v ∧ D.mark (D.idx o.1) = v
/-- All others are sorted, and the observer is the only leader. -/
def leadOne : Act :=
  if D.onW.Nonempty ∧ D.Quiet (D.code D.me) then
    if h : ∃ v, D.Mark v then
      if Nat.find h < D.k then .go (D.innerPt (Nat.find h) (side D.me))
      else .go (D.grid (side D.me) (D.freeSlot (side D.me) (Nat.find h)))
    else .stay
  else .go (D.codePt (ownSide D.me) 1)
/-- **The leader's action.** -/
def lead : Act :=
  if D.arcs.Nonempty ∧ ¬ D.SameEnds then
    if D.SmallerEnd (side D.me) ∨ D.inner.Nonempty then .go (D.codePt (side D.me) 0)
    else .go (D.grid (side D.me) (D.freeSlot (side D.me) 1))
  else if D.OthersOK ∧ (D.inner = ∅ ∨ (D.Full ∧ D.Told)) then
    if D.arcs.Nonempty then D.leadTwo else D.leadOne
  else if D.inner.Nonempty then .go (D.codePt (ownSide D.me) 0)
  else .go (D.cmd D.arcs.Nonempty)

/-! ### Stages 4 and 5: the other robots -/

/-- A leader of the observer's half shows the command "the robot at your index goes to `t`", and `t`
is free. -/
def Told2 (t : ℕ) : Prop :=
  D.inner = ∅ ∧ t < D.M ∧ (∃ o ∈ D.arcs, side o.1 = side D.me ∧ D.code o.1 = D.mv (D.idx D.me) t) ∧
    (D.I < t ∨ (1 ≤ t ∧ ∀ o ∈ D.others, o.1 ≠ D.grid (side D.me) t))
/-- **A robot of the semicircle that sees a leader.** -/
def follow : Act :=
  if h : ∃ t, D.Told2 t then
    if D.I < Nat.find h then
      if Nat.find h = D.I + 1 then .jump (side D.me) else .jump (-side D.me)
    else .go (D.grid (side D.me) (Nat.find h))
  else if ¬ D.Legit then .stay
  else if 1 < D.arcs.card then if D.MeU then D.goIn D.U else .stay
  else if D.MeU ∧ ∃ o ∈ D.onW, o.1.2 < D.me.2 then D.goIn D.U
  else if (∀ o ∈ D.onW, D.me.2 ≤ o.1.2) ∧ ∀ o ∈ D.U, o.1.2 ≤ D.me.2 then
    if h : ∃ v, ∃ o ∈ D.arcs, D.rank o.2 = v then
      if D.markSlot (D.sect (D.idx D.me)) (Nat.find h) = D.idx D.me ∨
          ∃ o ∈ D.onW, o.1 = D.grid (side D.me) (D.markSlot (D.sect (D.idx D.me)) (Nat.find h)) then
        .stay
      else .go (D.grid (side D.me) (D.markSlot (D.sect (D.idx D.me)) (Nat.find h)))
    else .stay
  else .stay

/-- The only robot in sight that is not sorted, if it may see nothing wrong itself. -/
def Skip (o : (ℝ × ℝ) × Fin m) : Prop :=
  D.EndState ∧ D.inner = ∅ ∧ D.SameEnds ∧ ¬ D.Sorted o ∧ ∀ o' ∈ D.onW, ¬ D.Sorted o' → o' = o
/-- Another robot is as low as the observer. -/
def Tie : Prop := ∃ o ∈ D.onW, ¬ D.Skip o ∧ o.1.2 = D.me.2
/-- **A robot of the semicircle that sees no leader**: the last robots go inside, or a leader is
elected. -/
def unled : Act :=
  if D.Legit then
    if ¬ D.MeU then .stay
    else if D.mark (D.idx D.me) = 0 then D.goIn (D.U.filter fun o => D.mark (D.idx o.1) = 0)
    else if ∃ o ∈ D.U, D.mark (D.idx o.1) = 0 then .stay
    else D.goIn D.U
  else if ∃ o ∈ D.onW, ¬ D.Skip o ∧ o.1.2 < D.me.2 then .stay
  else if D.Tie ∧ ¬ D.SameEnds ∧ ¬ D.SmallerEnd (side D.me) then .stay
  else if D.inner.Nonempty then .go (D.codePt (ownSide D.me) 0)
  else .go (D.cmd (D.Tie ∧ D.SameEnds))

/-- **The stages 3 to 5.** -/
def act : Act :=
  if D.k ≤ 1 then if OnC D.me then .stay else .project
  else if ¬ OnC D.me then if D.Legit then .stay else .project
  else if ¬ D.GridOK then if D.inner = ∅ then D.pack else .stay
  else if D.Arc D.me then D.lead
  else if D.arcs.Nonempty then D.follow
  else D.unled

end DiscView

/-! ## Stages 1 and 2: the triangular configuration and the projection

`z` is the robot's own position and `S` the set of the positions in sight, in one coordinate
system whose second axis is the agreed one. -/

section Rule

open Classical

/-- No robot is to the left, and none is below on the same vertical line. -/
def LeftTerm (z : P) (S : Finset P) : Prop := ∀ q ∈ S, z 0 < q 0 ∨ (q 0 = z 0 ∧ z 1 ≤ q 1)
/-- No robot is to the right, and none is below on the same vertical line. -/
def RightTerm (z : P) (S : Finset P) : Prop := ∀ q ∈ S, q 0 < z 0 ∨ (q 0 = z 0 ∧ z 1 ≤ q 1)

/-- The abscissa of the centre of the semicircle with the diameter `a b`. -/
def midX (a b : P) : ℝ := (a 0 + b 0) / 2
/-- Its radius. -/
def radius (a b : P) : ℝ := |b 0 - a 0| / 2
/-- `q` is in the closed disc with the diameter `a b` (for `a`, `b` on one level). -/
def InDisc (a b q : P) : Prop := (q 0 - midX a b) ^ 2 + (q 1 - a 1) ^ 2 ≤ radius a b ^ 2
/-- `q` is above the line `a b` in the right-angled isosceles triangle, or below it in the
semicircle. -/
def InRegion (a b q : P) : Prop :=
  (a 1 < q 1 ∧ q 1 - a 1 ≤ radius a b - |q 0 - midX a b|) ∨ (q 1 < a 1 ∧ InDisc a b q)

/-- A terminal robot sees a partner on its level, and all others in the region of the two. -/
def Hold (z : P) (S : Finset P) : Prop :=
  ∃ b ∈ S, b 1 = z 1 ∧ b 0 ≠ z 0 ∧ ∀ q ∈ S, q ≠ b → InRegion z b q

/-- The point of the level `y` such that all of `S` is below the line of slope `1` through it. -/
def dropL (S : Finset P) (y : ℝ) : P := !₂[y - highOf S (fun q => q 1 - q 0), y]
/-- The point of the level `y` such that all of `S` is below the line of slope `-1` through it. -/
def dropR (S : Finset P) (y : ℝ) : P := !₂[highOf S (fun q => q 1 + q 0) - y, y]
/-- The level of the lowest robot. -/
def bottom (S : Finset P) : ℝ := lowOf S (fun q => q 1)

/-- The lowest one of the leftmost robots in sight. -/
def leftEnd (S : Finset P) : P :=
  !₂[lowOf S (fun q => q 0), lowOf (S.filter fun q => q 0 = lowOf S (fun q => q 0)) (fun q => q 1)]
/-- The lowest one of the rightmost robots in sight. -/
def rightEnd (S : Finset P) : P :=
  !₂[highOf S (fun q => q 0), lowOf (S.filter fun q => q 0 = highOf S (fun q => q 0)) (fun q => q 1)]

/-- The distance to the nearest robot. -/
def near (z : P) (S : Finset P) : ℝ := lowOf S (fun q => dist q z)
/-- `h`: the least positive horizontal distance to a robot in sight (repair G5). -/
def horiz (z : P) (S : Finset P) : ℝ := lowOf (S.filter fun q => q 0 ≠ z 0) (fun q => |q 0 - z 0|)

/-- **The projection of stage 2** (Case C.2, p. 9): vertically down to the semicircle; if a robot is
vertically below, first `h / 3` to the side and half of the way to the diameter (repairs G4, G7). -/
def project (a b z : P) (S : Finset P) : P :=
  if ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1 then
    !₂[z 0 + (if z 0 ≤ midX a b then 1 else -1) * (horiz z S / 3), (z 1 + a 1) / 2]
  else !₂[z 0, a 1 - √(radius a b ^ 2 - (z 0 - midX a b) ^ 2)]

/-- Unit coordinates: centre at the middle of `a b`, and half of `a b` as the unit. -/
def unit (a b q : P) : ℝ × ℝ :=
  ((q 0 - midX a b) / radius a b, (q 1 - a 1) / radius a b)
/-- The view in unit coordinates. -/
def discView {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) : DiscView m :=
  ⟨unit a b z, V.image fun o => (unit a b o.1, o.2)⟩

/-- An action of the stages 3 to 5 as a destination. -/
def perform (a b z : P) (S : Finset P) : Act → P
  | .stay => z
  | .project => project a b z S
  | .jump s =>
    if s < 0 then dropL (insert z S) (bottom (insert z S) - radius a b)
    else dropR (insert z S) (bottom (insert z S) - radius a b)
  | .go u => !₂[midX a b + radius a b * u.1, a 1 + radius a b * u.2]

/-- The two extreme robots in sight are on one level, and all others, the observer included, are in
their region. -/
def Shaped (a b z : P) (S : Finset P) : Prop :=
  a 1 = b 1 ∧ InRegion a b z ∧ ∀ q ∈ S, q ≠ a → q ≠ b → InRegion a b q

/-- **The rule in a view of that shape**: stage 2 for the robots above the diameter (the lowest go
first) and inside the semicircle, and the stages 3 to 5 once nobody is above. -/
def shapedDest {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if a 1 < z 1 then if ∃ q ∈ S, a 1 < q 1 ∧ q 1 < z 1 then z else project a b z S
  else if ∃ q ∈ S, a 1 < q 1 then
    if (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = radius a b ^ 2 then z else project a b z S
  else perform a b z S (discView a b z V).act

/-- There are robots on both sides on the observer's level. -/
def Between (z : P) (S : Finset P) : Prop :=
  (∃ q ∈ S, q 1 = z 1 ∧ q 0 < z 0) ∧ ∃ q ∈ S, q 1 = z 1 ∧ z 0 < q 0
/-- **Case B of stage 1** (pp. 7-8, repairs G1 and G5): an inner robot of the lowest level, or one on
the level of an extreme robot (repair G8), moves up. -/
def Inner (a b z : P) (S : Finset P) : Prop :=
  Between z S ∧ ((∀ q ∈ S, z 1 ≤ q 1) ∨ a 1 = z 1 ∨ b 1 = z 1)

/-- The other robots on the level of `e`. -/
def levelOf (e : P) (S : Finset P) : Finset P := S.filter fun q => q 1 = e 1 ∧ q 0 ≠ e 0
/-- The nearest robot on the level of `e`, on the side `s`. -/
def partner (s : ℝ) (e : P) (S : Finset P) : P :=
  !₂[e 0 + s * lowOf (levelOf e S) (fun q => |q 0 - e 0|), e 1]
/-- **Repair G8**: the observer is in the semicircle of `e` and its partner, and sees a robot below
that is outside, which it may hide from `e`. -/
def Hides (e p z : P) (S : Finset P) : Prop :=
  (levelOf e S).Nonempty ∧ z 1 < e 1 ∧ InDisc e p z ∧ ∃ q ∈ S, q 1 < e 1 ∧ ¬ InDisc e p q
/-- It goes vertically up, just over the diameter, unless a robot is in the way. -/
def expose (e p z : P) (S : Finset P) : P :=
  if ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ e 1 then z
  else if (S.filter fun q => e 1 < q 1).Nonempty then
    !₂[z 0, e 1 + min (radius e p - |z 0 - midX e p|)
      (lowOf (S.filter fun q => e 1 < q 1) (fun q => q 1 - e 1)) / 3]
  else !₂[z 0, e 1 + (radius e p - |z 0 - midX e p|) / 3]

/-- **The rule of Con-SemCirc-Separation with the repairs**, on the robot's own position `z` and the
coloured positions `V` in sight. -/
def rule {m : ℕ} (z : P) (V : Finset (P × Fin m)) : P :=
  let S := V.image Prod.fst
  let a := leftEnd S
  let b := rightEnd S
  if LeftTerm z S ∨ RightTerm z S then
    if Hold z S then z
    else if RightTerm z S then dropR (insert z S) (bottom (insert z S))
    else dropL (insert z S) (bottom (insert z S))
  else if Shaped a b z S then shapedDest a b z V S
  else if Inner a b z S then !₂[z 0, z 1 + near z S / 3]
  else if Hides a (partner 1 a S) z S then expose a (partner 1 a S) z S
  else if Hides b (partner (-1) b S) z S then expose b (partner (-1) b S) z S
  else z

end Rule

/-- **The program** Con-SemCirc-Separation with the repairs: one program for every number of robots
and of colours.  It reads the positions and colours in sight, not its own colour. -/
def program : ColouredProgram axes_v_opaque.multiplicity.level :=
  ⟨fun m v => rule (m := m) v.own (show Finset (P × Fin m) from v.others)⟩

/-! ## Equivariance: a change of the unit of length and of the origin -/

section Equivariance

open Classical

/-- The change of coordinates with the unit `l` and the origin `t`; both axes keep their direction. -/
def tr (l : ℝ) (t : P) (q : P) : P := !₂[l * q 0 + t 0, l * q 1 + t 1]

@[simp] theorem tr_zero (l : ℝ) (t q : P) : tr l t q 0 = l * q 0 + t 0 := by simp [tr]
@[simp] theorem tr_one (l : ℝ) (t q : P) : tr l t q 1 = l * q 1 + t 1 := by simp [tr]

/-- Points of the plane with the same coordinates are equal. -/
theorem P_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

variable {l : ℝ} (hl : 0 < l)
include hl

theorem aff_lt (c x y : ℝ) : l * x + c < l * y + c ↔ x < y := by
  rw [add_lt_add_iff_right]; exact mul_lt_mul_iff_right₀ hl
theorem aff_le (c x y : ℝ) : l * x + c ≤ l * y + c ↔ x ≤ y := by
  rw [add_le_add_iff_right]; exact mul_le_mul_iff_right₀ hl
theorem aff_eq (c x y : ℝ) : l * x + c = l * y + c ↔ x = y := by
  rw [add_left_inj]; exact mul_right_inj' hl.ne'

theorem tr_injective (t : P) : Function.Injective (tr l t) := by
  intro p q h
  have h0 := congrArg (fun u : P => u 0) h
  have h1 := congrArg (fun u : P => u 1) h
  simp only [tr_zero, tr_one] at h0 h1
  exact P_ext ((aff_eq hl _ _ _).1 h0) ((aff_eq hl _ _ _).1 h1)

omit hl in
/-- The least value over an image. -/
theorem lowOf_image {A B : Type} [DecidableEq B] (S : Finset A) (g : A → B) (f : B → ℝ) :
    lowOf (S.image g) f = lowOf S (fun q => f (g q)) := by
  unfold lowOf
  by_cases h : S.Nonempty
  · rw [dite_eq_left h, dite_eq_left (h.image g), Finset.inf'_image]; rfl
  · rw [dite_eq_right h, dite_eq_right (by simpa using h)]

/-- The least value of an affine function of `g`. -/
theorem lowOf_affine {A : Type} {S : Finset A} (hS : S.Nonempty) {f g : A → ℝ} {c : ℝ}
    (h : ∀ q ∈ S, f q = l * g q + c) : lowOf S f = l * lowOf S g + c := by
  unfold lowOf
  rw [dite_eq_left hS, dite_eq_left hS]
  apply le_antisymm
  · obtain ⟨q, hq, he⟩ := S.exists_mem_eq_inf' hS g
    rw [he, ← h q hq]; exact Finset.inf'_le _ hq
  · refine Finset.le_inf' _ _ fun q hq => ?_
    rw [h q hq, aff_le hl]; exact Finset.inf'_le _ hq

/-- The least value of a multiple of `g`; the set may be empty. -/
theorem lowOf_scale {A : Type} (S : Finset A) {f g : A → ℝ}
    (h : ∀ q ∈ S, f q = l * g q) : lowOf S f = l * lowOf S g := by
  by_cases hS : S.Nonempty
  · have := lowOf_affine hl hS (f := f) (g := g) (c := 0) (fun q hq => by rw [h q hq, add_zero])
    rwa [add_zero] at this
  · simp [lowOf, hS]

theorem highOf_affine {A : Type} {S : Finset A} (hS : S.Nonempty) {f g : A → ℝ} {c : ℝ}
    (h : ∀ q ∈ S, f q = l * g q + c) : highOf S f = l * highOf S g + c := by
  unfold highOf
  rw [lowOf_affine hl hS (f := fun q => -f q) (g := fun q => -g q) (c := -c)
    (fun q hq => by rw [h q hq]; ring)]
  ring

omit hl in
theorem highOf_image {A B : Type} [DecidableEq B] (S : Finset A) (g : A → B) (f : B → ℝ) :
    highOf (S.image g) f = highOf S (fun q => f (g q)) := by
  unfold highOf; rw [lowOf_image]

variable (t : P) (z a b : P) (S : Finset P)

theorem leftTerm_tr : LeftTerm (tr l t z) (S.image (tr l t)) ↔ LeftTerm z S := by
  simp only [LeftTerm, Finset.forall_mem_image, tr_zero, tr_one, aff_lt hl, aff_le hl, aff_eq hl]
theorem rightTerm_tr : RightTerm (tr l t z) (S.image (tr l t)) ↔ RightTerm z S := by
  simp only [RightTerm, Finset.forall_mem_image, tr_zero, tr_one, aff_lt hl, aff_le hl, aff_eq hl]

omit hl in
theorem midX_tr : midX (tr l t a) (tr l t b) = l * midX a b + t 0 := by
  simp only [midX, tr_zero]; ring
theorem radius_tr : radius (tr l t a) (tr l t b) = l * radius a b := by
  simp only [radius, tr_zero]
  rw [show l * b 0 + t 0 - (l * a 0 + t 0) = l * (b 0 - a 0) by ring, abs_mul, abs_of_pos hl]
  ring

theorem inDisc_tr (q : P) : InDisc (tr l t a) (tr l t b) (tr l t q) ↔ InDisc a b q := by
  simp only [InDisc, midX_tr, radius_tr hl, tr_zero, tr_one]
  rw [show (l * q 0 + t 0 - (l * midX a b + t 0)) ^ 2 + (l * q 1 + t 1 - (l * a 1 + t 1)) ^ 2 =
    l ^ 2 * ((q 0 - midX a b) ^ 2 + (q 1 - a 1) ^ 2) by ring, mul_pow]
  exact mul_le_mul_iff_right₀ (by positivity)

omit hl in
theorem sub_tr (c x y : ℝ) : l * x + c - (l * y + c) = l * (x - y) := by ring

theorem abs_tr (c x y : ℝ) : |l * x + c - (l * y + c)| = l * |x - y| := by
  rw [sub_tr, abs_mul, abs_of_pos hl]

theorem inRegion_tr (q : P) : InRegion (tr l t a) (tr l t b) (tr l t q) ↔ InRegion a b q := by
  simp only [InRegion, inDisc_tr hl, midX_tr, radius_tr hl, tr_zero, tr_one, aff_lt hl, abs_tr hl]
  rw [sub_tr, ← mul_sub, mul_le_mul_iff_right₀ hl]

theorem tr_ne (p q : P) : tr l t p ≠ tr l t q ↔ p ≠ q := (tr_injective hl t).ne_iff

theorem hold_tr : Hold (tr l t z) (S.image (tr l t)) ↔ Hold z S := by
  simp only [Hold, Finset.exists_mem_image, Finset.forall_mem_image, tr_ne hl, inRegion_tr hl]
  simp only [tr_zero, tr_one, aff_eq hl, ne_eq]

theorem dropL_tr (hS : S.Nonempty) (y : ℝ) :
    dropL (S.image (tr l t)) (l * y + t 1) = tr l t (dropL S y) := by
  have h : highOf (S.image (tr l t)) (fun q => q 1 - q 0) =
      l * highOf S (fun q => q 1 - q 0) + (t 1 - t 0) := by
    rw [highOf_image]
    exact highOf_affine hl hS fun q _ => by simp only [tr_zero, tr_one]; ring
  refine P_ext ?_ ?_
  · simp only [dropL, h, tr_zero]; simp; ring
  · simp [dropL]

theorem dropR_tr (hS : S.Nonempty) (y : ℝ) :
    dropR (S.image (tr l t)) (l * y + t 1) = tr l t (dropR S y) := by
  have h : highOf (S.image (tr l t)) (fun q => q 1 + q 0) =
      l * highOf S (fun q => q 1 + q 0) + (t 1 + t 0) := by
    rw [highOf_image]
    exact highOf_affine hl hS fun q _ => by simp only [tr_zero, tr_one]; ring
  refine P_ext ?_ ?_
  · simp only [dropR, h, tr_zero]; simp; ring
  · simp [dropR]

theorem bottom_tr (hS : S.Nonempty) : bottom (S.image (tr l t)) = l * bottom S + t 1 := by
  unfold bottom
  rw [lowOf_image]
  exact lowOf_affine hl hS fun q _ => tr_one _ _ _

theorem lowX_tr (hS : S.Nonempty) :
    lowOf (S.image (tr l t)) (fun q => q 0) = l * lowOf S (fun q => q 0) + t 0 := by
  rw [lowOf_image]; exact lowOf_affine hl hS fun q _ => tr_zero _ _ _
theorem highX_tr (hS : S.Nonempty) :
    highOf (S.image (tr l t)) (fun q => q 0) = l * highOf S (fun q => q 0) + t 0 := by
  rw [highOf_image]; exact highOf_affine hl hS fun q _ => tr_zero _ _ _

omit hl in
/-- The least value is attained. -/
theorem lowOf_mem {A : Type} {S : Finset A} (hS : S.Nonempty) (f : A → ℝ) :
    ∃ q ∈ S, f q = lowOf S f := by
  obtain ⟨q, hq, he⟩ := S.exists_mem_eq_inf' hS f
  exact ⟨q, hq, by rw [lowOf, dite_eq_left hS, he]⟩

theorem leftEnd_tr (hS : S.Nonempty) : leftEnd (S.image (tr l t)) = tr l t (leftEnd S) := by
  have hf : ((S.image (tr l t)).filter fun q => q 0 = l * lowOf S (fun q => q 0) + t 0) =
      (S.filter fun q => q 0 = lowOf S (fun q => q 0)).image (tr l t) := by
    rw [Finset.filter_image]; congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [tr_zero, aff_eq hl]
  have hne : (S.filter fun q => q 0 = lowOf S (fun q => q 0)).Nonempty := by
    obtain ⟨q, hq, he⟩ := lowOf_mem hS (fun q : P => q 0)
    exact ⟨q, Finset.mem_filter.2 ⟨hq, he⟩⟩
  unfold leftEnd
  rw [lowX_tr hl t S hS, hf]
  have h2 := bottom_tr hl t _ hne
  unfold bottom at h2
  rw [h2]
  exact P_ext (by simp) (by simp)

theorem rightEnd_tr (hS : S.Nonempty) : rightEnd (S.image (tr l t)) = tr l t (rightEnd S) := by
  have hf : ((S.image (tr l t)).filter fun q => q 0 = l * highOf S (fun q => q 0) + t 0) =
      (S.filter fun q => q 0 = highOf S (fun q => q 0)).image (tr l t) := by
    rw [Finset.filter_image]; congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [tr_zero, aff_eq hl]
  have hne : (S.filter fun q => q 0 = highOf S (fun q => q 0)).Nonempty := by
    obtain ⟨q, hq, he⟩ := lowOf_mem hS (fun q : P => -q 0)
    exact ⟨q, Finset.mem_filter.2 ⟨hq, by simp only [highOf]; rw [← he, neg_neg]⟩⟩
  unfold rightEnd
  rw [highX_tr hl t S hS, hf]
  have h2 := bottom_tr hl t _ hne
  unfold bottom at h2
  rw [h2]
  exact P_ext (by simp) (by simp)

theorem dist_tr (p q : P) : dist (tr l t p) (tr l t q) = l * dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, tr_zero, tr_one, Real.dist_eq, abs_tr hl]
  rw [show (l * |p 0 - q 0|) ^ 2 + (l * |p 1 - q 1|) ^ 2 =
    l ^ 2 * (|p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hl.le]

theorem near_tr : near (tr l t z) (S.image (tr l t)) = l * near z S := by
  unfold near
  rw [lowOf_image]
  exact lowOf_scale hl S fun q _ => dist_tr hl t q z

theorem horiz_tr : horiz (tr l t z) (S.image (tr l t)) = l * horiz z S := by
  unfold horiz
  rw [Finset.filter_image, lowOf_image]
  have hf : (S.filter fun q => tr l t q 0 ≠ tr l t z 0) = S.filter fun q => q 0 ≠ z 0 :=
    Finset.filter_congr fun q _ => by rw [tr_zero, tr_zero, ne_eq, aff_eq hl]
  rw [hf]
  exact lowOf_scale hl _ fun q _ => by rw [tr_zero, tr_zero, abs_tr hl]

theorem project_tr :
    project (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) = tr l t (project a b z S) := by
  have hc : (∃ q ∈ S.image (tr l t), q 0 = tr l t z 0 ∧ q 1 < tr l t z 1) ↔
      ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1 := by
    simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl]
  unfold project
  by_cases h : ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, horiz_tr hl]
    simp only [midX_tr, tr_zero, aff_le hl]
    split_ifs
    all_goals
      refine P_ext ?_ ?_
      · simp; ring
      · simp; ring
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h]
    refine P_ext (by simp) ?_
    simp only [midX_tr, radius_tr hl, tr_zero, tr_one]
    rw [show (l * radius a b) ^ 2 - (l * z 0 + t 0 - (l * midX a b + t 0)) ^ 2 =
      l ^ 2 * (radius a b ^ 2 - (z 0 - midX a b) ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hl.le]
    simp; ring

/-- **The unit coordinates do not depend on the unit of length and the origin.** -/
theorem unit_tr (q : P) : unit (tr l t a) (tr l t b) (tr l t q) = unit a b q := by
  simp only [unit, midX_tr, radius_tr hl, tr_zero, tr_one, sub_tr]
  rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl.ne']

/-- The same change of coordinates on coloured positions. -/
def trc {m : ℕ} (l : ℝ) (t : P) (o : P × Fin m) : P × Fin m := (tr l t o.1, o.2)

theorem discView_tr {m : ℕ} (V : Finset (P × Fin m)) :
    discView (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) = discView a b z V := by
  unfold discView
  rw [unit_tr hl, Finset.image_image]
  congr 1
  refine Finset.image_congr fun o _ => ?_
  simp only [Function.comp, trc, unit_tr hl]

theorem perform_tr (x : Act) :
    perform (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) x =
      tr l t (perform a b z S x) := by
  have hne : (insert z S).Nonempty := Finset.insert_nonempty _ _
  have hy : bottom ((insert z S).image (tr l t)) - l * radius a b =
      l * (bottom (insert z S) - radius a b) + t 1 := by rw [bottom_tr hl t _ hne]; ring
  cases x with
  | stay => rfl
  | project => exact project_tr hl t z a b S
  | jump s =>
    simp only [perform, radius_tr hl]
    rw [← Finset.image_insert, hy]
    split_ifs
    · exact dropL_tr hl t _ hne _
    · exact dropR_tr hl t _ hne _
  | go u =>
    simp only [perform, radius_tr hl, midX_tr]
    refine P_ext ?_ ?_
    · simp; ring
    · simp; ring

theorem shaped_tr :
    Shaped (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) ↔ Shaped a b z S := by
  simp only [Shaped, Finset.forall_mem_image, tr_ne hl, inRegion_tr hl]
  simp only [tr_one, aff_eq hl]

theorem shapedDest_tr {m : ℕ} (V : Finset (P × Fin m)) :
    shapedDest (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (shapedDest a b z V S) := by
  have hon : (l * z 0 + t 0 - (l * midX a b + t 0)) ^ 2 + (l * z 1 + t 1 - (l * a 1 + t 1)) ^ 2 =
      (l * radius a b) ^ 2 ↔ (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = radius a b ^ 2 := by
    rw [show (l * z 0 + t 0 - (l * midX a b + t 0)) ^ 2 + (l * z 1 + t 1 - (l * a 1 + t 1)) ^ 2 =
      l ^ 2 * ((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2) by ring, mul_pow]
    exact mul_right_inj' (by positivity)
  unfold shapedDest
  rw [discView_tr hl, perform_tr hl, project_tr hl]
  simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_lt hl, midX_tr, radius_tr hl, hon]
  split_ifs <;> rfl

theorem inner_tr :
    Inner (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) ↔ Inner a b z S := by
  simp only [Inner, Between, Finset.exists_mem_image, Finset.forall_mem_image, tr_zero, tr_one,
    aff_eq hl, aff_lt hl, aff_le hl]

theorem levelOf_tr (e : P) :
    levelOf (tr l t e) (S.image (tr l t)) = (levelOf e S).image (tr l t) := by
  unfold levelOf
  rw [Finset.filter_image]; congr 1
  exact Finset.filter_congr fun q _ => by simp only [tr_zero, tr_one, ne_eq, aff_eq hl]

theorem partner_tr (s : ℝ) (e : P) :
    partner s (tr l t e) (S.image (tr l t)) = tr l t (partner s e S) := by
  have h : lowOf (levelOf (tr l t e) (S.image (tr l t))) (fun q => |q 0 - tr l t e 0|) =
      l * lowOf (levelOf e S) (fun q => |q 0 - e 0|) := by
    rw [levelOf_tr hl, lowOf_image]
    exact lowOf_scale hl _ fun q _ => by rw [tr_zero, tr_zero, abs_tr hl]
  unfold partner
  rw [h]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem hides_tr (e p : P) :
    Hides (tr l t e) (tr l t p) (tr l t z) (S.image (tr l t)) ↔ Hides e p z S := by
  simp only [Hides, levelOf_tr hl, Finset.image_nonempty, Finset.exists_mem_image, inDisc_tr hl]
  simp only [tr_one, aff_lt hl]

theorem expose_tr (e p : P) :
    expose (tr l t e) (tr l t p) (tr l t z) (S.image (tr l t)) = tr l t (expose e p z S) := by
  have hf : ((S.image (tr l t)).filter fun q => l * e 1 + t 1 < q 1) =
      (S.filter fun q => e 1 < q 1).image (tr l t) := by
    rw [Finset.filter_image]; congr 1
    exact Finset.filter_congr fun q _ => by rw [tr_one, aff_lt hl]
  have hlow : lowOf ((S.filter fun q => e 1 < q 1).image (tr l t))
      (fun q => q 1 - (l * e 1 + t 1)) =
      l * lowOf (S.filter fun q => e 1 < q 1) (fun q => q 1 - e 1) := by
    rw [lowOf_image]
    exact lowOf_scale hl _ fun q _ => by rw [tr_one, sub_tr]
  have hw : l * radius e p - l * |z 0 - midX e p| = l * (radius e p - |z 0 - midX e p|) := by ring
  unfold expose
  simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl, aff_le hl, hf, hlow,
    Finset.image_nonempty, midX_tr, radius_tr hl, abs_tr hl, hw]
  split_ifs
  · rfl
  · rw [← mul_min_of_nonneg _ _ hl.le]
    refine P_ext (by simp) ?_
    simp; ring
  · refine P_ext (by simp) ?_
    simp; ring

/-- **Equivariance under a change of the unit of length and of the origin.** -/
theorem rule_tr {m : ℕ} (V : Finset (P × Fin m)) :
    rule (tr l t z) (V.image (trc l t)) = tr l t (rule z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold rule
  simp only [hS]
  generalize hSS : V.image Prod.fst = S
  have hins : (insert z S).Nonempty := Finset.insert_nonempty _ _
  simp only [leftTerm_tr hl, rightTerm_tr hl, hold_tr hl, ← Finset.image_insert,
    bottom_tr hl t _ hins, dropL_tr hl t _ hins, dropR_tr hl t _ hins]
  by_cases hT : LeftTerm z S ∨ RightTerm z S
  · rw [ite_eq_left hT, ite_eq_left hT]
    split_ifs <;> rfl
  · rw [ite_eq_right hT, ite_eq_right hT]
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hT (Or.inl (by rw [h]; intro q hq; simp at hq))
    simp only [leftEnd_tr hl t S hne, rightEnd_tr hl t S hne, partner_tr hl, shaped_tr hl,
      shapedDest_tr hl, inner_tr hl, hides_tr hl, expose_tr hl, near_tr hl]
    split_ifs
    · rfl
    · refine P_ext (by simp) ?_
      simp; ring
    · rfl
    · rfl
    · rfl

end Equivariance

/-! ## The bridge: a round of the engine is an abstract step -/

section Bridge

open Classical

/-- The reflection in the agreed axis (`s = -1`) or the identity (`s = 1`). -/
def flip (s : ℝ) (q : P) : P := !₂[s * q 0, q 1]

/-- **A one-axis frame reduces to one sign**: its local coordinates are those of the global frame or
of its mirror image, up to the unit of length and the origin. -/
theorem toLocal_eq_tr (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ t : P, ∀ x, F.toLocal x = tr F.scale t (flip s x) := by
  have hO := F.orthogonal
  have e00 := congrFun (congrFun hO 0) 0
  have e01 := congrFun (congrFun hO 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e00 e01
  rw [e01] at e00
  refine ⟨F.R 0 0, ?_, !₂[-(F.scale * (F.R 0 0 * F.origin 0)), -(F.scale * F.origin 1)], ?_⟩
  · have : (F.R 0 0 - 1) * (F.R 0 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro x
    refine P_ext ?_ ?_
    · simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, tr, flip]; ring
    · simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11, e01, tr, flip]; ring

theorem flip_flip {s : ℝ} (hs : s = 1 ∨ s = -1) (q : P) : flip s (flip s q) = q := by
  refine P_ext ?_ (by simp [flip])
  rcases hs with rfl | rfl <;> simp [flip]

variable {n m : ℕ}

/-- The coloured positions robot `i` has in sight, in global coordinates. -/
def globalView (col : Fin n → Fin m) (p : Config n) (i : Fin n) : Finset (P × Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque p i j).image fun j => (p j, col j)

/-- The destination of robot `i` when its local `+x` direction is `s` times the global one. -/
def absDest (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : P :=
  flip s (rule (flip s (p i)) ((globalView col p i).image fun o => (flip s o.1, o.2)))

/-- **The abstract step**: the robots of `σ` go to their destinations, with one sign per robot. -/
def absStep (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) : Config n :=
  fun i => if i ∈ σ then absDest col (s i) p i else p i

/-- The coloured view of the engine is the global view in local coordinates. -/
theorem engine_view (col : Fin n → Fin m) (p : Config n) (i : Fin n) (F : Frame) :
    (sightColoredRobots .unlimited (fun c i j => axes_v_opaque.sight c i j) F p col i).toFinset =
      (globalView col p i).image fun o => (F.toLocal o.1, o.2) := by
  ext o
  simp only [sightColoredRobots, globalView, sightRobots, visibleRobots, Multiset.mem_toFinset,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨j, ⟨⟨hj, -⟩, hs⟩, rfl⟩
    exact ⟨_, ⟨j, ⟨hj, hs⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, ⟨hj, hs⟩, rfl⟩, rfl⟩
    exact ⟨j, ⟨⟨hj, trivial⟩, hs⟩, rfl⟩

/-- **The destination of the program in a one-axis frame**, read in global coordinates. -/
theorem toGlobal_rule (col : Fin n → Fin m) (p : Config n) (i : Fin n) (F : Frame)
    (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      F.toGlobal (rule (F.toLocal (p i))
        ((globalView col p i).image fun o => (F.toLocal o.1, o.2))) = absDest col s p i := by
  obtain ⟨s, hs, t, ht⟩ := toLocal_eq_tr F h01 h11
  refine ⟨s, hs, ?_⟩
  have hV : ((globalView col p i).image fun o => (F.toLocal o.1, o.2)) =
      ((globalView col p i).image fun o => (flip s o.1, o.2)).image (trc F.scale t) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun o _ => ?_
    simp only [Function.comp, trc, ht]
  rw [hV, ht (p i), rule_tr F.scale_pos]
  have := ht (absDest col s p i)
  rw [absDest, flip_flip hs] at this
  rw [← this, Frame.toGlobal_toLocal]
  rfl

/-- **One round of the engine**, for any program state: an active robot goes to `absDest`. -/
theorem engine_round (j0 : Fin m) (σ : Set (Fin n)) (adv : (colouredSystem axes_v_opaque n m).Adv)
    (hF : FramesOk (n := n) (framesValue axes_v_opaque.frames) adv) (p : Config n) (col : Fin n → Fin m)
    (c : Common.Configuration (colouredSystem axes_v_opaque n m) (Fin m))
    (hc : c = fun i => ((p i, col i), col i)) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      Common.step (colouredSystem axes_v_opaque n m) (progAlg axes_v_opaque program n m j0) σ adv c =
        fun i => ((absStep col σ s p i, col i), col i) := by
  let fr : Fin n → Frame := PlaneAdv.frames (n := n) adv
  have hR : ∀ i, (fr i).R 0 1 = 0 ∧ (fr i).R 1 1 = 1 := fun i =>
    mem_oneAxisFrames_similarity.1 (hF i)
  choose s hs hd using fun i => toGlobal_rule col p i (fr i) (hR i).1 (hR i).2
  refine ⟨s, hs, ?_⟩
  subst hc
  funext i
  by_cases hi : i ∈ σ
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
      have h1 : absStep col σ s p i = absDest col (s i) p i := ite_eq_left hi
      refine Eq.trans ?_ h1.symm
      rw [← hd i, ← engine_view]
      rfl
    · exact Common.step_active_light _ _ _ _ _ hi
    · exact Common.step_active _ _ _ _ _ hi
  · refine (Common.step_inactive _ _ _ _ _ hi).trans ?_
    have h1 : absStep col σ s p i = p i := ite_eq_right hi
    rw [h1]

/-- **The bridge.**  In every admitted run of the program the colours stay fixed, and every round is
an abstract step with one sign per robot and round. -/
theorem run_eq_absStep (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque program w j0)
    (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = absStep w.col (e.sched t) (s t) (e.pos t) := by
  obtain ⟨h0, -, hfr⟩ := he
  have hF : ∀ t, FramesOk (framesValue axes_v_opaque.frames) (e.adv t) := hfr
  have hconf : ∀ t, e.conf t = fun i => ((e.pos t i, w.col i), w.col i) := by
    intro t
    induction t with
    | zero => rw [h0]; funext i; simp only [SepRun.pos, h0]; rfl
    | succ t ih =>
      obtain ⟨s, -, hst⟩ := engine_round j0 (e.sched t) (e.adv t) (hF t) (e.pos t) w.col _ ih
      have hstep := (e.step_eq t).trans hst
      funext i
      have hi := congrFun hstep i
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · rw [hi]
      · rw [hi]
  choose s hs hst using fun t =>
    engine_round j0 (e.sched t) (e.adv t) (hF t) (e.pos t) w.col _ (hconf t)
  refine ⟨s, hs, ?_, fun t => ?_⟩
  · funext i; simp only [SepRun.pos, h0]; rfl
  · funext i
    have hi := congrFun ((e.step_eq t).trans (hst t)) i
    show (e.conf (t + 1) i).1.1 = _
    rw [hi]

/-- **What a proof about the abstract step gives for the model**: if every abstract run of a fair
schedule from the start meets the epoch bound, then the program does (`TimeBound`). -/
theorem timeBound_of_abstract (w : model_v_opaque.World) (B : ℕ)
    (h : ∀ (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ) (p : ℕ → Config w.1.n),
      IsSSync σ → (∀ t i, s t i = 1 ∨ s t i = -1) → p 0 = w.1.start →
      (∀ t, p (t + 1) = absStep w.1.col (σ t) (s t) (p t)) →
      ∀ T, EpochsBetween σ B 0 T → opaqueGoal.holdsFrom w.1.col p T) :
    TimeBound axes_v_opaque opaqueGoal program w.1 w.junk B := by
  intro e he T hT
  obtain ⟨s, hs, h0, hstep⟩ := run_eq_absStep w.1 _ e he
  exact h e.sched s e.pos he.2.1 hs h0 hstep T hT

/-- **What P7 has to supply**: one constant `C` such that every abstract run is stationary and
separated after `C * n` epochs.  This implies `Theorem1`; the hypothesis is proved nowhere here. -/
theorem theorem1_of_abstract (C : ℕ)
    (h : ∀ (w : model_v_opaque.World) (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ)
      (p : ℕ → Config w.1.n), IsSSync σ → (∀ t i, s t i = 1 ∨ s t i = -1) → p 0 = w.1.start →
      (∀ t, p (t + 1) = absStep w.1.col (σ t) (s t) (p t)) →
      ∀ T, EpochsBetween σ (C * w.1.n) 0 T → opaqueGoal.holdsFrom w.1.col p T) : Theorem1 :=
  ⟨program, C, fun w => timeBound_of_abstract w _ (h w)⟩

/-- A robot that is not activated stays. -/
theorem absStep_inactive (col : Fin n → Fin m) {σ : Set (Fin n)} (s : Fin n → ℝ) (p : Config n)
    {i : Fin n} (hi : i ∉ σ) : absStep col σ s p i = p i := ite_eq_right hi

/-- Sanity: a robot that sees nobody stays. -/
theorem rule_empty (z : P) : rule z (∅ : Finset (P × Fin m)) = z := by
  have hL : LeftTerm z (∅ : Finset P) := fun q hq => absurd hq (Finset.notMem_empty q)
  have hR : RightTerm z (∅ : Finset P) := fun q hq => absurd hq (Finset.notMem_empty q)
  have hH : ¬ Hold z (∅ : Finset P) := by rintro ⟨b, hb, -⟩; exact absurd hb (Finset.notMem_empty b)
  simp only [rule, Finset.image_empty, hL, hR, hH, true_or, ite_true, ite_false]
  refine P_ext ?_ ?_ <;> simp [dropR, bottom, highOf, lowOf]

end Bridge

end

end MobilityMatters.Survey.Separation.Opaque.Program
