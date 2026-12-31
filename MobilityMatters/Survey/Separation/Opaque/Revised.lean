module

public import MobilityMatters.Survey.Separation.Opaque.InnerPoint

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: a revised program (repairs R1 to R5)

Hub task #6877, scope ruling of 24 Dec 2026, for [Pyati2026Separation], Theorem 1 (arXiv version
2510.22434; the journal version was not read).  The repaired Con-SemCirc-Separation of
`Opaque/Program.lean` (G1 to G14, #6853) can bring two robots to one point (#6878), and then it can stop
for good (`Stages.program_fails`).  This file changes the rule and proves that the new rule is again
equivariant and leads back to the engine.  **No lemma of the paper, not Theorem 1 and not the survey's
row is proved here, and that the revised rule keeps the positions distinct is NOT PROVED.**

| source | Lean name | status |
|---|---|---|
| stage 1, Case B, pp. 7-8, with R5 | `rise`, `expose` | DEFINED (revised) |
| stage 2, pp. 9-10, with R1, R5 | `project`, `shapedDest` | DEFINED (revised) |
| stages 3 to 5, pp. 10-15, with R2, R3, R4 | `View.act` | DEFINED (revised) |
| the revised rule and program | `rule`, `program` | DEFINED |
| p. 3, no common unit or origin | `rule_tr`, `revised_equivariant` | PROVED |
| a round of the engine is an abstract step, for any equivariant rule | `engine_round`, `run_eq_stepOf` | PROVED |
| an epoch bound for the abstract runs gives `Theorem1` | `theorem1_of_rule` | PROVED (the implication only) |
| repair G6, one colour stops on the semicircle | `step_oneColour` | PROVED |
| distinct positions stay distinct (p. 23, "without collision") | `Stages.KeepsDistinct` | NOT PROVED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The changes

CE1 to CE4 are the collisions of the notes of #6878.

* **R1** (CE1).  A robot with another one vertically below goes half of the way to the **next robot
  below**, which is always in sight, instead of half of the way to the diameter in sight.
* **R2** (CE2).  A leader that shows nothing goes to a point of the signalling arc in the column of no
  robot in sight (`View.nothing`), so a robot projecting from inside does not meet it.  In a legal state
  of the last stage a robot inside is in general position with the robots **and the special places**, and
  in the column of none (`View.GeneralPos`; this is `Wide` of #6879, with the columns).  The destination
  inside has these properties too (`View.GoodPt`).
* **R3** (CE3).  A command never names the lowest point, which belongs to both halves.  A command to a slot
  is followed only if the diameter robots have one colour, a jump only if they have two and there is
  one leader (`View.Told2`).
* **R4** (CE4).  The number of grid arcs depends on the number of robots in sight and on the size `m` of the
  palette, not on the number `k` of colours in sight.  A robot does not see its own colour, so with hidden
  robots two robots on one semicircle could count different `k`; the number of places in sight is the same
  for both.  `k` is still used for the order of the colours and the radii `j / k`.
* **R5** (not in the ruling).  The short moves of the stages 1 and 2 end on no circle through three robots
  in sight (`pick`): the fraction `1 / 3` becomes the first good one of `1 / (3 + t)`.  With R1 to R4 only,
  a simulated round brings two of 12 robots to one slot: a commanded robot goes there, and a robot
  outside, hidden from it, moves up to the same point.  The start is in the notes of #6877.

## What is open

R1 to R5 are tested, not proved.  A robot that sees a complete semicircle cannot know that others are
hidden behind it, so the long moves of stage 4 and the moves of hidden robots are not coordinated.  R5
excludes a common target for the short moves if the hidden robot sees three robots of that semicircle.
If it sees fewer, nothing here excludes it.  That `pick`, `View.nothing` and `View.innerPt` find a good point is NOT PROVED
either (each has a fallback).  `InnerPoint`, `Distinct` and `Codes` are about `Program`, not about this rule.

## Tests (scratch simulation, no proof)

`ownscratch/lane6/t6877`: `rev.py` transcribes the changes on top of `port.py` of #6853.  One round with all
robots active and both signs, exact places, among them slots, codes, robots inside over them and hidden
robots: 181 104 configurations, no two robots with one target; CE1 to CE4 have none either.  The same
search on the old rule finds 6 486 configurations with a collision among about 150 000.  Runs, `n = 2, ..., 8`: 7 538, all
separated.  Heights are compared with tolerance `1e-15`: with the `1e-12` of `port.py` one run stopped,
because two different heights were read as equal.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Revised

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program

noncomputable section

/-! ## Stages 3 to 5

This is the text of `Program.DiscView` with the changes R2 to R4.  It is repeated because the number of
grid arcs `I` changed, and nearly every definition depends on it. -/

/-- What a robot sees in the unit coordinates of the semicircle, as `Program.DiscView`. -/
structure View (m : ℕ) where
  /-- the robot's own place -/
  me : ℝ × ℝ
  /-- the robots in sight, with their colours -/
  seen : Finset ((ℝ × ℝ) × Fin m)

namespace View

open Classical

variable {m : ℕ} (D : View m)

/-- The number of robots, the observer included (this is the number of all robots if all are in sight). -/
def n : ℕ := D.seen.card + 1
/-- The number of present colours: every colour is on two robots, so one of them is seen. -/
def k : ℕ := (D.seen.image Prod.snd).card
/-- The number of grid arcs of one half: `2 n` per sector, and one sector for every colour of the
**palette**, present or not (repair R4).  So robots that see the same places use the same points, also if
they see different colours. -/
def I : ℕ := 2 * D.n * m
/-- The angle between two neighbouring grid points. -/
def alpha : ℝ := Real.pi / (2 * (D.I : ℝ))
/-- The base in which a leader writes an address and a target. -/
def M : ℕ := D.I + 3
/-- The number of codes of a leader. -/
def G : ℕ := 2 + m + D.I * D.M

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
def mv (i t : ℕ) : ℕ := 2 + m + i * D.M + t
/-- The code is `1` ("all others are sorted") or `1 + v` ("your colour has the number `v`"). -/
def Quiet (_D : View m) (g : ℕ) : Prop := 1 ≤ g ∧ g ≤ 1 + m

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
/-- The places robots may take on the semicircle in the last stage. -/
def special : Finset (ℝ × ℝ) :=
  {endL, endR} ∪
    (((Finset.range D.I).filter D.Slot).image (D.grid 1) ∪
      ((Finset.range D.I).filter D.Slot).image (D.grid (-1))) ∪
    ((Finset.range (2 + m)).image (D.codePt 1) ∪ (Finset.range (2 + m)).image (D.codePt (-1)))
/-- **A robot inside is in general position** (repair R2, `Wide` of #6879): it is in the column of no
other robot or special place, and on no line through two of them. -/
def GeneralPos : Prop :=
  ∀ z ∈ insert D.me (D.seen.image Prod.fst), ¬ OnC z →
    ∀ q ∈ insert D.me (D.seen.image Prod.fst) ∪ D.special, q ≠ z → q.1 ≠ z.1 ∧
      ∀ q' ∈ insert D.me (D.seen.image Prod.fst) ∪ D.special, q' ≠ z → q ≠ q' → ¬ Coll z q q'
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

/-- The place `z` and its mirror image are on no line through two places of `special` or of robots,
and at the height and in the column of none (repairs G12, R2). -/
def GoodPt (z : ℝ × ℝ) : Prop :=
  ∀ z' ∈ ({z, (-z.1, z.2)} : Finset (ℝ × ℝ)),
    (∀ q ∈ D.special ∪ D.others.image Prod.fst, q.2 ≠ z'.2 ∧ q.1 ≠ z'.1) ∧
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
/-- A point of the signalling arc of the half `s` below all code points. -/
def lowPt (s : ℝ) (t : ℕ) : ℝ × ℝ :=
  polar s (Real.pi / 2 - D.alpha / ((D.G + 1) * (t + 2))) 1
/-- **"Nothing"** (repair R2): a leader that shows nothing keeps its place; a new one goes to the first
of the points `lowPt` that is in the column of no robot in sight, nor of the mirror image of one.  So a
robot inside that projects in the same round does not come to this point. -/
def nothing (s : ℝ) : ℝ × ℝ :=
  if D.Arc D.me ∧ side D.me = s ∧ D.code D.me = 0 then D.me
  else if h : ∃ t, ∀ o ∈ D.others, |o.1.1| ≠ |(D.lowPt s t).1| then D.lowPt s (Nat.find h)
  else D.lowPt s 0
/-- **The signalling procedure** (pp. 12-13): the point of the signalling arc the leader goes to. -/
def cmd (two : Prop) : ℝ × ℝ :=
  if D.Keep two then D.me
  else if h : ∃ i, ∃ s, D.CanCmd two s i then
    if D.CanCmd two (ownSide D.me) (Nat.find h) then
      D.codePt (ownSide D.me) (D.task (ownSide D.me) (Nat.find h))
    else D.codePt (-ownSide D.me) (D.task (-ownSide D.me) (Nat.find h))
  else if ¬ D.SameEnds ∨ ∃ o ∈ D.onW, ¬ D.Sorted o then D.nothing (ownSide D.me)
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
    if D.SmallerEnd (side D.me) ∨ D.inner.Nonempty then .go (D.nothing (side D.me))
    else .go (D.grid (side D.me) (D.freeSlot (side D.me) 1))
  else if D.OthersOK ∧ (D.inner = ∅ ∨ (D.Full ∧ D.Told)) then
    if D.arcs.Nonempty then D.leadTwo else D.leadOne
  else if D.inner.Nonempty then .go (D.nothing (ownSide D.me))
  else .go (D.cmd D.arcs.Nonempty)

/-! ### Stages 4 and 5: the other robots -/

/-- A leader of the observer's half shows the command "the robot at your index goes to `t`".  With ends
of one colour `t` has to be a free grid point other than the lowest point, which belongs to both halves;
otherwise the command has to be a jump, and the leader the only one (repair R3). -/
def Told2 (t : ℕ) : Prop :=
  D.inner = ∅ ∧ t < D.M ∧ (∃ o ∈ D.arcs, side o.1 = side D.me ∧ D.code o.1 = D.mv (D.idx D.me) t) ∧
    ((D.SameEnds ∧ 1 ≤ t ∧ t < D.I ∧ ∀ o ∈ D.others, o.1 ≠ D.grid (side D.me) t) ∨
      (¬ D.SameEnds ∧ D.I < t ∧ D.arcs.card = 1))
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
  else if D.inner.Nonempty then .go (D.nothing (ownSide D.me))
  else .go (D.cmd (D.Tie ∧ D.SameEnds))

/-- **The stages 3 to 5.** -/
def act : Act :=
  if D.k ≤ 1 then if OnC D.me then .stay else .project
  else if ¬ OnC D.me then if D.Legit then .stay else .project
  else if ¬ D.GridOK then if D.inner = ∅ then D.pack else .stay
  else if D.Arc D.me then D.lead
  else if D.arcs.Nonempty then D.follow
  else D.unled

end View

/-! ## Stages 1 and 2: short moves that avoid circles (repairs R1 and R5) -/

section Rule

open Classical

/-- Twice the signed area of the triangle `p q r`; `0` if they are on one line. -/
def turn (p q r : P) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)
/-- The determinant that vanishes if `z` is on the circle through `p`, `q`, `r`. -/
def circ (p q r z : P) : ℝ :=
  turn p q r * ((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) - turn p q z * ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) +
    turn p r z * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
/-- `z` is on no circle through three points of `S`. -/
def OffCircles (S : Finset P) (z : P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, turn p q r ≠ 0 → circ p q r z ≠ 0

/-- The least number with a property; `0` if there is none. -/
def least (A : ℕ → Prop) : ℕ := if h : ∃ t, A t then Nat.find h else 0
/-- **Repair R5**: the first of the points `f 0, f 1, ...` on no circle through three robots in sight. -/
def pick (S : Finset P) (f : ℕ → P) : P := f (least fun t => OffCircles S (f t))

/-- **The projection of stage 2** (Case C.2, p. 9).  Vertically down to the semicircle.  If a robot is
vertically below, first at most `h / 3` to the side and half of the way to the **next robot below**
(repair R1), not to the diameter. -/
def project (a b z : P) (S : Finset P) : P :=
  if ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1 then
    pick S fun t => !₂[z 0 + (if z 0 ≤ midX a b then 1 else -1) * (horiz z S / (3 + t)),
      (z 1 + highOf (S.filter fun q => q 0 = z 0 ∧ q 1 < z 1) fun q => q 1) / 2]
  else !₂[z 0, a 1 - √(radius a b ^ 2 - (z 0 - midX a b) ^ 2)]

/-- Case B of stage 1: vertically up by at most a third of the distance to the nearest robot. -/
def rise (z : P) (S : Finset P) : P := pick S fun t => !₂[z 0, z 1 + near z S / (3 + t)]

/-- Repair G8: just over the diameter, unless a robot is in the way. -/
def expose (e p z : P) (S : Finset P) : P :=
  if ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ e 1 then z
  else if (S.filter fun q => e 1 < q 1).Nonempty then
    pick S fun t => !₂[z 0, e 1 + min (radius e p - |z 0 - midX e p|)
      (lowOf (S.filter fun q => e 1 < q 1) (fun q => q 1 - e 1)) / (3 + t)]
  else pick S fun t => !₂[z 0, e 1 + (radius e p - |z 0 - midX e p|) / (3 + t)]

/-- The view in unit coordinates. -/
def viewAt {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) : View m :=
  ⟨Program.unit a b z, V.image fun o => (Program.unit a b o.1, o.2)⟩

/-- An action of the stages 3 to 5 as a destination. -/
def perform (a b z : P) (S : Finset P) : Act → P
  | .project => project a b z S
  | .stay => z
  | .jump s => Program.perform a b z S (.jump s)
  | .go u => Program.perform a b z S (.go u)

/-- The rule in a view of the triangular shape. -/
def shapedDest {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if a 1 < z 1 then if ∃ q ∈ S, a 1 < q 1 ∧ q 1 < z 1 then z else project a b z S
  else if ∃ q ∈ S, a 1 < q 1 then
    if (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = radius a b ^ 2 then z else project a b z S
  else perform a b z S (viewAt a b z V).act

/-- **The revised rule**: `Program.rule` with the repairs R1 to R5. -/
def rule {m : ℕ} (z : P) (V : Finset (P × Fin m)) : P :=
  let S := V.image Prod.fst
  let a := leftEnd S
  let b := rightEnd S
  if LeftTerm z S ∨ RightTerm z S then Program.rule z V
  else if Shaped a b z S then shapedDest a b z V S
  else if Inner a b z S then rise z S
  else if Hides a (partner 1 a S) z S then expose a (partner 1 a S) z S
  else if Hides b (partner (-1) b S) z S then expose b (partner (-1) b S) z S
  else z

end Rule

/-! ## Equivariance -/

section Equivariance

open Classical

variable {l : ℝ} (hl : 0 < l) (t : P)

theorem turn_tr (p q r : P) : turn (tr l t p) (tr l t q) (tr l t r) = l ^ 2 * turn p q r := by
  simp only [turn, tr_zero, tr_one]; ring
theorem circ_tr (p q r z : P) :
    circ (tr l t p) (tr l t q) (tr l t r) (tr l t z) = l ^ 4 * circ p q r z := by
  simp only [circ, turn_tr, tr_zero, tr_one]; ring

include hl

theorem offCircles_tr (S : Finset P) (z : P) :
    OffCircles (S.image (tr l t)) (tr l t z) ↔ OffCircles S z := by
  have h2 : l ^ 2 ≠ 0 := by positivity
  have h4 : l ^ 4 ≠ 0 := by positivity
  simp only [OffCircles, Finset.forall_mem_image, turn_tr, circ_tr, ne_eq, mul_eq_zero, h2, h4,
    false_or]

theorem pick_tr (S : Finset P) {f g : ℕ → P} (h : ∀ i, g i = tr l t (f i)) :
    pick (S.image (tr l t)) g = tr l t (pick S f) := by
  have e : (fun i => OffCircles (S.image (tr l t)) (g i)) = fun i => OffCircles S (f i) := by
    funext i; rw [h i]; exact propext (offCircles_tr hl t S _)
  unfold pick
  rw [e, h]

variable (z a b : P) (S : Finset P)

theorem project_tr :
    project (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) = tr l t (project a b z S) := by
  have hc : (∃ q ∈ S.image (tr l t), q 0 = tr l t z 0 ∧ q 1 < tr l t z 1) ↔
      ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1 := by
    simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl]
  by_cases h : ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1
  · have hf : ((S.image (tr l t)).filter fun q => q 0 = tr l t z 0 ∧ q 1 < tr l t z 1) =
        (S.filter fun q => q 0 = z 0 ∧ q 1 < z 1).image (tr l t) := by
      rw [Finset.filter_image]; congr 1
      exact Finset.filter_congr fun q _ => by simp only [tr_zero, tr_one, aff_eq hl, aff_lt hl]
    have hne : (S.filter fun q => q 0 = z 0 ∧ q 1 < z 1).Nonempty := by
      obtain ⟨q, hq, h⟩ := h; exact ⟨q, Finset.mem_filter.2 ⟨hq, h⟩⟩
    have hh : highOf ((S.filter fun q => q 0 = z 0 ∧ q 1 < z 1).image (tr l t)) (fun q => q 1) =
        l * highOf (S.filter fun q => q 0 = z 0 ∧ q 1 < z 1) (fun q => q 1) + t 1 := by
      rw [highOf_image]
      exact highOf_affine hl hne fun q _ => by rw [tr_one]
    unfold project
    rw [ite_eq_left (hc.2 h), ite_eq_left h]
    refine pick_tr hl t S fun i => ?_
    rw [horiz_tr hl, hf, hh]
    simp only [midX_tr, tr_zero, aff_le hl]
    split_ifs
    all_goals
      refine P_ext ?_ ?_
      · simp; ring
      · simp; ring
  · have e := Program.project_tr hl t z a b S
    unfold Program.project at e
    unfold project
    rw [ite_eq_right (mt hc.1 h), ite_eq_right h] at e ⊢
    exact e

theorem rise_tr : rise (tr l t z) (S.image (tr l t)) = tr l t (rise z S) := by
  unfold rise
  refine pick_tr hl t S fun i => ?_
  rw [near_tr hl]
  refine P_ext (by simp) ?_
  simp; ring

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
  · refine pick_tr hl t S fun i => ?_
    rw [← mul_min_of_nonneg _ _ hl.le]
    refine P_ext (by simp) ?_
    simp; ring
  · refine pick_tr hl t S fun i => ?_
    refine P_ext (by simp) ?_
    simp; ring

theorem viewAt_tr {m : ℕ} (V : Finset (P × Fin m)) :
    viewAt (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) = viewAt a b z V := by
  unfold viewAt
  rw [unit_tr hl, Finset.image_image]
  congr 1
  refine Finset.image_congr fun o _ => ?_
  simp only [Function.comp, trc, unit_tr hl]

theorem perform_tr (x : Act) : perform (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) x =
    tr l t (perform a b z S x) := by
  cases x with
  | stay => rfl
  | project => exact project_tr hl t z a b S
  | jump s => exact Program.perform_tr hl t z a b S (.jump s)
  | go u => exact Program.perform_tr hl t z a b S (.go u)

theorem shapedDest_tr {m : ℕ} (V : Finset (P × Fin m)) :
    shapedDest (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (shapedDest a b z V S) := by
  have hon : (l * z 0 + t 0 - (l * midX a b + t 0)) ^ 2 + (l * z 1 + t 1 - (l * a 1 + t 1)) ^ 2 =
      (l * radius a b) ^ 2 ↔ (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = radius a b ^ 2 := by
    rw [show (l * z 0 + t 0 - (l * midX a b + t 0)) ^ 2 + (l * z 1 + t 1 - (l * a 1 + t 1)) ^ 2 =
      l ^ 2 * ((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2) by ring, mul_pow]
    exact mul_right_inj' (by positivity)
  unfold shapedDest
  rw [viewAt_tr hl, perform_tr hl, project_tr hl]
  simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_lt hl, midX_tr, radius_tr hl, hon]
  split_ifs <;> rfl

/-- **Equivariance of the revised rule** under a change of the unit of length and of the origin. -/
theorem rule_tr {m : ℕ} (V : Finset (P × Fin m)) :
    rule (tr l t z) (V.image (trc l t)) = tr l t (rule z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold rule
  simp only [hS, Program.rule_tr hl t z V]
  generalize V.image Prod.fst = S
  simp only [leftTerm_tr hl, rightTerm_tr hl]
  by_cases hT : LeftTerm z S ∨ RightTerm z S
  · rw [ite_eq_left hT, ite_eq_left hT]
  · rw [ite_eq_right hT, ite_eq_right hT]
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hT (Or.inl (by rw [h]; intro q hq; simp at hq))
    simp only [leftEnd_tr hl t S hne, rightEnd_tr hl t S hne, partner_tr hl, shaped_tr hl,
      shapedDest_tr hl, inner_tr hl, hides_tr hl, expose_tr hl, rise_tr hl]
    split_ifs <;> rfl

end Equivariance

/-! ## The bridge, for any equivariant rule

The proofs are those of `Program`, with the rule as a parameter, so a later change of the rule only
needs its equivariance. -/

section Bridge

open Classical

/-- A rule on the own position and the coloured positions in sight, for every number of colours. -/
abbrev RuleFn : Type := ∀ m : ℕ, P → Finset (P × Fin m) → P

/-- The rule commutes with a change of the unit of length and of the origin. -/
def Equivariant (R : RuleFn) : Prop :=
  ∀ (l : ℝ) (t : P), 0 < l → ∀ (m : ℕ) (z : P) (V : Finset (P × Fin m)),
    R m (tr l t z) (V.image (trc l t)) = tr l t (R m z V)

/-- The program of a rule. -/
def programOf (R : RuleFn) : ColouredProgram axes_v_opaque.multiplicity.level :=
  ⟨fun m v => R m v.own (show Finset (P × Fin m) from v.others)⟩

variable {n m : ℕ}

/-- The destination of robot `i` when its local `+x` direction is `s` times the global one. -/
def destOf (R : RuleFn) (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : P :=
  flip s (R m (flip s (p i)) ((globalView col p i).image fun o => (flip s o.1, o.2)))

/-- The abstract step of a rule. -/
def stepOf (R : RuleFn) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) :
    Config n := fun i => if i ∈ σ then destOf R col (s i) p i else p i

/-- `absStep` is the step of the rule of `Program`. -/
theorem stepOf_program (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) :
    stepOf (fun _ => Program.rule) col σ s p = absStep col σ s p := rfl

theorem toGlobal_rule {R : RuleFn} (hR : Equivariant R) (col : Fin n → Fin m) (p : Config n)
    (i : Fin n) (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      F.toGlobal (R m (F.toLocal (p i))
        ((globalView col p i).image fun o => (F.toLocal o.1, o.2))) = destOf R col s p i := by
  obtain ⟨s, hs, t, ht⟩ := toLocal_eq_tr F h01 h11
  refine ⟨s, hs, ?_⟩
  have hV : ((globalView col p i).image fun o => (F.toLocal o.1, o.2)) =
      ((globalView col p i).image fun o => (flip s o.1, o.2)).image (trc F.scale t) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun o _ => ?_
    simp only [Function.comp, trc, ht]
  rw [hV, ht (p i), hR _ _ F.scale_pos]
  have := ht (destOf R col s p i)
  rw [destOf, flip_flip hs] at this
  rw [← this, Frame.toGlobal_toLocal]
  rfl

/-- One round of the engine. -/
theorem engine_round {R : RuleFn} (hR : Equivariant R) (j0 : Fin m) (σ : Set (Fin n))
    (adv : (colouredSystem axes_v_opaque n m).Adv)
    (hF : FramesOk (n := n) (framesValue axes_v_opaque.frames) adv) (p : Config n) (col : Fin n → Fin m)
    (c : Common.Configuration (colouredSystem axes_v_opaque n m) (Fin m))
    (hc : c = fun i => ((p i, col i), col i)) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      Common.step (colouredSystem axes_v_opaque n m) (progAlg axes_v_opaque (programOf R) n m j0) σ adv c =
        fun i => ((stepOf R col σ s p i, col i), col i) := by
  let fr : Fin n → Frame := PlaneAdv.frames (n := n) adv
  have hfr : ∀ i, (fr i).R 0 1 = 0 ∧ (fr i).R 1 1 = 1 := fun i =>
    mem_oneAxisFrames_similarity.1 (hF i)
  choose s hs hd using fun i => toGlobal_rule hR col p i (fr i) (hfr i).1 (hfr i).2
  refine ⟨s, hs, ?_⟩
  subst hc
  funext i
  by_cases hi : i ∈ σ
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
      have h1 : stepOf R col σ s p i = destOf R col (s i) p i := ite_eq_left hi
      refine Eq.trans ?_ h1.symm
      rw [← hd i, ← engine_view]
      rfl
    · exact Common.step_active_light _ _ _ _ _ hi
    · exact Common.step_active _ _ _ _ _ hi
  · refine (Common.step_inactive _ _ _ _ _ hi).trans ?_
    have h1 : stepOf R col σ s p i = p i := ite_eq_right hi
    rw [h1]

/-- **The bridge**: every round of an admitted run of `programOf R` is an abstract step. -/
theorem run_eq_stepOf {R : RuleFn} (hR : Equivariant R) (w : ColouredWorld) (j0 : Fin w.m)
    (e : SepRun axes_v_opaque (programOf R) w j0) (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = stepOf R w.col (e.sched t) (s t) (e.pos t) := by
  obtain ⟨h0, -, hfr⟩ := he
  have hF : ∀ t, FramesOk (framesValue axes_v_opaque.frames) (e.adv t) := hfr
  have hconf : ∀ t, e.conf t = fun i => ((e.pos t i, w.col i), w.col i) := by
    intro t
    induction t with
    | zero => rw [h0]; funext i; simp only [SepRun.pos, h0]; rfl
    | succ t ih =>
      obtain ⟨s, -, hst⟩ := engine_round hR j0 (e.sched t) (e.adv t) (hF t) (e.pos t) w.col _ ih
      have hstep := (e.step_eq t).trans hst
      funext i
      have hi := congrFun hstep i
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · rw [hi]
      · rw [hi]
  choose s hs hst using fun t =>
    engine_round hR j0 (e.sched t) (e.adv t) (hF t) (e.pos t) w.col _ (hconf t)
  refine ⟨s, hs, ?_, fun t => ?_⟩
  · funext i; simp only [SepRun.pos, h0]; rfl
  · funext i
    have hi := congrFun ((e.step_eq t).trans (hst t)) i
    show (e.conf (t + 1) i).1.1 = _
    rw [hi]

/-- **From an epoch bound for the abstract runs to `Theorem1`**, for any equivariant rule: the form of
`Program.theorem1_of_abstract` for a revised rule.  The hypothesis is proved nowhere here. -/
theorem theorem1_of_rule {R : RuleFn} (hR : Equivariant R) (C : ℕ)
    (h : ∀ (w : model_v_opaque.World) (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ)
      (p : ℕ → Config w.1.n), IsSSync σ → (∀ t i, s t i = 1 ∨ s t i = -1) → p 0 = w.1.start →
      (∀ t, p (t + 1) = stepOf R w.1.col (σ t) (s t) (p t)) →
      ∀ T, EpochsBetween σ (C * w.1.n) 0 T → opaqueGoal.holdsFrom w.1.col p T) : Theorem1 := by
  refine ⟨programOf R, C, fun w e he T hT => ?_⟩
  obtain ⟨s, hs, h0, hstep⟩ := run_eq_stepOf hR w.1 _ e he
  exact h w e.sched s e.pos he.2.1 hs h0 hstep T hT

/-- The revised rule as a `RuleFn`. -/
def revised : RuleFn := fun _ => rule

/-- **The revised program**: one program for every number of robots and of colours. -/
def program : ColouredProgram axes_v_opaque.multiplicity.level := programOf revised

theorem revised_equivariant : Equivariant revised := fun _ t hl _ z V => rule_tr hl t z V

end Bridge

/-! ## Robots of one colour stop on the semicircle -/

section OneColour

open Classical
open MobilityMatters.Survey.Separation.Opaque.InnerPoint

variable {n m : ℕ} {q : Config n} {a b : Fin n} {col : Fin n → Fin m}

/-- The view of robot `i` if all robots are in sight. -/
def viewIn (q : Config n) (a b : Fin n) (col : Fin n → Fin m) (i : Fin n) : View m :=
  ⟨unitOf q a b i, (Finset.univ.filter fun j => j ≠ i).image fun j => (unitOf q a b j, col j)⟩

theorem viewAt_all (q : Config n) (a b : Fin n) (i : Fin n) :
    viewAt (q a) (q b) (q i) (allOthers q col i) = viewIn q a b col i := by
  unfold viewAt viewIn allOthers
  rw [Finset.image_image]
  rfl

/-- The view on which the revised rule runs the stages 3 to 5 for robot `i` in a frame of sign `s`. -/
def viewOf (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : View m :=
  let V := (globalView col p i).image fun o => (flip s o.1, o.2)
  viewAt (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) (flip s (p i)) V

/-- A terminal robot follows `Program.rule`. -/
theorem rule_terminal {z : P} {V : Finset (P × Fin m)}
    (h : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)) :
    rule z V = Program.rule z V := by
  unfold rule; simp only; rw [ite_eq_left h]

/-- The diameter robots stay. -/
theorem rule_ends (H : Diam q a b) :
    rule (q a) (allOthers q col a) = q a ∧ rule (q b) (allOthers q col b) = q b := by
  have e := InnerPoint.rule_ends (col := col) H
  constructor
  · rw [rule_terminal (Or.inl ?_), e.1]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    by_cases h2 : j = b
    · rw [h2]; exact Or.inl H.left
    · exact Or.inl (H.between hj h2).1
  · rw [rule_terminal (Or.inr ?_), e.2]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    by_cases h2 : j = a
    · rw [h2]; exact Or.inl H.left
    · exact Or.inl (H.between h2 hj).2

/-- Every other robot runs the stages 3 to 5. -/
theorem rule_below (H : Diam q a b) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    rule (q i) (allOthers q col i) = perform (q a) (q b) (q i)
      ((allOthers q col i).image Prod.fst) (viewIn q a b col i).act := by
  have hbt := H.between ha hb
  have hbl := H.below i ha hb
  have hA : q a ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a, ha.symm, rfl⟩
  have hB : q b ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b, hb.symm, rfl⟩
  have h1 : ¬ (LeftTerm (q i) ((allOthers q col i).image Prod.fst) ∨
      RightTerm (q i) ((allOthers q col i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h <;> linarith [hbt.1, h, (h : _)]
    · rcases h _ hB with h | h <;> linarith [hbt.2, h, (h : _)]
  have h2 : Shaped (q a) (q b) (q i) ((allOthers q col i).image Prod.fst) := by
    refine ⟨H.level, Or.inr hbl, fun x hx h3 h4 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    exact Or.inr (H.below j (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e])))
  have h3 : ¬ ∃ x ∈ (allOthers q col i).image Prod.fst, q a 1 < x 1 := by
    rintro ⟨x, hx, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    by_cases e1 : j = a
    · rw [e1] at h; exact lt_irrefl _ h
    by_cases e2 : j = b
    · rw [e2, H.level] at h; exact lt_irrefl _ h
    · exact lt_asymm h (H.below j e1 e2).1
  unfold rule
  simp only
  rw [(ends H ha hb).1, (ends H ha hb).2, ite_eq_right h1, ite_eq_left h2]
  unfold shapedDest
  rw [ite_eq_right (not_lt.2 hbl.1.le), ite_eq_right h3, viewAt_all]

/-- With one colour in sight, nobody on the semicircle moves. -/
theorem rule_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (i : Fin n) : rule (q i) (allOthers q col i) = q i := by
  by_cases ha : i = a
  · subst ha; exact (rule_ends H).1
  by_cases hb : i = b
  · subst hb; exact (rule_ends H).2
  have hk : (viewIn q a b col i).k ≤ 1 := by
    unfold View.k
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 ho'
    exact hc j j'
  have hact : (viewIn q a b col i).act = .stay := by
    unfold View.act
    rw [ite_eq_left hk, ite_eq_left (show OnC (viewIn q a b col i).me from hC i)]
  rw [rule_below H ha hb, hact]
  rfl

/-- **One colour, all on the semicircle and in sight: no step moves anybody** (repair G6). -/
theorem step_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (hsee : ∀ i j, i ≠ j → SeesOpaque q i j) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : stepOf revised col σ s q = q := by
  funext i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi, destOf, globalView_all hsee]
    show flip (s i) (rule _ _) = q i
    rcases hs i with e | e
    · rw [e]; simp only [flip_one]; exact rule_oneColour H hC hc i
    · rw [e]
      have h := rule_oneColour (col := col) (diam_mirror H) (fun j => ?_) hc i
      · rw [h]; exact flip_flip (Or.inr rfl) _
      · rw [unitOf_mirror H j]
        have := hC j
        unfold OnC InnerPoint.refl at *
        simp only; linarith
  · rw [stepOf, ite_eq_right hi]

end OneColour

end

end MobilityMatters.Survey.Separation.Opaque.Revised
