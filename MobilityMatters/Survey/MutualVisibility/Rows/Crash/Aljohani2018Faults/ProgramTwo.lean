module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.SeenFirstCommon
public import MobilityMatters.Survey.MutualVisibility.Shared.PtExt
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Mutual visibility, variant `crash`: [Aljohani2018Faults] against its transcription, and a repaired program

Hub task #6921 (proof design).  Three things are kept apart.

**1. The transcription.**  `Program.alProgram` (#2993, unchanged) follows Algorithms 1 to 3 of
[Aljohani2018Faults] (pp. 37, 40, 43) line by line, with one difference: `Program.sideTarget` takes
the point where the line `rk rin` meets the *line* through `p` and its neighbour, also outside the
edge, while the paper takes the neighbour when `W` is not on the edge (Alg. 2 l. 28-30, 33-35;
p. 41: "If W is not on rc a, rc takes point a as W").  The run below does not use that function.

**2. The printed algorithm fails.**  A `Green` robot may move again (l. 22-37 ask for no colour) and
may turn `Red` again (l. 15 and p. 42).  In l. 24 `rmax` is taken over all robots seen, `rin`
included; when `rmax = rin` neither l. 26 nor l. 31 applies.  Read literally, the algorithm then never
stops on four robots at `(1,0), (-1,0), (0,-1), (0,1)` when the first one crashes before the first
round: `alProgram_not_solves`, `al_solves_false` (the statement of #2994 is false).  Two further
faults do not depend on this reading; they were found by simulation and are not proved here: l. 6 lets
a `Red` robot terminate while the `Green` ones go on moving, also without a crash (floating point);
and with ties in l. 16 broken by the distance to `b`, a corner can become an interior robot (exact
rationals), against Lemma 5.3 p. 44.  This is about the printed rule; it says nothing against the
existence claim of Theorem 1.1 p. 33.

**3. A repaired program of our own**, `alProgramTwo`, in the same model and with the same three
colours.  It is not the printed one.  The changes: a robot that sees one `Off` robot acts only when
`Red`, and then always turns `Green`; the side of a turn is read from the compass, not from `rmax`;
the turn is at most a quarter of the edge and uses the norm `|x| + |y|` in place of the angle
`gamma / 6`; `W` is on the edge or is the neighbour; ties on the corner line segment go to the robot
nearest to `z`; a shrink step avoids the lines through two `Off` robots it sees.  The statement of
#2994 for this program follows from the seven obligations `Obligations` (`alTwo_solves`), for every
team of at least three robots and one crash at any round.  The obligations are not proved in this
file but in the files `Two*.lean` beside it (hub tasks #6938 to #6943); the
invariant was tested with exact rational arithmetic (notes of #6921), which is no proof.

| source | Lean name | status |
|---|---|---|
| Algorithms 1 to 3, pp. 37-43, literal reading: fail with one crash (N = 4, FSYNC) | `alProgram_not_solves`, `al_solves_false` | PROVED (refutation of the transcription `alProgram`; the run avoids the difference in 1) |
| Alg. 2 l. 22-35 with `rmax = rin`: no move | `corner_left` | PROVED (on the diamond) |
| Alg. 2 l. 36-37: a `Green` robot moves again | `corner_side` | PROVED (on the diamond) |
| repaired program (ours) | `alProgramTwo` | DEFINED |
| admissible, at most three colours | `alProgramTwo_admissible`, `alProgramTwo_colours` | PROVED |
| invariant (ours; after Lemmas 5.2 to 5.4, pp. 44-46) | `Inv` | DEFINED |
| O1 engine bridge | `BridgeStmt` | STATED here; PROVED as `bridge_stmt` in `TwoBridge.lean` |
| O2 collinear start (after Lemma 5.1, p. 43) | `LineStmt` | STATED here; PROVED as `line_stmt` in `TwoLine.lean` |
| no collision in a round, under the invariant (after Lemma 5.2, p. 44) | `inj_step` | PROVED (CONDITIONAL: O3 `CornerStep`) |
| O3 corners stay corners (after Lemma 5.3, p. 44) | `CornerStep` | STATED here; PROVED as `corner_step` in `TwoCorner.lean` |
| O4 `Green` robots stay clear of lines through two `Off` robots | `ClearStep` | STATED here; PROVED as `clear_step` in `TwoClear.lean` |
| O5 no `Off` robot between two `Green` ones (after Lemma 5.4, p. 45) | `ApartStep` | STATED here; PROVED as `apart_step` in `TwoClear.lean` |
| O6 a move onto a corner line segment makes a new corner | `ClsStep` | STATED here; PROVED as `cls_step` in `TwoCls.lean` |
| O7 limit lemma | `LimitStmt` | STATED here; PROVED as `limit_stmt` in `TwoLimit.lean` |
| safety, progress, termination, final visibility in global coordinates | `safety`, `progress`, `termination`, `visible_late`, `run_solves` | PROVED (CONDITIONAL: `Obligations`; `termination` and `visible_late` from the invariant and at most one `Off` robot, which `progress` supplies) |
| the statement of #2994 for `alProgramTwo`; the solver statement of #1720 | `alTwo_solves`, `crash_solver_of_obligations` | PROVED (CONDITIONAL: `Obligations`) |
| Theorem 1.1 p. 33 (the survey row) | — | NOT STATED here; no row is booked |

**The proof tasks**, one for each of O1 to O7.  Remarks for O7: with the `Off` set
constant and of size at least two, a robot that has made a shrink step sees at least two `Off` robots
from then on (the avoided lines), so each correct corner makes at most one other move; after that the
moves are `x' = x + s ((a + b) / 2 - x)` with `s` in `(1/4, 1/2]`, which do not increase the sum of
the squared edges of the hull; a limit point is then fixed by all of them, so all corners but the
crashed one coincide with it, and two distinct `Off` robots do not fit into a point.
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

/-! ## The repaired program (ours) -/

/-- The norm `|x| + |y|`: it scales with the unit of a compass frame and keeps rational points
rational. -/
noncomputable def l1 (v : P) : ℝ := |v 0| + |v 1|

/-- `u` is lexicographically below `v` (first `x`, then `y`): the compass order. -/
def LexLt (u v : P) : Prop := u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 < v 1)

/-- The collinear step of Alg. 1 of a robot at `p` that sees only a robot at `q`: a quarter of
their distance, perpendicular to the line, both ends of a line to the same side. -/
noncomputable def lineDest (p q : P) : P :=
  open Classical in
  if LexLt p q then p + perpCW ((1 / 4 : ℝ) • (q - p)) else p + perpCCW ((1 / 4 : ℝ) • (q - p))

/-- The point where the line through `q` and `r` meets the line through `p` and `c`. -/
noncomputable def cutPt (p c r q : P) : P :=
  p + (crs (r - q) (r - p) / crs (r - q) (c - p)) • (c - p)

/-- The aim `W` of a turn of the corner `p` along its hull edge `p c` about the `Off` robot `r`:
the point nearest to `p` among the neighbour `c` and the points of the open edge that lie
opposite a seen robot `q` through `r`. -/
noncomputable def turnAim (p c r : P) (pts : Finset P) : P :=
  open Classical in
  argminOn (insert c ((pts.filter fun q => q ≠ r ∧ cutPt p c r q ∈ openSegment ℝ p c ∧
    r ∈ openSegment ℝ q (cutPt p c r q)).image (cutPt p c r))) (fun w => dist p w) c

/-- The turn: from `p` towards the aim `W`, by the part `|p - r| / (4 (|p - r| + |W - r|))` of
`p W` (at most a quarter), in the norm `l1`. -/
noncomputable def turnDest (p c r : P) (pts : Finset P) : P :=
  p + (l1 (p - r) / (4 * (l1 (p - r) + l1 (turnAim p c r pts - r)))) • (turnAim p c r pts - p)

/-- The move of a `Red` corner `p` with hull neighbours `a` (counterclockwise) and `b`
(clockwise) that sees exactly one `Off` robot `r`. -/
noncomputable def oneOffDest (p a b r : P) (pts : Finset P) : P :=
  open Classical in
  if r = a ∨ r = b then midpoint ℝ (midpoint ℝ p a) (midpoint ℝ p b)
  else if LexLt r p then turnDest p a r pts else turnDest p b r pts

/-- The height of `q` below the corner `p`, measured across the line `a b`. -/
noncomputable def ht (p a b q : P) : ℝ := |crs (b - a) (q - p)|

/-- The least height of an `Off` robot. -/
noncomputable def offHt (p a b : P) (offs : Finset P) : ℝ :=
  ht p a b (argminOn offs (ht p a b) p)

/-- Some `Off` robot lies in the corner triangle of `p` (at most half the height of `a b`). -/
def ClsCase (p a b : P) (offs : Finset P) : Prop := 2 * offHt p a b offs ≤ ht p a b b

/-- The point `z` where the corner line segment (the parallel to `a b` through the closest `Off`
robot) meets `p b`. -/
noncomputable def clsEnd (p a b : P) (offs : Finset P) : P :=
  p + (offHt p a b offs / ht p a b b) • (b - p)

/-- The move onto the corner line segment: the middle of `z` and the `Off` robot of the segment
nearest to `z`. -/
noncomputable def clsDest (p a b : P) (offs : Finset P) : P :=
  open Classical in
  midpoint ℝ (argminOn (offs.filter fun q => ht p a b q = offHt p a b offs)
    (fun q => dist q (clsEnd p a b offs)) p) (clsEnd p a b offs)

/-- The point at the part `s` of the way from `p` to the middle of its neighbours. -/
noncomputable def shrinkPt (p a b : P) (s : ℝ) : P := p + s • (midpoint ℝ a b - p)

/-- The parts tried by a shrink step: `1/2, 3/8, 1/3, ...`, all in `(1/4, 1/2]`. -/
noncomputable def shrinkPart (j : ℕ) : ℝ := 1 / 4 + 1 / (4 * ((j : ℝ) + 1))

/-- The shrink step: the first part whose point is in line with no two seen `Off` robots. -/
noncomputable def shrinkDest₂ (p a b : P) (offs : Finset P) : P :=
  shrinkPt p a b (shrinkPart (sInf {j | ∀ x ∈ offs, ∀ y ∈ offs, x ≠ y →
    crs (x - shrinkPt p a b (shrinkPart j)) (y - shrinkPt p a b (shrinkPart j)) ≠ 0}))

/-- The points of the robots of the view `L`. -/
noncomputable def ptsOf (L : Finset (P × Fin 3)) : Finset P :=
  open Classical in L.image Prod.fst

/-- The points of the `Off` robots of the view `L`. -/
noncomputable def offsOf (L : Finset (P × Fin 3)) : Finset P :=
  open Classical in (L.filter fun q => q.2 = cOff).image Prod.fst

/-- **The rule of a corner** `p` with colour `l` that sees the other robots `L`. -/
noncomputable def cornerTwo (p : P) (l : Fin 3) (L : Finset (P × Fin 3)) : Fin 3 × P :=
  open Classical in
  if l = cOff then (cRed, p)
  else if (offsOf L).card = 0 then (cGreen, p)
  else if (offsOf L).card = 1 then
    if l = cGreen then (cGreen, p)
    else (cGreen, oneOffDest p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L))
      (argminOn (offsOf L) (fun _ => 0) p) (ptsOf L))
  else if ClsCase p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L)) (offsOf L) then
    (cRed, clsDest p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L)) (offsOf L))
  else (cRed, shrinkDest₂ p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L)) (offsOf L))

/-- **The rule** of a robot at `p` with colour `l` that sees the other robots `L`: the collinear
step of Alg. 1, the corner rule, or nothing. -/
noncomputable def ruleTwo (p : P) (l : Fin 3) (L : Finset (P × Fin 3)) : Fin 3 × P :=
  open Classical in
  if (ptsOf L).card = 1 then (l, lineDest p (argminOn (ptsOf L) (fun _ => 0) p))
  else if p ∉ convexHull ℝ (ptsOf L : Set P) then cornerTwo p l L
  else (l, p)

/-- The rule on a view of the model. -/
noncomputable def alStepTwo (v : LightView .none (Fin 3) 0) : (ℕ → Bool) × Fin 3 × P :=
  open Classical in
  (fun _ => false, ruleTwo v.own (v.ownLight.getD cOff)
    (v.othersLights.filter fun q => q.1 ≠ v.own))

/-- **The repaired program** (ours, not the printed one) with the colours `Off`, `Red`,
`Green`. -/
noncomputable def alProgramTwo : PlaneUniformProgram axes_crash where
  c := 3
  init := fun _ => false
  initLight := cOff
  compute := fun _ snap => alStepTwo (show LightView .none (Fin 3) 0 from snap)

/-- `alProgramTwo` is admissible at every team size of the goal. -/
theorem alProgramTwo_admissible : ∀ k, TeamOk goal_crash.team k →
    (parts_crash.readings axes_crash goal_crash).admissible k (alProgramTwo.run k) :=
  Compose.Parts.uniform_admissible parts_crash axes_crash goal_crash rfl alProgramTwo

/-- At an admitted team size the uniform run is the program run. -/
theorem uniformRun_crash (u : model_crash.Algo) {k : ℕ} (hT : TeamOk goal_crash.team k) :
    Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) u () k = ⟨k, u.1.run k, u.2 k hT⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left hT

/-- `alProgramTwo` uses at most three colours. -/
theorem alProgramTwo_colours (w : model_crash.World) :
    model_crash.coloursAt ⟨alProgramTwo, alProgramTwo_admissible⟩ w ≤ 3 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  show (parts_crash.readings axes_crash goal_crash).colours
      (Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
        (parts_crash.admitsIdle axes_crash goal_crash rfl)
        ⟨alProgramTwo, alProgramTwo_admissible⟩ () k).2.1.c ≤ 3
  rw [uniformRun_crash ⟨alProgramTwo, alProgramTwo_admissible⟩ (k := k) hwf.1]
  exact le_refl 3

/-! ## Runs in global coordinates and the invariant -/

/-- A configuration with colours. -/
abbrev Cfg (k : ℕ) := Fin k → P × Fin 3

/-- The points of a configuration. -/
def pos {k : ℕ} (c : Cfg k) : Config k := fun i => (c i).1

/-- The other robots that robot `i` sees, with their colours. -/
noncomputable def seen {k : ℕ} (c : Cfg k) (i : Fin k) : Finset (P × Fin 3) :=
  open Classical in
  ((Finset.univ.filter fun j => SeesOpaque (pos c) i j).image c).filter fun q => q.1 ≠ pos c i

/-- The colour and point of robot `i` after it acts alone or with others from `c`. -/
noncomputable def act {k : ℕ} (c : Cfg k) (i : Fin k) : P × Fin 3 :=
  ((ruleTwo (pos c i) (c i).2 (seen c i)).2, (ruleTwo (pos c i) (c i).2 (seen c i)).1)

/-- One round: any set of robots acts, the others stay. -/
def Step {k : ℕ} (c c' : Cfg k) : Prop := ∀ i, c' i = c i ∨ c' i = act c i

/-- A run of the repaired rule in global coordinates, with at most one crash: `live t` are the
robots that act in round `t`. -/
structure CRun (k : ℕ) where
  /-- the configurations -/
  conf : ℕ → Cfg k
  /-- the crashed robots -/
  crashed : Set (Fin k)
  /-- the robots that act in a round -/
  live : ℕ → Set (Fin k)
  one : crashed.Subsingleton
  fair : ∀ i, i ∉ crashed → ∀ t, ∃ t' ≥ t, i ∈ live t'
  acts : ∀ t i, i ∈ live t → conf (t + 1) i = act (conf t) i
  rests : ∀ t i, i ∉ live t → conf (t + 1) i = conf t i
  start_off : ∀ i, (conf 0 i).2 = cOff
  start_inj : Function.Injective (pos (conf 0))

/-- Robot `i` is a strict corner of the hull of all robots. -/
def Corner {k : ℕ} (c : Cfg k) (i : Fin k) : Prop :=
  pos c i ∉ convexHull ℝ (pos c '' {j | j ≠ i})

/-- **The invariant** of the repaired program from the first configuration that is not
collinear. -/
structure Inv {k : ℕ} (c : Cfg k) : Prop where
  /-- distinct points -/
  inj : Function.Injective (pos c)
  /-- not all robots on a line -/
  nonflat : ¬ Collinear ℝ (Set.range (pos c))
  /-- a robot that is not `Off` is a strict corner -/
  corner : ∀ i, (c i).2 ≠ cOff → Corner c i
  /-- no two `Off` robots are in line with a `Green` robot -/
  clear : ∀ i a b, (c i).2 = cGreen → (c a).2 = cOff → (c b).2 = cOff → a ≠ b →
    crs (pos c a - pos c i) (pos c b - pos c i) ≠ 0
  /-- no `Off` robot is between two `Green` robots -/
  apart : ∀ i j l, (c i).2 = cGreen → (c j).2 = cGreen → (c l).2 = cOff →
    pos c l ∉ openSegment ℝ (pos c i) (pos c j)

/-- Robot `i` makes a move onto its corner line segment when it acts from `c`. -/
def ClsMove {k : ℕ} (c : Cfg k) (i : Fin k) : Prop :=
  (c i).2 ≠ cOff ∧ 2 ≤ (offsOf (seen c i)).card ∧
    ClsCase (pos c i) (ccwNb (pos c i) (ptsOf (seen c i))) (cwNb (pos c i) (ptsOf (seen c i)))
      (offsOf (seen c i))

/-! ## The obligations -/

/-- **O1, engine bridge.** Every admitted run of `alProgramTwo` with a crash witness is, in global
coordinates, a run `CRun` with the same crashed robots (frames of the compass: translation and
unit only). -/
def BridgeStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), Function.Injective inst.start →
    ∀ e : PlaneRun axes_crash ((alProgramTwo.run k).at inst.pattern),
      Compose.Admitted (parts_crash.readings axes_crash goal_crash) (alProgramTwo.run k) rfl inst e →
      ∀ d : CrashData e, AtMostFaulty 1 d.crashed →
        ∃ R : CRun k, R.crashed = d.crashed ∧ ∀ t i, pos (R.conf t) i = (e.conf t i).1.1

/-- **O2, collinear start** (after Lemma 5.1, p. 43): from a collinear start the invariant holds
after finitely many rounds, without a collision before. -/
def LineStmt : Prop :=
  ∀ (k : ℕ) (R : CRun k), 3 ≤ k → Collinear ℝ (Set.range (pos (R.conf 0))) →
    ∃ T, (∀ t ≤ T, Function.Injective (pos (R.conf t))) ∧ Inv (R.conf T)

/-- **O3, corners stay corners in one round** (after Lemma 5.3, p. 44), and the robots do not
become collinear. -/
def CornerStep : Prop :=
  ∀ (k : ℕ) (c c' : Cfg k), Inv c → Step c c' →
    (∀ i, Corner c i → Corner c' i) ∧ ¬ Collinear ℝ (Set.range (pos c'))

/-- **O4, `Green` robots stay clear** of lines through two `Off` robots. -/
def ClearStep : Prop :=
  ∀ (k : ℕ) (c c' : Cfg k), Inv c → Step c c' →
    ∀ i a b, (c' i).2 = cGreen → (c' a).2 = cOff → (c' b).2 = cOff → a ≠ b →
      crs (pos c' a - pos c' i) (pos c' b - pos c' i) ≠ 0

/-- **O5, no `Off` robot gets between two `Green` robots** (after Lemma 5.4, p. 45). -/
def ApartStep : Prop :=
  ∀ (k : ℕ) (c c' : Cfg k), Inv c → Step c c' →
    ∀ i j l, (c' i).2 = cGreen → (c' j).2 = cGreen → (c' l).2 = cOff →
      pos c' l ∉ openSegment ℝ (pos c' i) (pos c' j)

/-- **O6, a move onto a corner line segment makes a new corner**, whatever the others do in the
round. -/
def ClsStep : Prop :=
  ∀ (k : ℕ) (c c' : Cfg k), Inv c → Step c c' → (∃ i, c' i = act c i ∧ ClsMove c i) →
    ∃ j, ¬ Corner c j ∧ Corner c' j

/-- **O7, the limit lemma.** If from round `T` on the invariant holds, the `Off` robots and the
corners stay the same and no robot moves onto a corner line segment, then at most one robot is
`Off`. -/
def LimitStmt : Prop :=
  ∀ (k : ℕ) (R : CRun k) (T : ℕ), (∀ t ≥ T, Inv (R.conf t)) →
    (∀ t ≥ T, ∀ i, (R.conf t i).2 = cOff ↔ (R.conf T i).2 = cOff) →
    (∀ t ≥ T, ∀ i, Corner (R.conf t) i ↔ Corner (R.conf T) i) →
    (∀ t ≥ T, ∀ i ∈ R.live t, ¬ ClsMove (R.conf t) i) →
    ∀ a b, (R.conf T a).2 = cOff → (R.conf T b).2 = cOff → a = b

/-- All obligations together. -/
structure Obligations : Prop where
  bridge : BridgeStmt
  line : LineStmt
  corner : CornerStep
  clear : ClearStep
  apart : ApartStep
  cls : ClsStep
  limit : LimitStmt

/-! ## The rule under the invariant -/

section Rule

variable {k : ℕ} {c : Cfg k}

theorem mem_ptsOf_seen {i : Fin k} (hc : Function.Injective (pos c)) {x : P} :
    x ∈ ptsOf (seen c i) ↔ ∃ j, j ≠ i ∧ SeesOpaque (pos c) i j ∧ pos c j = x := by
  classical
  simp only [ptsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨⟨j, hj, rfl⟩, hne⟩, rfl⟩
    exact ⟨j, fun h => hne (by rw [h]; rfl), hj, rfl⟩
  · rintro ⟨j, hji, hs, rfl⟩
    exact ⟨c j, ⟨⟨j, hs, rfl⟩, fun h => hji (hc h)⟩, rfl⟩

theorem mem_offsOf_seen {i : Fin k} {x : P} (hx : x ∈ offsOf (seen c i)) :
    ∃ j, (c j).2 = cOff ∧ pos c j = x := by
  classical
  simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨q, ⟨⟨⟨j, -, rfl⟩, -⟩, hq⟩, rfl⟩ := hx
  exact ⟨j, hq, rfl⟩

/-- In a configuration that is not collinear every robot sees at least two robots. -/
theorem seen_card_ne_one (hc : Function.Injective (pos c))
    (hn : ¬ Collinear ℝ (Set.range (pos c))) (i : Fin k) : (ptsOf (seen c i)).card ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
  apply hn
  rw [collinear_iff_of_mem (p₀ := pos c i) (Set.mem_range_self i)]
  refine ⟨x - pos c i, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hji : j = i
  · exact ⟨0, by rw [hji]; simp⟩
  · obtain ⟨j', hj', hs, μ, hμ, -, he⟩ := Shared.seen_first_common k (pos c) hc i j hji
    have hm : pos c j' ∈ ptsOf (seen c i) := (mem_ptsOf_seen hc).2 ⟨j', hj', hs, rfl⟩
    rw [hx, Finset.mem_singleton] at hm
    refine ⟨μ⁻¹, ?_⟩
    rw [← hm, he, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    simp

/-- A robot is a corner of what it sees exactly when it is a corner of the hull of all robots. -/
theorem corner_iff_seen (hc : Function.Injective (pos c)) (i : Fin k) :
    pos c i ∉ convexHull ℝ (ptsOf (seen c i) : Set P) ↔ Corner c i := by
  constructor
  · intro h hA
    obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (ptsOf (seen c i) : Set P))
      ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).isClosed h
    have hsub : pos c '' {j | j ≠ i} ⊆ {y | f y < f (pos c i)} := by
      rintro _ ⟨j, hji, rfl⟩
      obtain ⟨j', hj', hs, μ, hμ, -, he⟩ := Shared.seen_first_common k (pos c) hc i j hji
      have h1 := hfu (pos c j') (subset_convexHull ℝ _
        (Finset.mem_coe.2 ((mem_ptsOf_seen hc).2 ⟨j', hj', hs, rfl⟩)))
      have h2 : f (pos c j') - f (pos c i) = μ * (f (pos c j) - f (pos c i)) := by
        rw [← map_sub, he, map_smul, map_sub, smul_eq_mul]
      show f (pos c j) < f (pos c i)
      by_contra h3
      push Not at h3
      nlinarith
    have h4 := convexHull_min hsub (convex_halfSpace_lt f.toLinearMap.isLinear (f (pos c i))) hA
    exact lt_irrefl (f (pos c i)) h4
  · intro h hA
    refine h (convexHull_mono ?_ hA)
    intro y hy
    obtain ⟨j, hji, -, rfl⟩ := (mem_ptsOf_seen hc).1 (Finset.mem_coe.1 hy)
    exact ⟨j, hji, rfl⟩

/-- Under the invariant a robot that is not `Off` runs the corner rule. -/
theorem act_corner (h : Inv c) {i : Fin k} (hi : Corner c i) :
    ruleTwo (pos c i) (c i).2 (seen c i) = cornerTwo (pos c i) (c i).2 (seen c i) := by
  unfold ruleTwo
  rw [ite_eq_right (seen_card_ne_one h.inj h.nonflat i), ite_eq_left ((corner_iff_seen h.inj i).2 hi)]

/-- Under the invariant an `Off` corner turns `Red` and stays. -/
theorem act_off_corner (h : Inv c) {i : Fin k} (hi : Corner c i) (h0 : (c i).2 = cOff) :
    act c i = (pos c i, cRed) := by
  unfold act
  rw [act_corner h hi, cornerTwo, ite_eq_left h0]

/-- Under the invariant a robot that is no corner does nothing. -/
theorem act_inner (h : Inv c) {i : Fin k} (hi : ¬ Corner c i) : act c i = c i := by
  unfold act ruleTwo
  rw [ite_eq_right (seen_card_ne_one h.inj h.nonflat i),
    ite_eq_right (fun h1 => hi ((corner_iff_seen h.inj i).1 h1))]
  rfl

/-- Under the invariant a robot that is not `Off` does not turn `Off`. -/
theorem act_ne_off (h : Inv c) {i : Fin k} (h0 : (c i).2 ≠ cOff) : (act c i).2 ≠ cOff := by
  unfold act
  rw [act_corner h (h.corner i h0)]
  unfold cornerTwo
  rw [ite_eq_right h0]
  split_ifs <;> simp [cGreen, cRed, cOff]

/-- With at most one `Off` robot in the configuration a robot sees at most one. -/
theorem offs_card_le (h1 : ∀ a b, (c a).2 = cOff → (c b).2 = cOff → a = b) (i : Fin k) :
    (offsOf (seen c i)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := mem_offsOf_seen hx
  obtain ⟨b, hb, rfl⟩ := mem_offsOf_seen hy
  rw [h1 a b ha hb]

/-- With at most one `Off` robot a `Green` robot does nothing. -/
theorem act_green_late (h : Inv c) (h1 : ∀ a b, (c a).2 = cOff → (c b).2 = cOff → a = b)
    {i : Fin k} (hi : (c i).2 = cGreen) : act c i = c i := by
  have h0 : (c i).2 ≠ cOff := by rw [hi]; decide
  have hle := offs_card_le h1 i
  have : ruleTwo (pos c i) (c i).2 (seen c i) = (cGreen, pos c i) := by
    rw [act_corner h (h.corner i h0)]
    unfold cornerTwo
    rw [ite_eq_right h0]
    by_cases h2 : (offsOf (seen c i)).card = 0
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_left (by omega), ite_eq_left hi]
  unfold act
  rw [this]
  exact Prod.ext rfl hi.symm

/-- With at most one `Off` robot a `Red` robot turns `Green`. -/
theorem act_red_late (h : Inv c) (h1 : ∀ a b, (c a).2 = cOff → (c b).2 = cOff → a = b)
    {i : Fin k} (hi : (c i).2 = cRed) : (act c i).2 = cGreen := by
  have h0 : (c i).2 ≠ cOff := by rw [hi]; decide
  have hle := offs_card_le h1 i
  show (ruleTwo (pos c i) (c i).2 (seen c i)).1 = cGreen
  rw [act_corner h (h.corner i h0)]
  unfold cornerTwo
  rw [ite_eq_right h0]
  by_cases h2 : (offsOf (seen c i)).card = 0
  · rw [ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_left (by omega), ite_eq_right (by rw [hi]; decide)]

end Rule

/-! ## The assembly -/

section Assembly

variable {k : ℕ}

/-- A colour that is neither `Off` nor `Green` is `Red`. -/
theorem colour_cases (l : Fin 3) : l = cOff ∨ l = cRed ∨ l = cGreen := by
  revert l; decide

/-- **No collision in one round** (after Lemma 5.2, p. 44), from O3: two robots at one point are no
strict corners, so they were none before the round and did not move. -/
theorem inj_step (H : CornerStep) {c c' : Cfg k} (h : Inv c) (hs : Step c c') :
    Function.Injective (pos c') := by
  have key : ∀ i j, i ≠ j → pos c' i = pos c' j → c' i = c i := by
    intro i j hij he
    have hn : ¬ Corner c i := fun hi => (H k c c' h hs).1 i hi
      (he ▸ subset_convexHull ℝ _ ⟨j, hij.symm, rfl⟩)
    rcases hs i with h1 | h1
    · exact h1
    · rw [h1, act_inner h hn]
  intro i j he
  by_contra hij
  refine hij (h.inj ?_)
  show (c i).1 = (c j).1
  rw [← key i j hij he, ← key j i (fun h' => hij h'.symm) he.symm]
  exact he

/-- **The invariant is kept by one round** (from O3 to O5). -/
theorem inv_step (H : Obligations) {c c' : Cfg k} (h : Inv c) (hs : Step c c') : Inv c' where
  inj := inj_step H.corner h hs
  nonflat := (H.corner k c c' h hs).2
  corner := by
    intro i hi
    refine (H.corner k c c' h hs).1 i ?_
    by_contra hn
    have h0 : (c i).2 = cOff := by
      by_contra h0
      exact hn (h.corner i h0)
    rcases hs i with h1 | h1
    · exact hi (by rw [h1, h0])
    · exact hi (by rw [h1, act_inner h hn, h0])
  clear := H.clear k c c' h hs
  apart := H.apart k c c' h hs

theorem run_step (R : CRun k) (t : ℕ) : Step (R.conf t) (R.conf (t + 1)) := by
  intro i
  by_cases hi : i ∈ R.live t
  · exact Or.inr (R.acts t i hi)
  · exact Or.inl (R.rests t i hi)

/-- The invariant holds from the first round it holds. -/
theorem inv_from (H : Obligations) (R : CRun k) {T : ℕ} (h : Inv (R.conf T)) :
    ∀ t ≥ T, Inv (R.conf t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact inv_step H ih (run_step R t)

/-- **Safety**: the invariant holds from some round on, and no two robots ever share a point. -/
theorem safety (H : Obligations) (R : CRun k) (hk : 3 ≤ k) :
    (∀ t, Function.Injective (pos (R.conf t))) ∧ ∃ T, ∀ t ≥ T, Inv (R.conf t) := by
  have key : ∃ T, (∀ t ≤ T, Function.Injective (pos (R.conf t))) ∧ Inv (R.conf T) := by
    by_cases hf : Collinear ℝ (Set.range (pos (R.conf 0)))
    · exact H.line k R hk hf
    · refine ⟨0, fun t ht => ?_, R.start_inj, hf, fun i hi => absurd (R.start_off i) hi, ?_, ?_⟩
      · rw [Nat.le_zero.1 ht]; exact R.start_inj
      · intro i a b hi
        rw [R.start_off i] at hi
        exact absurd hi (by decide)
      · intro i j l hi
        rw [R.start_off i] at hi
        exact absurd hi (by decide)
  obtain ⟨T, h1, h2⟩ := key
  refine ⟨fun t => ?_, T, inv_from H R h2⟩
  rcases le_total t T with h | h
  · exact h1 t h
  · exact (inv_from H R h2 t h).inj

/-- An `Off` robot was `Off` before (under the invariant). -/
theorem off_before (R : CRun k) {t : ℕ} (h : Inv (R.conf t)) {i : Fin k}
    (hi : (R.conf (t + 1) i).2 = cOff) : (R.conf t i).2 = cOff := by
  by_contra h0
  rcases run_step R t i with h1 | h1
  · exact h0 (by rw [← h1]; exact hi)
  · exact act_ne_off h h0 (by rw [← h1]; exact hi)

/-- A sequence of natural numbers that does not grow from `T₀` on is constant from some round
on. -/
theorem eventually_const (f : ℕ → ℕ) (T₀ : ℕ) (hf : ∀ t ≥ T₀, f (t + 1) ≤ f t) :
    ∃ T ≥ T₀, ∀ t ≥ T, f t = f T := by
  classical
  have hex : ∃ n, ∃ t ≥ T₀, f t = n := ⟨_, T₀, le_rfl, rfl⟩
  obtain ⟨T, hT, hTn⟩ := Nat.find_spec hex
  refine ⟨T, hT, fun t ht => le_antisymm ?_ ?_⟩
  · induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => exact (hf t (le_trans hT h)).trans ih
  · rw [hTn]
    exact Nat.find_min' hex ⟨t, le_trans hT ht, rfl⟩

/-- **Progress** (from O3, O6 and O7): from some round on at most one robot is `Off`. -/
theorem progress (H : Obligations) (R : CRun k) {T₀ : ℕ} (hI : ∀ t ≥ T₀, Inv (R.conf t)) :
    ∃ T ≥ T₀, ∀ t ≥ T, ∀ a b, (R.conf t a).2 = cOff → (R.conf t b).2 = cOff → a = b := by
  classical
  let O : ℕ → Finset (Fin k) := fun t => Finset.univ.filter fun i => (R.conf t i).2 = cOff
  let N : ℕ → Finset (Fin k) := fun t => Finset.univ.filter fun i => ¬ Corner (R.conf t) i
  have hO : ∀ t ≥ T₀, O (t + 1) ⊆ O t := by
    intro t ht i hi
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact off_before R (hI t ht) hi
  have hN : ∀ t ≥ T₀, N (t + 1) ⊆ N t := by
    intro t ht i hi
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi ((H.corner k _ _ (hI t ht) (run_step R t)).1 i h)
  obtain ⟨T, hT, hc⟩ := eventually_const (fun t => (O t).card + (N t).card) T₀ fun t ht =>
    Nat.add_le_add (Finset.card_le_card (hO t ht)) (Finset.card_le_card (hN t ht))
  have hsub : ∀ t ≥ T, O t ⊆ O T ∧ N t ⊆ N T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨subset_rfl, subset_rfl⟩
    | succ t h ih =>
      exact ⟨(hO t (le_trans hT h)).trans ih.1, (hN t (le_trans hT h)).trans ih.2⟩
  have heq : ∀ t ≥ T, O t = O T ∧ N t = N T := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsub t ht
    have h3 := hc t ht
    have h4 := Finset.card_le_card h1
    have h5 := Finset.card_le_card h2
    exact ⟨Finset.eq_of_subset_of_card_le h1 (by omega),
      Finset.eq_of_subset_of_card_le h2 (by omega)⟩
  have hoff : ∀ t ≥ T, ∀ i, (R.conf t i).2 = cOff ↔ (R.conf T i).2 = cOff := by
    intro t ht i
    have := Finset.ext_iff.1 (heq t ht).1 i
    simpa only [O, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hcor : ∀ t ≥ T, ∀ i, Corner (R.conf t) i ↔ Corner (R.conf T) i := by
    intro t ht i
    have := Finset.ext_iff.1 (heq t ht).2 i
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact not_iff_not.1 this
  have hlim := H.limit k R T (fun t ht => hI t (le_trans hT ht)) hoff hcor (by
    intro t ht i hi hcls
    obtain ⟨j, hj, hj'⟩ := H.cls k _ _ (hI t (le_trans hT ht)) (run_step R t)
      ⟨i, R.acts t i hi, hcls⟩
    exact hj ((hcor t ht j).2 ((hcor (t + 1) (Nat.le_succ_of_le ht) j).1 hj')))
  refine ⟨T, hT, fun t ht a b ha hb => hlim a b ((hoff t ht a).1 ha) ((hoff t ht b).1 hb)⟩

/-- **Termination**: once at most one robot is `Off`, all robots stand still from some round on,
and every correct robot is `Off` or `Green`. -/
theorem termination (R : CRun k) {T₀ : ℕ} (hI : ∀ t ≥ T₀, Inv (R.conf t))
    (h1 : ∀ t ≥ T₀, ∀ a b, (R.conf t a).2 = cOff → (R.conf t b).2 = cOff → a = b) :
    ∃ T ≥ T₀, (∀ t ≥ T, R.conf t = R.conf T) ∧
      ∀ i, i ∉ R.crashed → (R.conf T i).2 = cOff ∨ (R.conf T i).2 = cGreen := by
  have hle : ∀ t ≥ T₀, ∀ i, ((R.conf t i).2 : ℕ) ≤ ((R.conf (t + 1) i).2 : ℕ) := by
    intro t ht i
    rcases run_step R t i with h | h
    · rw [h]
    · rcases colour_cases (R.conf t i).2 with h2 | h2 | h2
      · rw [h2]; exact Nat.zero_le _
      · rw [h, act_red_late (hI t ht) (h1 t ht) h2, h2]; decide
      · rw [h, act_green_late (hI t ht) (h1 t ht) h2]
  have hb : ∀ t, ∑ i, ((R.conf t i).2 : ℕ) ≤ 2 * k := by
    intro t
    calc ∑ i, ((R.conf t i).2 : ℕ) ≤ ∑ _i : Fin k, 2 :=
          Finset.sum_le_sum fun i _ => by omega
      _ = 2 * k := by simp [mul_comm]
  obtain ⟨T, hT, hc⟩ := eventually_const (fun t => 2 * k - ∑ i, ((R.conf t i).2 : ℕ)) T₀
    fun t ht => Nat.sub_le_sub_left (Finset.sum_le_sum fun i _ => hle t ht i) _
  have hcol : ∀ t ≥ T, ∀ i, (R.conf (t + 1) i).2 = (R.conf t i).2 := by
    intro t ht i
    have e1 := hc t ht
    have e2 := hc (t + 1) (Nat.le_succ_of_le ht)
    have b1 := hb t
    have b2 := hb (t + 1)
    have hs : ∑ i, ((R.conf t i).2 : ℕ) = ∑ i, ((R.conf (t + 1) i).2 : ℕ) := by omega
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => hle t (le_trans hT ht) i).1 hs i
      (Finset.mem_univ i)
    exact (Fin.ext this).symm
  have hstay : ∀ t ≥ T, R.conf (t + 1) = R.conf t := by
    intro t ht
    have ht0 := le_trans hT ht
    funext i
    rcases run_step R t i with h | h
    · exact h
    · have hcl := hcol t ht i
      rcases colour_cases (R.conf t i).2 with h2 | h2 | h2
      · by_cases hco : Corner (R.conf t) i
        · rw [h, act_off_corner (hI t ht0) hco h2, h2] at hcl
          exact absurd (show cRed = cOff from hcl) (by decide)
        · rw [h, act_inner (hI t ht0) hco]
      · rw [h, act_red_late (hI t ht0) (h1 t ht0) h2, h2] at hcl
        exact absurd hcl (by decide)
      · rw [h, act_green_late (hI t ht0) (h1 t ht0) h2]
  have hconst : ∀ t ≥ T, R.conf t = R.conf T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t h ih => rw [hstay t h, ih]
  refine ⟨T, hT, hconst, fun i hi => ?_⟩
  rcases colour_cases (R.conf T i).2 with h2 | h2 | h2
  · exact Or.inl h2
  · obtain ⟨t, ht, hl⟩ := R.fair i hi T
    have h3 := R.acts t i hl
    rw [hconst (t + 1) (Nat.le_succ_of_le ht), hconst t ht] at h3
    have h4 := act_red_late (hI T hT) (h1 T hT) h2
    rw [← h3, h2] at h4
    exact absurd h4 (by decide)
  · exact Or.inr h2

/-- **Final visibility**: under the invariant, with at most one `Off` robot, two robots that are
`Off` or `Green` see each other. -/
theorem visible_late {c : Cfg k} (h : Inv c)
    (h1 : ∀ a b, (c a).2 = cOff → (c b).2 = cOff → a = b) {i j : Fin k} (_hij : i ≠ j)
    (hi : (c i).2 = cOff ∨ (c i).2 = cGreen) (hj : (c j).2 = cOff ∨ (c j).2 = cGreen) :
    SeesOpaque (pos c) i j := by
  intro l hli hlj hl
  by_cases h0 : (c l).2 = cOff
  · rcases hi with hi | hi
    · exact hli (h1 l i h0 hi)
    · rcases hj with hj | hj
      · exact hlj (h1 l j h0 hj)
      · exact h.apart i j l hi hj h0 hl
  · refine h.corner l h0 ?_
    have hsub := (convex_convexHull ℝ (pos c '' {j | j ≠ l})).openSegment_subset
      (subset_convexHull ℝ _ ⟨i, hli.symm, rfl⟩) (subset_convexHull ℝ _ ⟨j, hlj.symm, rfl⟩)
    exact hsub hl

/-- **The run-level statement** from the obligations: no two robots ever share a point (crashed
ones included), and from some round on all robots stand still and the correct ones see each
other. -/
theorem run_solves (H : Obligations) (R : CRun k) (hk : 3 ≤ k) :
    (∀ t, Function.Injective (pos (R.conf t))) ∧ ∃ T, ∀ t ≥ T, R.conf t = R.conf T ∧
      ∀ i, i ∉ R.crashed → ∀ j, j ∉ R.crashed → i ≠ j → SeesOpaque (pos (R.conf t)) i j := by
  obtain ⟨hinj, T₀, hI⟩ := safety H R hk
  obtain ⟨T₁, h01, h1⟩ := progress H R hI
  obtain ⟨T, hT, hst, hcol⟩ := termination R (fun t ht => hI t (le_trans h01 ht)) h1
  refine ⟨hinj, T, fun t ht => ⟨hst t ht, fun i hi j hj hij => ?_⟩⟩
  rw [hst t ht]
  exact visible_late (hI T (le_trans h01 hT)) (h1 T hT) hij (hcol i hi) (hcol j hj)

/-- **Assembly**: from the obligations the repaired program meets the goal of `model_crash` on
every world with at least three robots (the statement of hub task #2994, for `alProgramTwo`). -/
theorem alTwo_solves (H : Obligations) (w : model_crash.World) (h : 3 ≤ model_crash.team w) :
    model_crash.Solves ⟨alProgramTwo, alProgramTwo_admissible⟩ w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : 3 ≤ k := h
  show (Compose.modelOf axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)).Solves
    (Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl)
      ⟨alProgramTwo, alProgramTwo_admissible⟩ () k) ⟨⟨k, inst⟩, hwf⟩
  rw [uniformRun_crash ⟨alProgramTwo, alProgramTwo_admissible⟩ (k := k) hwf.1]
  refine ⟨rfl, fun h' e he0 hs hf hfa => ?_⟩
  have hinj : Function.Injective inst.start := hwf.2.2
  show ∀ d : CrashData e, AtMostFaulty
      (MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.crashBudget axes_crash k) d.crashed →
    ∃ T, mutualVisibilityFrom .terminating (correctRobots d.crashed) (fun t i => (e.conf t i).1.1) T
  intro d hd
  obtain ⟨R, hR, hp⟩ := H.bridge k inst hinj e ⟨he0, hs, hf, hfa⟩ d hd
  obtain ⟨hi, T, hT⟩ := run_solves H R hk
  have hpt : ∀ t, (fun i => (e.conf t i).1.1) = pos (R.conf t) := fun t =>
    funext fun i => (hp t i).symm
  have hmem : ∀ i, i ∈ correctRobots d.crashed → i ∉ R.crashed := by
    intro i hi'
    rw [hR]
    simpa [correctRobots] using hi'
  refine ⟨T, fun t i _ j _ hij => ?_, fun i _ t ht => ?_, fun t ht i hi' j hj' hij => ?_⟩
  · show (fun i => (e.conf t i).1.1) i ≠ (fun i => (e.conf t i).1.1) j
    rw [hpt t]
    exact fun h0 => hij (hi t h0)
  · show (fun i => (e.conf t i).1.1) i = (fun i => (e.conf T i).1.1) i
    rw [hpt t, hpt T, (hT t ht).1]
  · show SeesOpaque (fun i => (e.conf t i).1.1) i j
    rw [hpt t]
    exact (hT t ht).2 i (hmem i hi') j (hmem j hj') hij

/-- **The crash-tolerant three-colour solver from the obligations**: the statement of
`Solver.crash_solver_exists` (hub task #1720), with the repaired program as witness. -/
theorem crash_solver_of_obligations (H : Obligations) :
    ∃ u : model_crash.Algo, ∀ w : model_crash.World, 3 ≤ model_crash.team w →
      model_crash.coloursAt u w ≤ 3 ∧ model_crash.Solves u w :=
  ⟨⟨alProgramTwo, alProgramTwo_admissible⟩,
    fun w h => ⟨alProgramTwo_colours w, alTwo_solves H w h⟩⟩

end Assembly

/-! ## The printed algorithm, read literally, does not stop

The start `(1,0), (-1,0), (0,-1), (0,1)`, the robot at `(1,0)` crashed before the first round,
every other robot active in every round, compass frames. -/

section Refutation

open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

/-- The point `(x, y)`. -/
noncomputable def pt (x y : ℝ) : P := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

theorem pt_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  MobilityMatters.Survey.MutualVisibility.Shared.PtExt.pt_ext h0 h1

theorem pt_ne_left {x y x' y' : ℝ} (h : x ≠ x') : pt x y ≠ pt x' y' := fun he =>
  h (by simpa using congrArg (fun p : P => p 0) he)

theorem pt_ne_right {x y x' y' : ℝ} (h : y ≠ y') : pt x y ≠ pt x' y' := fun he =>
  h (by simpa using congrArg (fun p : P => p 1) he)

/-- The value of `argminOn` at a strict minimum. -/
theorem argminOn_eq {α : Type} {s : Finset α} {f : α → ℝ} {d a : α} (ha : a ∈ s)
    (h : ∀ z ∈ s, z ≠ a → f a < f z) : argminOn s f d = a := by
  have hs : s.Nonempty := ⟨a, ha⟩
  unfold argminOn
  rw [dite_eq_left hs]
  obtain ⟨hm, hle⟩ := Classical.choose_spec (Finset.exists_min_image s f hs)
  by_contra hne
  exact absurd (hle a ha) (not_le.2 (h _ hm hne))

theorem argminOn_singleton {α : Type} (a : α) (f : α → ℝ) (d : α) : argminOn {a} f d = a :=
  argminOn_eq (Finset.mem_singleton_self a) fun _ hz hne => absurd (Finset.mem_singleton.1 hz) hne

/-- The counterclockwise neighbour, when all other points are strictly to its left. -/
theorem ccwNb_eq {p a : P} {pts : Finset P} (ha : a ∈ pts)
    (h : ∀ z ∈ pts, z ≠ a → 0 < crs (a - p) (z - p)) : ccwNb p pts = a := by
  classical
  unfold ccwNb
  have hf : (pts.filter fun q => ∀ z ∈ pts, 0 ≤ crs (q - p) (z - p)) = {a} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hz⟩
      by_contra hne
      have h1 := h q hq hne
      have h2 := hz a ha
      unfold crs at h1 h2
      linarith
    · rintro rfl
      refine ⟨ha, fun z hz => ?_⟩
      by_cases hza : z = q
      · rw [hza]; unfold crs; linarith
      · exact (h z hz hza).le
  convert argminOn_singleton a (fun q => dist p q) p using 2

/-- The clockwise neighbour, when all other points are strictly to its right. -/
theorem cwNb_eq {p a : P} {pts : Finset P} (ha : a ∈ pts)
    (h : ∀ z ∈ pts, z ≠ a → crs (a - p) (z - p) < 0) : cwNb p pts = a := by
  classical
  unfold cwNb
  have hf : (pts.filter fun q => ∀ z ∈ pts, crs (q - p) (z - p) ≤ 0) = {a} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hz⟩
      by_contra hne
      have h1 := h q hq hne
      have h2 := hz a ha
      unfold crs at h1 h2
      linarith
    · rintro rfl
      refine ⟨ha, fun z hz => ?_⟩
      by_cases hza : z = q
      · rw [hza]; unfold crs; linarith
      · exact (h z hz hza).le
  convert argminOn_singleton a (fun q => dist p q) p using 2

/-- A point strictly beyond a finite set in a direction is not in its hull. -/
theorem not_mem_hull_of_lt {S : Set P} {p : P} (f : P →ₗ[ℝ] ℝ) (h : ∀ q ∈ S, f q < f p) :
    p ∉ convexHull ℝ S := fun hp =>
  lt_irrefl (f p) (show f p < f p from convexHull_min (t := {q | f q < f p}) h
    (convex_halfSpace_lt f.isLinear (f p)) hp)

/-- The coordinate `i` as a linear map. -/
noncomputable def coord (i : Fin 2) : P →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : P →L[ℝ] ℝ).toLinearMap

@[simp] theorem coord_apply (i : Fin 2) (v : P) : coord i v = v i := rfl

/-- A point with the greatest `x` of a set is not in the interior of its hull. -/
theorem not_interior_of_le {S : Set P} {p : P} (h : ∀ q ∈ S, q 0 ≤ p 0) :
    p ∉ interior (convexHull ℝ S) := by
  intro hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hq : p + (ε / 2) • pt 1 0 ∈ convexHull ℝ S := by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖pt 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [h1, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2 : (coord 0) (p + (ε / 2) • pt 1 0) ≤ p 0 :=
    convexHull_min (t := {q | (coord 0) q ≤ p 0}) (fun q hq => h q hq)
      (convex_halfSpace_le (coord 0).isLinear (p 0)) hq
  simp at h2
  linarith

/-- What a side robot of the diamond sees: the `Off` robot at `(1,0)`, the `Red` one at `(-1,0)`
and its partner. -/
noncomputable def viewSide (y : ℝ) (l : Fin 3) : Finset (P × Fin 3) :=
  open Classical in {(pt 1 0, cOff), (pt (-1) 0, cRed), (pt 0 (-y), l)}

theorem pts_viewSide (y : ℝ) (l : Fin 3) :
    (open Classical in (viewSide y l).image Prod.fst) = {pt 1 0, pt (-1) 0, pt 0 (-y)} := by
  classical
  simp [viewSide, Finset.image_insert, Finset.image_singleton]

theorem offs_viewSide (y : ℝ) {l : Fin 3} (hl : l ≠ cOff) :
    (open Classical in ((viewSide y l).filter fun q => q.2 = cOff).image Prod.fst) = {pt 1 0} := by
  classical
  have h : (viewSide y l).filter (fun q => q.2 = cOff) = {(pt 1 0, cOff)} := by
    ext q
    simp only [viewSide, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · rfl
      · exact absurd h (by decide)
      · exact absurd h hl
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  rw [h, Finset.image_singleton]

/-- **Lines 36-37 of Alg. 2 on the diamond**: a side robot at `(0, y)`, `Red` or `Green`, moves to
`(0, y/2)` and is `Green`. -/
theorem corner_side {y : ℝ} (hy : y ≠ 0) {l : Fin 3} (hl : l ≠ cOff) :
    cornerStep (pt 0 y) l (viewSide y l) = (cGreen, pt 0 (y / 2)) := by
  classical
  have hpts := pts_viewSide y l
  have hoffs := offs_viewSide y hl
  have h1m : (pt 1 0, cOff) ∈ viewSide y l := by simp [viewSide]
  have h2m : (pt (-1) 0, cRed) ∈ viewSide y l := by simp [viewSide]
  have hne : (pt 1 0, cOff) ≠ (pt (-1) 0, cRed) := fun h =>
    absurd (congrArg Prod.snd h) (by show ¬ cOff = cRed; decide)
  have hnb : (ccwNb (pt 0 y) {pt 1 0, pt (-1) 0, pt 0 (-y)} = pt 1 0 ∧
      cwNb (pt 0 y) {pt 1 0, pt (-1) 0, pt 0 (-y)} = pt (-1) 0) ∨
      (ccwNb (pt 0 y) {pt 1 0, pt (-1) 0, pt 0 (-y)} = pt (-1) 0 ∧
      cwNb (pt 0 y) {pt 1 0, pt (-1) 0, pt 0 (-y)} = pt 1 0) := by
    rcases lt_or_gt_of_ne hy with h | h
    · refine Or.inl ⟨ccwNb_eq (by simp) ?_, cwNb_eq (by simp) ?_⟩ <;>
      · intro z hz hza
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> first
          | exact absurd rfl hza
          | (simp [crs]; linarith)
    · refine Or.inr ⟨ccwNb_eq (by simp) ?_, cwNb_eq (by simp) ?_⟩ <;>
      · intro z hz hza
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> first
          | exact absurd rfl hza
          | (simp [crs]; linarith)
  unfold cornerStep
  simp only [hpts, hoffs]
  rw [ite_eq_right hl, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right,
    ite_eq_left (Finset.card_singleton _), argminOn_singleton, ite_eq_left]
  · refine Prod.ext rfl ?_
    show midpoint ℝ _ _ = _
    rcases hnb with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;>
    · apply pt_ext
      · simp [midpoint_eq_smul_add]
      · simp [midpoint_eq_smul_add]; ring
  · rcases hnb with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ha.symm
    · exact Or.inr hb.symm
  · rw [Finset.card_singleton]; decide
  · rintro ⟨-, k, -, -, -, hk⟩
    by_cases h : (pt 1 0, cOff) = k
    · exact absurd (hk _ h2m fun h' => hne (h.trans h'.symm)) (by show ¬ cRed = cGreen; decide)
    · exact absurd (hk _ h1m h) (by show ¬ cOff = cGreen; decide)
  · rintro ⟨k, -, -, -, hk⟩
    by_cases h : (pt 1 0, cOff) = k
    · exact absurd (hk _ h2m fun h' => hne (h.trans h'.symm)) (by show ¬ cRed = cGreen; decide)
    · exact absurd (hk _ h1m h) (by show ¬ cOff = cGreen; decide)
  · rintro ⟨-, hk⟩
    exact absurd (hk _ h1m) (by show ¬ cOff = cGreen; decide)
  · rintro ⟨-, hk⟩
    exact absurd (hk _ h1m) (by show ¬ (cOff = cRed ∨ cOff = cGreen); decide)

/-- What the robot at `(-1,0)` sees. -/
noncomputable def viewLeft (y : ℝ) (l : Fin 3) : Finset (P × Fin 3) :=
  open Classical in {(pt 1 0, cOff), (pt 0 (-y), l), (pt 0 y, l)}

/-- **Lines 22-35 of Alg. 2 read literally on the diamond**: the robot at `(-1,0)` has
`rmax = rin`, no branch applies, it stays `Red` for ever. -/
theorem corner_left {y : ℝ} (hy : 0 < y) {l : Fin 3} (hl : l ≠ cOff) :
    cornerStep (pt (-1) 0) cRed (viewLeft y l) = (cRed, pt (-1) 0) := by
  classical
  have hpts : (viewLeft y l).image Prod.fst = {pt 1 0, pt 0 (-y), pt 0 y} := by
    simp [viewLeft, Finset.image_insert, Finset.image_singleton]
  have hoffs : ((viewLeft y l).filter fun q => q.2 = cOff).image Prod.fst = {pt 1 0} := by
    have h : (viewLeft y l).filter (fun q => q.2 = cOff) = {(pt 1 0, cOff)} := by
      ext q
      simp only [viewLeft, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · rfl
        · exact absurd h hl
        · exact absurd h hl
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
    rw [h, Finset.image_singleton]
  have h1m : (pt 1 0, cOff) ∈ viewLeft y l := by simp [viewLeft]
  have ha : ccwNb (pt (-1) 0) {pt 1 0, pt 0 (-y), pt 0 y} = pt 0 (-y) := by
    refine ccwNb_eq (by simp) ?_
    intro z hz hza
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> first
      | exact absurd rfl hza
      | (simp [crs]; linarith)
  have hb : cwNb (pt (-1) 0) {pt 1 0, pt 0 (-y), pt 0 y} = pt 0 y := by
    refine cwNb_eq (by simp) ?_
    intro z hz hza
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> first
      | exact absurd rfl hza
      | (simp [crs]; linarith)
  have hmaxV : lexMax (insert (pt (-1) 0) {pt 1 0, pt 0 (-y), pt 0 y}) (pt (-1) 0) = pt 1 0 := by
    unfold lexMax
    have h1 : argminOn (insert (pt (-1) 0) {pt 1 0, pt 0 (-y), pt 0 y}) (fun q : P => -(q 0))
        (pt (-1) 0) = pt 1 0 := by
      refine argminOn_eq (by simp) ?_
      intro z hz hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · simp
      · exact absurd rfl hza
      · simp
      · simp
    rw [h1]
    have h2 : ((insert (pt (-1) 0) ({pt 1 0, pt 0 (-y), pt 0 y} : Finset P)).filter
        fun q => q 0 = (pt 1 0) 0) = {pt 1 0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · simp at h; linarith
        · rfl
        · simp at h
        · simp at h
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), rfl⟩
    rw [h2, argminOn_singleton]
  have hint : interiorDest (pt (-1) 0) (pt 0 (-y)) (pt 0 y) (pt 1 0)
      (insert (pt (-1) 0) {pt 1 0, pt 0 (-y), pt 0 y}) {pt 1 0, pt 0 (-y), pt 0 y} = none := by
    unfold interiorDest
    simp only [hmaxV]
    rw [ite_eq_right (pt_ne_left (by norm_num) : pt 1 0 ≠ pt (-1) 0)]
    have h0 : crs (pt 1 0 - pt 1 0) (pt (-1) 0 - pt 1 0) = 0 := by simp [crs]
    rw [h0, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  have hV : ∀ q ∈ ((insert (pt (-1) 0) ({pt 1 0, pt 0 (-y), pt 0 y} : Finset P) : Finset P) :
      Set P), q 0 ≤ (pt 1 0) 0 := by
    intro q hq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  unfold cornerStep
  simp only [hpts, hoffs]
  rw [ite_eq_right (by decide), ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right,
    ite_eq_right, ite_eq_left (Finset.card_singleton _), argminOn_singleton, ha, hb,
    ite_eq_right, hint]
  · rintro (h | h)
    · exact pt_ne_left (by norm_num) h
    · exact pt_ne_left (by norm_num) h
  · rw [Finset.card_singleton]; decide
  · rintro ⟨h, -⟩
    exact absurd h (by decide)
  · rintro ⟨k, hk, hk0, hki, -⟩
    have hk1 : k = (pt 1 0, cOff) := by
      simp only [viewLeft, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rfl
      · exact absurd hk0 hl
      · exact absurd hk0 hl
    rw [hk1] at hki
    exact not_interior_of_le hV hki
  · rintro ⟨h, -⟩
    exact absurd h (by decide)
  · rintro ⟨-, hk⟩
    exact absurd (hk _ h1m) (by show ¬ (cOff = cRed ∨ cOff = cGreen); decide)

/-- `alStep` as a function of the own point and colour and of the other robots seen. -/
noncomputable def alOut (p : P) (l : Fin 3) (L : Finset (P × Fin 3)) : Fin 3 × P :=
  (alStep ⟨p, ∅, some l, L⟩).2

/-- The printed rule at a corner that sees at least two robots. -/
theorem alOut_corner {p : P} {l : Fin 3} {L : Finset (P × Fin 3)}
    (hL : ∀ q ∈ L, q.1 ≠ p) (hcard : (open Classical in (L.image Prod.fst).card) ≠ 1)
    (hp : p ∉ convexHull ℝ ((open Classical in L.image Prod.fst : Finset P) : Set P)) :
    alOut p l L = cornerStep p l L := by
  classical
  have hf : L.filter (fun q => q.1 ≠ p) = L := Finset.filter_true_of_mem hL
  simp only [alOut, alStep, Option.getD_some]
  rw [hf, ite_eq_right hcard, ite_eq_left hp]

/-- The algorithm of `alProgram` for four robots. -/
noncomputable abbrev alg4 : PlaneAlgo axes_crash 4 := (alProgram.run 4).at 0

/-- The common compass, rigid moves. -/
noncomputable def adv4 : PlaneAdv 4 := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The configurations of the engine for `alg4`. -/
abbrev EConf := Configuration (PlaneAlgo.system axes_crash alg4) (planeState axes_crash.memory)

/-- The points and colours of an engine configuration. -/
def cfgOf (c : EConf) : Cfg 4 := fun i => (c i).1

/-- One active robot of the engine: the printed rule on its local view, moved back to global
coordinates. -/
theorem engine_raw (c : EConf) (i : Fin 4) :
    ((step (PlaneAlgo.system axes_crash alg4) (PlaneAlgo.algorithm axes_crash alg4) Set.univ
      adv4 c) i).1 = (open Classical in
      let out := (alStep ⟨compassFrame.toLocal (pos (cfgOf c) i),
        (sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j) compassFrame
          (pos (cfgOf c)) i).toFinset, some (cfgOf c i).2,
        ((compassFrame.toLocal (pos (cfgOf c) i), (cfgOf c i).2) ::ₘ
          (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) (pos (cfgOf c)) i).val.map
          (fun j => (compassFrame.toLocal (pos (cfgOf c) j), (cfgOf c j).2))).toFinset⟩).2
      (compassFrame.toGlobal out.2, out.1)) := by
  simp only [step, Set.mem_univ, ↓reduceIte]
  rfl

/-- One active robot of the engine under the compass frame, in global coordinates. -/
theorem engine_step (c : EConf) (i : Fin 4) :
    ((step (PlaneAlgo.system axes_crash alg4) (PlaneAlgo.algorithm axes_crash alg4) Set.univ
      adv4 c) i).1 = ((alOut (pos (cfgOf c) i) (cfgOf c i).2 (seen (cfgOf c) i)).2,
        (alOut (pos (cfgOf c) i) (cfgOf c i).2 (seen (cfgOf c) i)).1) := by
  classical
  have hL : (((compassFrame.toLocal (pos (cfgOf c) i), (cfgOf c i).2) ::ₘ
      (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) (pos (cfgOf c)) i).val.map
        (fun j => (compassFrame.toLocal (pos (cfgOf c) j), (cfgOf c j).2))).toFinset).filter
      (fun q => q.1 ≠ compassFrame.toLocal (pos (cfgOf c) i)) = seen (cfgOf c) i := by
    simp only [compassFrame_toLocal]
    ext q
    simp only [seen, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_map,
      Finset.mem_val, sightRobots, visibleRobots, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨rfl | ⟨j, ⟨-, hj⟩, rfl⟩, hne⟩
      · exact absurd rfl hne
      · exact ⟨⟨j, hj, rfl⟩, hne⟩
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      exact ⟨Or.inr ⟨j, ⟨⟨fun h => hne (by rw [h]; rfl), trivial⟩, hj⟩, rfl⟩, hne⟩
  have hseen : (seen (cfgOf c) i).filter (fun q => q.1 ≠ pos (cfgOf c) i) = seen (cfgOf c) i :=
    Finset.filter_true_of_mem fun q hq => (Finset.mem_filter.1 hq).2
  have key : ∀ (own : P) (s : Finset P) (M : Finset (P × Fin 3)), own = pos (cfgOf c) i →
      M.filter (fun q => q.1 ≠ own) = seen (cfgOf c) i →
      (alStep ⟨own, s, some (cfgOf c i).2, M⟩).2 =
        alOut (pos (cfgOf c) i) (cfgOf c i).2 (seen (cfgOf c) i) := by
    rintro own s M rfl hM
    simp only [alOut, alStep, hM, hseen]
  have h1 := key _ (sightPositions Visibility.unlimited
    (fun c i j => SeesOpaque c i j) compassFrame (pos (cfgOf c)) i).toFinset _
    (compassFrame_toLocal _) hL
  rw [engine_raw, h1]
  exact Prod.ext (compassFrame_toGlobal _) rfl

/-- The diamond: the crashed `Off` robot at `(1,0)`, a robot at `(-1,0)`, two at `(0, -y)` and
`(0, y)`. -/
noncomputable def dia (y : ℝ) (l₁ l : Fin 3) : Cfg 4 :=
  ![(pt 1 0, cOff), (pt (-1) 0, l₁), (pt 0 (-y), l), (pt 0 y, l)]

theorem dia_corner {y : ℝ} (hy : 0 < y) (l₁ l : Fin 3) (i : Fin 4) : Corner (dia y l₁ l) i := by
  have h : ∀ f : P →ₗ[ℝ] ℝ, (∀ j, j ≠ i → f (pos (dia y l₁ l) j) < f (pos (dia y l₁ l) i)) →
      Corner (dia y l₁ l) i := by
    intro f hf
    refine not_mem_hull_of_lt f ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hf j hj
  fin_cases i
  · refine h (coord 0) fun j hj => ?_
    fin_cases j <;> first | exact absurd rfl hj | simp [pos, dia]
  · refine h (-coord 0) fun j hj => ?_
    fin_cases j <;> first | exact absurd rfl hj | simp [pos, dia]
  · refine h (-coord 1) fun j hj => ?_
    fin_cases j <;> first | exact absurd rfl hj | (simp [pos, dia]; done) | (simp [pos, dia]; linarith)
  · refine h (coord 1) fun j hj => ?_
    fin_cases j <;> first | exact absurd rfl hj | (simp [pos, dia]; done) | (simp [pos, dia]; linarith)

theorem dia_seen {y : ℝ} (hy : 0 < y) (l₁ l : Fin 3) (i : Fin 4) :
    seen (dia y l₁ l) i = open Classical in (Finset.univ.filter fun j => j ≠ i).image
      (dia y l₁ l) := by
  classical
  have hne : ∀ j, j ≠ i → pos (dia y l₁ l) j ≠ pos (dia y l₁ l) i := fun j hj h =>
    dia_corner hy l₁ l i (h ▸ subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  have hsee : ∀ j, j ≠ i → SeesOpaque (pos (dia y l₁ l)) i j := by
    intro j _ m hmi hmj hm
    refine dia_corner hy l₁ l m ?_
    exact (convex_convexHull ℝ (pos (dia y l₁ l) '' {j | j ≠ m})).openSegment_subset
      (subset_convexHull ℝ _ ⟨i, hmi.symm, rfl⟩) (subset_convexHull ℝ _ ⟨j, hmj.symm, rfl⟩) hm
  ext q
  simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, -, rfl⟩, hq⟩
    exact ⟨j, fun h => hq (by rw [h]; rfl), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hsee j hj, rfl⟩, hne j hj⟩

/-- On the diamond every robot runs the corner rule. -/
theorem dia_out {y : ℝ} (hy : 0 < y) (l₁ l : Fin 3) (i : Fin 4) :
    alOut (pos (dia y l₁ l) i) (dia y l₁ l i).2 (seen (dia y l₁ l) i) =
      cornerStep (pos (dia y l₁ l) i) (dia y l₁ l i).2 (seen (dia y l₁ l) i) := by
  classical
  have hsub : (((seen (dia y l₁ l) i).image Prod.fst : Finset P) : Set P) ⊆
      pos (dia y l₁ l) '' {j | j ≠ i} := by
    intro x hx
    rw [dia_seen hy, Finset.image_image] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩
  refine alOut_corner (fun q hq => (Finset.mem_filter.1 hq).2) ?_
    fun h => dia_corner hy l₁ l i (convexHull_mono hsub h)
  intro h1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
  have hm : ∀ j, j ≠ i → pos (dia y l₁ l) j = x := by
    intro j hj
    have : pos (dia y l₁ l) j ∈ (seen (dia y l₁ l) i).image Prod.fst := by
      rw [dia_seen hy, Finset.image_image]
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    rw [hx] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨a, b, hai, hbi, hab⟩ : ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ a ≠ b :=
    (by decide : ∀ i : Fin 4, ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ a ≠ b) i
  exact dia_corner hy l₁ l a ((hm a hai).trans (hm b hbi).symm ▸
    subset_convexHull ℝ _ ⟨b, hab.symm, rfl⟩)

/-- Round 0: every robot but the crashed one turns `Red`. -/
theorem dia_first (i : Fin 4) (hi : i ≠ 0) :
    ((alOut (pos (dia 1 cOff cOff) i) (dia 1 cOff cOff i).2 (seen (dia 1 cOff cOff) i)).2,
      (alOut (pos (dia 1 cOff cOff) i) (dia 1 cOff cOff i).2 (seen (dia 1 cOff cOff) i)).1) =
      dia 1 cRed cRed i := by
  have h0 : (dia 1 cOff cOff i).2 = cOff := by fin_cases i <;> rfl
  rw [dia_out one_pos, cornerStep, ite_eq_left h0]
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl
  · rfl

/-- Every later round: the robot at `(-1,0)` stays `Red`, the side robots halve their distance to
the axis. -/
theorem dia_next {y : ℝ} (hy : 0 < y) {l : Fin 3} (hl : l ≠ cOff) (i : Fin 4) (hi : i ≠ 0) :
    ((alOut (pos (dia y cRed l) i) (dia y cRed l i).2 (seen (dia y cRed l) i)).2,
      (alOut (pos (dia y cRed l) i) (dia y cRed l i).2 (seen (dia y cRed l) i)).1) =
      dia (y / 2) cRed cGreen i := by
  classical
  rw [dia_out hy, dia_seen hy]
  fin_cases i
  · exact absurd rfl hi
  · have h : ((Finset.univ.filter fun j : Fin 4 => j ≠ 1).image (dia y cRed l)) =
        viewLeft y l := by
      rw [show (Finset.univ.filter fun j : Fin 4 => j ≠ 1) = {0, 2, 3} by decide]
      simp [Finset.image_insert, Finset.image_singleton, dia, viewLeft]
    have h2 := corner_left hy hl
    rw [← h] at h2
    exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
  · have h : ((Finset.univ.filter fun j : Fin 4 => j ≠ 2).image (dia y cRed l)) =
        viewSide (-y) l := by
      rw [show (Finset.univ.filter fun j : Fin 4 => j ≠ 2) = {0, 1, 3} by decide]
      simp [Finset.image_insert, Finset.image_singleton, dia, viewSide]
    have h2 := corner_side (y := -y) (neg_ne_zero.2 hy.ne') hl
    rw [← h, neg_div] at h2
    exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
  · have h : ((Finset.univ.filter fun j : Fin 4 => j ≠ 3).image (dia y cRed l)) =
        viewSide y l := by
      rw [show (Finset.univ.filter fun j : Fin 4 => j ≠ 3) = {0, 1, 2} by decide]
      simp [Finset.image_insert, Finset.image_singleton, dia, viewSide]
    have h2 := corner_side hy.ne' hl
    rw [← h] at h2
    exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)

/-- The start of the refuting run. -/
noncomputable def diaInst : PlaneInstance 4 := ⟨pos (dia 1 cOff cOff), 0⟩

theorem dia_injective {y : ℝ} (hy : 0 < y) (l₁ l : Fin 3) :
    Function.Injective (pos (dia y l₁ l)) := by
  intro i j h
  by_contra hij
  exact dia_corner hy l₁ l i (h ▸ subset_convexHull ℝ _ ⟨j, fun h' => hij h'.symm, rfl⟩)

/-- The world of the refuting run. -/
noncomputable def diaWorld : model_crash.World :=
  ⟨⟨4, diaInst⟩, ⟨show 2 ≤ 4 by omega, trivial, dia_injective one_pos _ _⟩⟩

/-- The configurations of the refuting run: robot `0` never acts, the others act in every
round. -/
noncomputable def diaConf : ℕ → EConf
  | 0 => PlaneInstance.initialConf axes_crash alg4 rfl diaInst
  | t + 1 => fun i => if i = 0 then diaConf t i else
      step (PlaneAlgo.system axes_crash alg4) (PlaneAlgo.algorithm axes_crash alg4) Set.univ
        adv4 (diaConf t) i

theorem diaConf_crashed (t : ℕ) (i : Fin 4) (hi : i = 0) : diaConf (t + 1) i = diaConf t i :=
  ite_eq_left hi

theorem diaConf_active (t : ℕ) (i : Fin 4) (hi : i ≠ 0) : diaConf (t + 1) i =
    step (PlaneAlgo.system axes_crash alg4) (PlaneAlgo.algorithm axes_crash alg4) Set.univ
      adv4 (diaConf t) i :=
  ite_eq_right hi

/-- The refuting run. -/
noncomputable def diaRun : PlaneRun axes_crash alg4 where
  conf := diaConf
  sched := fun _ => Set.univ
  adv := fun _ => adv4

/-- The crash witness: robot `0` crashes before the first round. -/
def diaCrash : CrashData diaRun where
  crashed := {0}
  crashAt := fun _ => 0
  correct := fun t i hi => diaConf_active t i hi
  crashes := by
    rintro i rfl
    exact ⟨fun t ht => absurd ht (Nat.not_lt_zero t), fun t _ => rfl⟩

theorem diaConf_zero : cfgOf (diaConf 0) = dia 1 cOff cOff := by
  funext i
  fin_cases i <;> rfl

theorem dia_step {t : ℕ} {y y' : ℝ} {l₁ l l₁' l' : Fin 3} (h : cfgOf (diaConf t) = dia y l₁ l)
    (hs : ∀ i, i ≠ 0 → ((alOut (pos (dia y l₁ l) i) (dia y l₁ l i).2 (seen (dia y l₁ l) i)).2,
      (alOut (pos (dia y l₁ l) i) (dia y l₁ l i).2 (seen (dia y l₁ l) i)).1) = dia y' l₁' l' i) :
    cfgOf (diaConf (t + 1)) = dia y' l₁' l' := by
  funext i
  by_cases hi : i = 0
  · have h1 : cfgOf (diaConf (t + 1)) i = cfgOf (diaConf t) i :=
      congrArg Prod.fst (diaConf_crashed t i hi)
    rw [h1, h, hi]
    rfl
  · have h1 : cfgOf (diaConf (t + 1)) i = ((step (PlaneAlgo.system axes_crash alg4)
        (PlaneAlgo.algorithm axes_crash alg4) Set.univ adv4 (diaConf t)) i).1 :=
      congrArg Prod.fst (diaConf_active t i hi)
    rw [h1, engine_step, h]
    exact hs i hi

/-- **The refuting run in closed form.** -/
theorem diaConf_eq (t : ℕ) : ∃ l, l ≠ cOff ∧ cfgOf (diaConf (t + 1)) = dia ((1 / 2) ^ t) cRed l := by
  induction t with
  | zero =>
      refine ⟨cRed, by decide, ?_⟩
      rw [pow_zero]
      exact dia_step diaConf_zero dia_first
  | succ t ih =>
      obtain ⟨l, hl, h⟩ := ih
      refine ⟨cGreen, by decide, ?_⟩
      have hy : (0 : ℝ) < (1 / 2) ^ t := by positivity
      have h2 := dia_step h (dia_next hy hl)
      rw [h2, pow_succ]
      congr 1
      ring

/-- The run is admitted. -/
theorem diaRun_admitted :
    (parts_crash.readings axes_crash goal_crash).sched _ _ diaRun ∧
      (parts_crash.readings axes_crash goal_crash).frames _ _ diaRun ∧
      (parts_crash.readings axes_crash goal_crash).faults _ _ diaRun := by
  refine ⟨?_, parts_crash.frames_of_one (fun _ _ => Subgroup.one_mem _) (fun _ _ => rfl), ?_⟩
  · show IsSSync (fun _ => (Set.univ : Set (Fin 4)))
    exact IsFSync.isSSync (fun _ => rfl)
  · exact ⟨diaCrash, Set.finite_singleton _, by
      show Set.ncard ({0} : Set (Fin 4)) ≤ 1
      rw [Set.ncard_singleton]⟩

/-- **The printed algorithm, read literally, fails** (Alg. 2 l. 22-37, p. 40): the accepted
transcription `alProgram` does not solve the diamond with one robot crashed before the first round.
The robot at `(-1,0)` has `rmax = rin`, no line of the algorithm moves it, it stays `Red`; so the
two side robots never meet a termination line and move in every round. -/
theorem alProgram_not_solves : ¬ model_crash.Solves ⟨alProgram, alProgram_admissible⟩ diaWorld := by
  intro hS
  have hS' : (Compose.modelOf axes_crash goal_crash
      (parts_crash.readings axes_crash goal_crash)).Solves
      (Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
        (parts_crash.admitsIdle axes_crash goal_crash rfl)
        ⟨alProgram, alProgram_admissible⟩ () 4) diaWorld := hS
  rw [uniformRun_crash ⟨alProgram, alProgram_admissible⟩ (k := 4) diaWorld.2.1] at hS'
  obtain ⟨-, h⟩ := hS'
  have hg := h rfl diaRun rfl diaRun_admitted.1 diaRun_admitted.2.1 diaRun_admitted.2.2
  have hg' : ∀ d : CrashData diaRun, AtMostFaulty
      (MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.crashBudget axes_crash 4) d.crashed →
    ∃ T, mutualVisibilityFrom .terminating (correctRobots d.crashed)
      (fun t => pos (cfgOf (diaConf t))) T := hg
  obtain ⟨T, -, hstop, -⟩ := hg' diaCrash ⟨Set.finite_singleton _, by
    show Set.ncard ({0} : Set (Fin 4)) ≤ 1
    rw [Set.ncard_singleton]⟩
  have h3 : (3 : Fin 4) ∈ correctRobots diaCrash.crashed := by
    simp [correctRobots, diaCrash]
  have e1 : pos (cfgOf (diaConf (T + 1))) 3 = pos (cfgOf (diaConf T)) 3 :=
    hstop 3 h3 (T + 1) (Nat.le_succ T)
  have e2 : pos (cfgOf (diaConf (T + 2))) 3 = pos (cfgOf (diaConf T)) 3 :=
    hstop 3 h3 (T + 2) (by omega)
  obtain ⟨l, -, c1⟩ := diaConf_eq T
  obtain ⟨l', -, c2⟩ := diaConf_eq (T + 1)
  rw [← e1, c1, c2] at e2
  have e3 : ((1 : ℝ) / 2) ^ (T + 1) = (1 / 2) ^ T := congrArg (fun p : P => p 1) e2
  rw [pow_succ] at e3
  have : (0 : ℝ) < (1 / 2) ^ T := by positivity
  linarith

/-- The statement of hub task #2994 (`Solves.al_solves`) is false for `alProgram`. -/
theorem al_solves_false : ¬ ∀ w : model_crash.World, 3 ≤ model_crash.team w →
    model_crash.Solves ⟨alProgram, alProgram_admissible⟩ w := fun h =>
  alProgram_not_solves (h diaWorld (show 3 ≤ 4 by omega))

end Refutation

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
