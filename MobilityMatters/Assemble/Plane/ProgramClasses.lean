module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# Program classes of the plane: square-confined and hull-confined moves (task #45, step 2a)

NOT GENERATED. Two lower bounds of the survey hold only for a **class of programs**; the class is
stated as a predicate on the team-free programs of a variant, and the class model is the variant's
composed model restricted to it with `Model.onPrograms` (coordinator approval of task #45, D3: the
`Algo` of the sibling model is a subtype; no `Model` field and no `admits` restriction).

* `SquareMove X axes goal s u` ([Poudel2021TimeOptimal] p.4: "a robot moves to any position inside
  or on the square area", the axis-aligned `2 × 2` square centred on the robot, viewing range
  `√10`): in every admitted **event run** (the runs of the `async` variants) on every well-formed
  instance, the target a robot computes lies in the axis-aligned square of half-side `s` around the
  position of its *Look*, in global coordinates. Axis-aligned in the global frame is the same as
  in the robots' frames for the frames `compass` (translations and scales) and `one-axis` (common
  North; the square is symmetric under the East flip). The class reads the runs, not the program's
  local output, because the unit of the robots' frames is not fixed (`PlaneUnit.variable`).
* `HullConfined prog` ([Castenow2022Unifying] Theorem 4, p.23:9: "`target_i^P(t) ∈ hull_i^t`", the
  convex hull of the robots `r_i` sees, itself included, p.23:6): the destination the *Compute*
  returns lies in the convex hull of the robot's own position and of the positions it sees, in its
  own local coordinates. A similarity maps convex hulls to convex hulls, so this is the paper's
  global condition.

`squareModel` and `hullModel` are the class models. The generated models are not changed.
-/

namespace MobilityMatters.Assemble.Plane.ProgramClasses

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The points of a view at the multiplicity level `d`. -/
def viewPoints : (d : Multiplicity) → Multiplicity.View d P → Set P
  | .none, s => (s : Set P)
  | .weak, s => Prod.fst '' (s : Set (P × Occupancy))
  | .strong, f => (f.support : Set P)

/-- The robot's own position in its view (local coordinates). -/
def viewOwn {d : Multiplicity} {c n : ℕ} : (a : Common.LightAccess) → planeView d a c n → P
  | .none => fun v => (show View d from v).own
  | .own => fun v => (show LightView d (Fin c) n from v).own
  | .others => fun v => (show LightView d (Fin c) n from v).own
  | .both => fun v => (show LightView d (Fin c) n from v).own

/-- The positions the robot sees in its view (local coordinates). -/
def viewSeen {d : Multiplicity} {c n : ℕ} : (a : Common.LightAccess) → planeView d a c n → Set P
  | .none => fun v => viewPoints d (show View d from v).seen
  | .own => fun v => viewPoints d (show LightView d (Fin c) n from v).seen
  | .others => fun v => viewPoints d (show LightView d (Fin c) n from v).seen
  | .both => fun v => viewPoints d (show LightView d (Fin c) n from v).seen

/-- The **local convex hull** of a view: the convex hull of the robot's own position and of the
positions it sees (`hull_i^t` of [Castenow2022Unifying], p.23:6). -/
def localHull {axes : PlaneAxes} {c n : ℕ}
    (v : planeView axes.multiplicity.level axes.memory.access c n) : Set P :=
  convexHull ℝ (insert (viewOwn axes.memory.access v) (viewSeen axes.memory.access v))

/-- **Hull-confined programs** ([Castenow2022Unifying] Theorem 4, p.23:9): the destination is in
the local convex hull of the view, for every view and every pattern input. -/
def HullConfined {axes : PlaneAxes} {k : ℕ} (prog : PlaneProgram axes k) : Prop :=
  ∀ (F : Multiset P) (v : planeView axes.multiplicity.level axes.memory.access prog.c k),
    (prog.compute F v).2.2 ∈ localHull v

/-- `q` lies in the axis-aligned square of half-side `s` centred at `p`. -/
def InSquare (s : ℝ) (p q : P) : Prop := |q 0 - p 0| ≤ s ∧ |q 1 - p 1| ≤ s

/-- **Square-confined programs** ([Poudel2021TimeOptimal] p.4): in every event run admitted by the
parts `X` on a well-formed instance, the target of every *Compute* (the phase `moving y` it opens)
lies in the axis-aligned square of half-side `s` around the robot's position at its *Look*. -/
def SquareMove (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal) (s : ℝ)
    (u : PlaneUniformProgram axes) : Prop :=
  ∀ w : PlaneWorld, (X.readings axes goal).wellFormed w →
    ∀ (r : PlaneEventRun axes ((u.run w.1).at w.2.pattern)) (d : PlaneEventCrash r),
      X.eventAdmitted axes
        (PlaneInstance.initialConf axes ((u.run w.1).at w.2.pattern) rfl w.2) r d →
      ∀ (t : ℕ) (i : Fin w.1) a cf y,
        (r.state t).phase i = .looked a cf → r.ev t = .compute i →
        (r.state (t + 1)).phase i = .moving y →
        InSquare s (show P from (cf i).1) (show P from y)

/-- The **square-confined model**: the composed model of the parts, restricted to the
square-confined programs. -/
def squareModel (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts)
    (h : X.memory.access = axes.memory.access) (s : ℝ) : Model :=
  (Compose.composeT axes goal X h).onPrograms
    (fun u : Compose.UniformAlgo (X.readings axes goal) goal => SquareMove X axes goal s u.1)

/-- The **hull-confined model**: the composed model of the parts, restricted to the
hull-confined programs. -/
def hullModel (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts)
    (h : X.memory.access = axes.memory.access) : Model :=
  (Compose.composeT axes goal X h).onPrograms
    (fun u : Compose.UniformAlgo (X.readings axes goal) goal => HullConfined u.1)

end

end MobilityMatters.Assemble.Plane.ProgramClasses
