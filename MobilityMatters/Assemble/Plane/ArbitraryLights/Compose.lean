module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ArbitraryLights.Core

@[expose] public section

/-! # Arbitrary-light plane models composed from assumption meanings.
The type layer carries initial colours, while every constraint and measure is read from the parts.
The old engine remains only in the independent equality checks and transfer proofs.
Limit (L1): `composeT` has closed per-variant equalities with the legacy builder only
(`ArbitraryLights/SplitCheck.lean`); no general equality for every parts record and goal is proved. -/

namespace MobilityMatters.Assemble.PlaneArbitraryLights.Compose

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane

/-- Runs admitted from an arbitrary-light instance. -/
def Admitted (axes : PlaneAxes) (R : Compose.Readings axes) {k : ℕ} (prog : PlaneProgram axes k)
    (w : LightWorld) (h : w.base.1 = k) (e : PlaneRun axes (prog.at w.base.2.pattern)) : Prop :=
  e.conf 0 = initialConf axes (prog.at w.base.2.pattern) w h ∧
    R.sched _ _ e ∧ R.frames _ _ e ∧ R.faults _ _ e

/-- A uniform epoch bound over the runs from this light assignment. -/
def TimeBound (axes : PlaneAxes) (R : Compose.Readings axes) {k : ℕ} (prog : PlaneProgram axes k)
    (w : LightWorld) (h : w.base.1 = k) (m : ℕ) : Prop :=
  ∀ e : PlaneRun axes (prog.at w.base.2.pattern),
    Admitted axes R prog w h e →
      ∀ T, EpochsBetween e.sched m 0 T →
        R.goalFrom _ _ e w.base.2.pattern T

/-- The event runs admitted from an arbitrary-light instance (the `async` scheduler, 11 Nov
2026): the start is the instance's positions and colours, every robot waiting. -/
def EventAdmitted (axes : PlaneAxes) (X : Compose.Parts) {k : ℕ} (prog : PlaneProgram axes k) (w : LightWorld)
    (h : w.base.1 = k) (r : PlaneEventRun axes (prog.at w.base.2.pattern))
    (d : PlaneEventCrash r) : Prop :=
  X.eventAdmitted axes (initialConf axes (prog.at w.base.2.pattern) w h) r d

/-- A uniform epoch bound over the event runs from this light assignment. -/
def EventTimeBound (axes : PlaneAxes) (X : Compose.Parts) {k : ℕ} (prog : PlaneProgram axes k)
    (w : LightWorld) (h : w.base.1 = k) (m : ℕ) : Prop :=
  ∀ (r : PlaneEventRun axes (prog.at w.base.2.pattern)) (d : PlaneEventCrash r),
    EventAdmitted axes X prog w h r d → ∀ T, r.EpochsOn d.crashedᶜ m 0 T →
      X.goal.holdsEvFrom X.faults r.posAt d.crashed d.crashAt w.base.2.pattern T

/-- The arbitrary-light model keeps one uniform program for every admitted team.  Under the
`async` scheduler its runs are the event runs (`Assemble/PlaneEventModel.lean`). -/
noncomputable def composeT (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts) : Model := by
  classical
  let R := X.readings axes goal
  exact {
  assumptions := axesToAssumptions axes goal
  World := {w : LightWorld // (X.readings axes goal).wellFormed w.base}
  Algo := {u : PlaneUniformProgram axes // ∀ k, TeamOk goal.team k → R.admissible k (u.run k)}
  goal u w := if R.events then
      ∃ (r : PlaneEventRun axes ((u.1.run w.1.base.1).at w.1.base.2.pattern))
        (d : PlaneEventCrash r), EventAdmitted axes X (u.1.run w.1.base.1) w.1 rfl r d ∧
        X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.1.base.2.pattern
    else ∃ e : PlaneRun axes ((u.1.run w.1.base.1).at w.1.base.2.pattern),
      Admitted axes R (u.1.run w.1.base.1) w.1 rfl e ∧ R.goalRun _ _ e w.1.base.2.pattern
  Solves u w := if R.events then
      ∀ (r : PlaneEventRun axes ((u.1.run w.1.base.1).at w.1.base.2.pattern))
        (d : PlaneEventCrash r), EventAdmitted axes X (u.1.run w.1.base.1) w.1 rfl r d →
        X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.1.base.2.pattern
    else ∀ e : PlaneRun axes ((u.1.run w.1.base.1).at w.1.base.2.pattern),
      Admitted axes R (u.1.run w.1.base.1) w.1 rfl e → R.goalRun _ _ e w.1.base.2.pattern
  team w := w.1.base.1
  size w := (Finset.univ.image w.1.base.2.start).card
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time u w := if R.events then
      (if h : ∃ m, EventTimeBound axes X (u.1.run w.1.base.1) w.1 rfl m then Nat.find h else 0)
    else if h : ∃ m, TimeBound axes R (u.1.run w.1.base.1) w.1 rfl m then
      Nat.find h else 0
  timeBounded u w := if R.events then
      ∃ m, EventTimeBound axes X (u.1.run w.1.base.1) w.1 rfl m
    else ∃ m, TimeBound axes R (u.1.run w.1.base.1) w.1 rfl m
  teamAt _ w := w.1.base.1
  coloursAt u _ := R.colours u.1.c }


end MobilityMatters.Assemble.PlaneArbitraryLights.Compose
