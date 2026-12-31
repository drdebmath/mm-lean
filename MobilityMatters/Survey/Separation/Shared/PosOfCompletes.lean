module

public import MobilityMatters.Survey.Separation.Async.Program

@[expose] public section

/-!
# A completed cycle ends at the phase target (shared helper)

Hub task 7051 (cleanup).  One proof, formerly copied in `Async/Columns.lean`, `Async/ThreeClean.lean`,
`Async/ThreeOneColour.lean` and `Async/ThreeSmall.lean`: if robot `i` completes its cycle at time `t`,
it was moving to some point `y` and stands at `y` at time `t + 1`.  Each file keeps its own statement
`posAt (t + 1) i = aimAt r t i` as a thin application, since each has its own `aimAt`.

| source | Lean name | status |
|---|---|---|
| helper, no survey claim | `Async.pos_of_completes_moving` | PROVED |
-/

namespace MobilityMatters.Survey.Separation.Async

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

/-- For every program `π`: a robot that completes its cycle at time `t` was moving to some `y`, and is at `y` at `t + 1`. -/
theorem pos_of_completes_moving {δ : ℝ} {w : SepWorld} {π : ColouredProgram PlaneMultiplicity.none.level}
    {r : SepERun (axesAt δ) π w.1 w.junk}
    {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) :
    ∃ y, (r.state t).phase i = .moving y ∧ r.posAt (t + 1) i = y := by
  obtain ⟨he, y, hy⟩ := hi
  refine ⟨y, hy, ?_⟩
  show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = y
  rw [he]
  exact EState.pos_arrive _ _ _ hy

end MobilityMatters.Survey.Separation.Async
