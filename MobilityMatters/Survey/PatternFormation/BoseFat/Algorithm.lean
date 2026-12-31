module

public import MobilityMatters.Assemble.Plane.FatEventAbs
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoSight
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoUniqueStep
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoUniqueProgress
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairStep
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairProgress
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwo
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoStageTwo

@[expose] public section

/-!
# Pattern formation by opaque fat robots with lights: [Bose2020Fat] Algorithm 1 and Thm 1

Subtask of hub task 935.  [Bose2020Fat] (arXiv 1910.02706) Thm 1 p.4, sufficiency half: for
`n ≥ 3` opaque unit discs with lights (all off at start), agreement on the direction and
orientation of one axis and on the unit of length, one deterministic algorithm with 10 colours
forms every pattern of `n` distinct points from every start that is not symmetric about a line
parallel to the agreed axis through no robot centre (`¬ MirrorPairedStart`), under every fair
ASYNC non-rigid execution, without collisions, and stops.

Stated over the fat event abstraction `Assemble/Plane/FatEventAbs` (`FatFormsOn`, boundary-point
sight `SeesFatBoundary`, non-rigid moves `δ = 1` in the global unit, frames re-chosen at every
*Look* with the agreed axis North and scale 1, contact rule `touchAllowed`).  The program is
uniform in the team and reads the pattern given with the instance.

The program is our own **repaired** program (`Two.programTwo`, `BoseFat/ProtocolTwo`), not the
printed one: the statements of the first split (hub tasks 3011 to 3015) were false for the old rule.

| Source | Lean name | Status |
| --- | --- | --- |
| the ten obligations of `BoseFat/ProtocolTwo` | `obligationsTwo` | PROVED (hub tasks 6926 to 6930) |
| Bose2020Fat Thm 1 p.4, sufficiency | `exists_fat_program` | PROVED, repaired program (Phase 2: 6931, Stage 2: 6932) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.FatEventAbs

/-- The ten obligations of the repaired program hold. -/
theorem obligationsTwo : Two.Obligations where
  someLeft := Two.seesSomeLeft
  nearRight := Two.seesNearRight
  uniqueStep := Two.uniqueStep
  uniqueClears h := Two.uniqueClears h (Two.uniqueStep h)
  uniqueTurns h := Two.uniqueTurns h (Two.uniqueStep h)
  uniqueClimbs h := Two.uniqueClimbs h (Two.uniqueStep h)
  uniqueStops h := Two.uniqueStops h (Two.uniqueStep h)
  pairStep := Two.pairStep
  pairLights h k := Two.pairLights h k (Two.pairStep h k)
  pairAdvances h k := Two.pairAdvances h k (Two.pairStep h k)

/-- **[Bose2020Fat] Thm 1, sufficiency, on the abstraction**, for the repaired program: a uniform
program of the fat variant with at most 10 colours forms the pattern, collision free, from every
admitted start that is not mirror-paired. -/
theorem exists_fat_program : ∃ u : PlaneUniformProgram Models.axes_fat_lights,
    u.c ≤ 10 ∧ FatFormsOn (fun w => ¬ Symmetry.MirrorPairedStart w.2) u :=
  Two.exists_fat_programTwo_of obligationsTwo Two.phaseTwoTwo Two.stageTwoTwo

end MobilityMatters.Survey.PatternFormation.BoseFat
