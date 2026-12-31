module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisRule
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTop
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimb

@[expose] public section

/-!
# `GatheringObstructed` solves every admitted instance of `crash_one_axis_opaque`

Hub task #1164 (part of #772), subtask C: the correctness of the program `bhagatProg`
([Bhagat2016Faulttolerant] §4.3: Observation 2, Lemmas 5-7, Theorem 3) over the generated event
model (ASYNC events, PE3; opaque points; one-axis frames; non-rigid `δ = 1`; up to `k - 1`
crashes; every start, PE1).

Assembly (task #1169): `bhagat_solves` unfolds the team-from-instance model to the event branch of
the parts, reads the admitted run (frames, fairness of the correct robots, no termination) and
combines the subtask stubs.

| Source | Lean | Status |
|---|---|---|
| Thm 3 p.60-61 (correct robots gather, every admitted event run) | `bhagat_solves` | PROVED (from subtasks #1193 sight `bdestB_sight`, #1194 `compute_rule`, #1195 `finite_top` (Obs. 2, Lemmas 5-6), #1196 `climb` (Lemma 7, uses #1168 `capture`), all sorry-free; standard axioms) |
| no correct robot (all crashed) | `bhagat_solves` | PROVED (the goal on the empty set of correct robots is trivial) |
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSolves

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem bhagat_solves (w : model_crash_one_axis_opaque.World) :
    model_crash_one_axis_opaque.Solves bhagatAlgo w := by
  change (Compose.modelOf axes_crash_one_axis_opaque goal_crash_one_axis_opaque
      (parts_crash_one_axis_opaque.readings axes_crash_one_axis_opaque
        goal_crash_one_axis_opaque)).Solves
    (Compose.uniformRun axes_crash_one_axis_opaque goal_crash_one_axis_opaque
      (parts_crash_one_axis_opaque.readings axes_crash_one_axis_opaque goal_crash_one_axis_opaque)
      (parts_crash_one_axis_opaque.admitsIdle axes_crash_one_axis_opaque
        goal_crash_one_axis_opaque rfl)
      bhagatAlgo () w.1.1) w
  have hrun : Compose.uniformRun axes_crash_one_axis_opaque goal_crash_one_axis_opaque
      (parts_crash_one_axis_opaque.readings axes_crash_one_axis_opaque goal_crash_one_axis_opaque)
      (parts_crash_one_axis_opaque.admitsIdle axes_crash_one_axis_opaque
        goal_crash_one_axis_opaque rfl) bhagatAlgo () w.1.1 =
      ⟨w.1.1, bhagatAlgo.1.run w.1.1, bhagatAlgo.2 w.1.1 w.2.1⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left w.2.1
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (show (parts_crash_one_axis_opaque.readings axes_crash_one_axis_opaque
    goal_crash_one_axis_opaque).events from ⟨rfl, rfl⟩)]
  intro h r d hadm
  obtain ⟨-, hfr, -, hfair, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  have hfair' : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i :=
    fun i hi => hfair i hi (hnh i)
  have hrule := BhagatCrashOneAxisRule.compute_rule (k := w.1.1) (F := w.1.2.pattern) r hfr
  show Survey.Gathering.CorrectGathers (correctRobots d.crashed) r.posAt
  by_cases hcor : ∃ i, i ∉ d.crashed
  · obtain ⟨T, g, htop⟩ := BhagatCrashOneAxisTop.finite_top r d hrule hfair' hcor
    obtain ⟨T', p, hp⟩ := BhagatCrashOneAxisClimb.climb r d hrule hfair' T g htop
    exact ⟨T', p, fun t ht i hi => hp t ht i (by simpa [correctRobots] using hi)⟩
  · push Not at hcor
    exact ⟨0, 0, fun t _ i hi => absurd (hcor i) (by simpa [correctRobots] using hi)⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSolves
