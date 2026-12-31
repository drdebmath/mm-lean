module

public import MobilityMatters.Survey.Gathering.Models.CrashOneAxisOpaque
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSolves
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# [Bhagat2016Faulttolerant] Theorem 3 over the generated model of `crash_one_axis_opaque`

Hub task #1164 (part of #772).  One oblivious program with no colour solves every admitted
instance (every team) of `model_crash_one_axis_opaque`: ASYNC event runs (PE3), one-axis frames,
non-rigid moves, opaque points, unlimited visibility, no multiplicity detection, up to `k - 1`
crashes, every start (PE1).

**The program** is `BhagatCrashOneAxisProgram.bhagatProg`, the paper's `GatheringObstructed`
(§4.2, Algorithms 3-4): a robot that sees a point North goes to the nearer corner of the lowest
occupied line above it; on the northernmost line a lone point stays, an interior point moves
South (`LowerPoint`), a corner goes to the peak over itself and its nearest neighbour on the
line (`ComputeTrianglePeak`; sides of slope `2` instead of the equilateral triangle, for which
Observation 2 holds alike).

| Source | Lean | Status |
|---|---|---|
| Thm 3 p.60-61 (GatheringObstructed gathers, `(n, n-1)` crash faults) | `claim` | PROVED (via subtasks #1167 frame invariance `toGlobal_bdest`, #1169 correctness `bhagat_solves`, which uses #1168 capture; all sorry-free, standard axioms only) |
| 0 colours (oblivious) | `claim`, colour bound | PROVED (the oblivious colour count is `0`) |

The assembly below is complete and every subtask file is sorry-free. Import closure
(`check_closure.py`): 80 files, of which 31 are this task's own split modules
(`BhagatCrashOneAxis*`), 49 without them.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxis

open MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models

theorem claim :
    ClaimT model_crash_one_axis_opaque Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite
      Bound.finite := by
  refine ⟨BhagatCrashOneAxisProgram.bhagatAlgo, 0,
    ⟨⟨⟨⟨2, Assemble.Plane.Compose.spreadInstance 2⟩, by change 2 ≤ 2; omega, trivial, trivial⟩,
      Assemble.Plane.Compose.composeT_admits _ _ _ _, trivial⟩, ?_, trivial, trivial,
      fun w _ => BhagatCrashOneAxisSolves.bhagat_solves w⟩⟩
  intro w _
  exact le_of_eq rfl

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxis
