module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Clocked
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Sight
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase1Code
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase1First
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase1Second

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): Phase1

Stub. Phase 1 ([Sharma2016Complete] FSYNC rounds 1.1-1.4, pp. 334-338, eligible area pp. 331-332, Lemmas 1-5): no robot left in the interior of the convex hull.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Sharma2016Complete, §3.2, pp. 334–338, interior depletion at round endpoints | `phase1_exists` | PROVED (two-round construction) |

A two-colour program establishes the same boundary condition in two synchronous
rounds, uniformly over team sizes and arbitrary per-round similarity frames.
The first round reveals the shifted corners. The second places the other robots
at distinct points on directed hull edges using affine coordinates and a fixed
real-coordinate injection. Correctness concerns round endpoints.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

theorem phase1_exists : ∃ A : ClockedAlgo, A.Correct Spread OnBoundary := by
  obtain ⟨E⟩ := p1_code_exists
  refine ⟨p1Algo E, ?_⟩
  intro k r _ h
  exact p1_second_round E r (p1_first_round E r h)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
