module

public import MobilityMatters.Formalization.Bound.UniformCircleFormation.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, FSYNC: the outstanding row (hub task #938)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2018Opaque] sect. 5 p. 14 (no numbered theorem; algorithm sect. 3-4 pp. 321-329): UCF for FSYNC opaque luminous robots in O(1) cycles with O(1) colours | `obligation_Feletti2018Opaque_opaque_lights_fsync_0_discharged` (states `Claims.uniform_circle_formation.obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model`) | PROVED (through the solver core `Solver.constant_solver_exists`, hub task #1884 and its subtasks, all sorry-free; model deviations D1-D3 below) |

The row is `ClaimT model_opaque_lights_fsync (atLeast 3) (bigO 1) finite (bigO 1)`: one team-free
program, a constant number of colours and of rounds, on every admitted instance with a team of at
least three.  It follows from the solver core: the colour constant `K` and the round constant `C`
give the two `O(1)` bounds (`K ≤ K * 1 + K`), and the core's admitted team-three instance is the
inhabitation guard of the claim.  Model deviations recorded by the audit (#322): D1 frames are
re-chosen at every activation (stronger than the paper), D2 collision-freedom is not in the goal,
D3 team at least three.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsyncRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- **[Feletti2018Opaque] sect. 5 p. 14** at the variant's model: O(1) colours and O(1) rounds
for every team of at least three, from the solver core (#1884). -/
theorem obligation_Feletti2018Opaque_opaque_lights_fsync_0_discharged :
    Claims.uniform_circle_formation.obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model := by
  obtain ⟨u, K, C, hsolve, w₀, hw₀, ht₀⟩ :=
    MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.constant_solver_exists
  show ClaimT model_opaque_lights_fsync (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1))
    Bound.finite (Bound.bigO (fun _ => 1))
  refine ⟨u, 0, ⟨⟨w₀, hw₀, ht₀⟩, ⟨K, fun w hw => ?_⟩, trivial, ⟨⟨C, fun w hw => ?_⟩,
    fun w hw => (hsolve w hw.1 hw.2).2.1⟩, fun w hw => (hsolve w hw.1 hw.2).2.2.2⟩⟩
  · have := (hsolve w hw.1 hw.2).1
    show model_opaque_lights_fsync.coloursAt u w ≤ K * 1 + K
    omega
  · have := (hsolve w hw.1 hw.2).2.2.1
    show model_opaque_lights_fsync.time u w ≤ C * 1 + C
    omega

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsyncRemaining
