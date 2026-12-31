module

public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.FinishMap
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CompleteVisibility
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.Assembly

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, FSYNC: an O(1)-colour, O(1)-round solver ([Feletti2018Opaque])

Stub of hub task #938 (split).  Status: REDUCED (hub task #1884) to three subtasks: the finishing
map `finish_exists` (#1885, `Solver/FinishMap.lean`), the complete-visibility interface
`cv_exists` (#1886, `Solver/CompleteVisibility.lean`, [Sharma2016Complete]) and the assembly
`assemble` (#1887, `Solver/Assembly.lean`).  Protocol (design notes of #1884): a complete-visibility
phase of `C₀` rounds ending in a convex-independent configuration with every light `d`, then one
round in which every robot moves to its vertex of the regular n-gon given by radial projection on
the smallest enclosing circle and the zero-mean-displacement assignment (this replaces the Cycles
1-5 of [Feletti2018Opaque] sect. 4.1-4.5), then the robots stay.  Every rule reads the current
snapshot and colours only, and is equivariant under all similarities, reflections included, so no
robot's chirality is used across rounds (engine finding D1).

The algorithmic core of [Feletti2018Opaque] (sect. 5 p. 14: "solves UCF for fully synchronous
swarm of opaque robots with lights, by using a constant number of look-compute-move cycles as well
as a constant number of colors"; algorithm sect. 3-4 pp. 321-329) in the uniform model
`model_opaque_lights_fsync`: one team-free program and constants `K` (colours) and `C` (rounds)
such that on every admitted instance with a team of at least three (injective start, every
admitted FSYNC round run, opaque point robots, frames re-chosen at every activation) the program
uses at most `K` colours, its time is bounded and at most `C`, and it meets the goal (a regular
n-gon, one robot per vertex, still from then on); and the program is admitted on some instance
with a team of at least three.  The row
`obligation_Feletti2018Opaque_opaque_lights_fsync_0_at_model` follows from it
(`Rows/OpaqueLightsFsyncRemaining.lean`, task #938).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- **An O(1)-colour, O(1)-round solver** ([Feletti2018Opaque] sect. 3-5): one uniform program,
constants `K` and `C`, the bounds and the goal on every admitted instance with team at least
three, and one such admitted instance. -/
theorem constant_solver_exists :
    ∃ u : model_opaque_lights_fsync.Algo, ∃ K C : ℕ,
      (∀ w : model_opaque_lights_fsync.World, model_opaque_lights_fsync.admits u w →
        3 ≤ model_opaque_lights_fsync.teamAt u w →
          model_opaque_lights_fsync.coloursAt u w ≤ K ∧
          model_opaque_lights_fsync.timeBounded u w ∧
          model_opaque_lights_fsync.time u w ≤ C ∧
          model_opaque_lights_fsync.Solves u w) ∧
      ∃ w : model_opaque_lights_fsync.World, model_opaque_lights_fsync.admits u w ∧
        3 ≤ model_opaque_lights_fsync.teamAt u w :=
  assemble finish_exists cv_exists

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver
