module

public import MobilityMatters.Assemble.Search.DiskPrograms
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Bridge
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoWireless

@[expose] public section

/-!
# The two-wireless-robot upper bound in the generated disk model

The algorithm below belongs to the existing generated model, without changing
its worlds, admissibility, movement condition, target, or absolute time measure.
Correctness is proved for every well-formed native `SearchInstance`, not just
for instances in the image of `SearchInstance.ofDisk`.

Exactness concerns the declared real cost of this successful strategy. No
lower bound or assertion that every exit attains that cost is made here.
-/

namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless.Assembled

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The generated axes agree with the reference axes of the disk variant. -/
theorem generated_axes_eq : Models.axes_disk_two_wireless = diskTwoWirelessAxes := rfl

/-- The native world type is the FULL well-formed subtype, with no restriction
on the otherwise unused fields of an instance. -/
theorem native_world_semantics :
    Models.model_disk_two_wireless.World =
      {w : SearchInstance // Compose.WellFormed Models.parts_disk_two_wireless w} := rfl

/-- On a disk, `oneWay` adds no movement filter. The generated solver predicate
uses actual exits and the strategy's absolute real deadline. -/
theorem native_solves_iff (A : Models.model_disk_two_wireless.Algo)
    (w : Models.model_disk_two_wireless.World) :
    Models.model_disk_two_wireless.Solves A w ↔
      ∀ i : Fin A.val.k, i.val ∉ w.val.faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ w.val.exits, A.val.γ w.val A.val.coins i t = e := Iff.rfl

/-- Admission is the native team equality, not a condition on the hidden exit
or any of the unused instance fields. -/
theorem native_admits_iff (A : Models.model_disk_two_wireless.Algo)
    (w : Models.model_disk_two_wireless.World) :
    Models.model_disk_two_wireless.admits A w ↔ w.val.k = A.val.k := Iff.rfl

/-- `ofDisk` preserves the concrete trajectories and supplies reliable reports,
unit speed, disk containment, deterministic behaviour and wireless causality. -/
noncomputable def solver : Models.model_disk_two_wireless.Algo := by
  refine ⟨SearchStrategy.ofDisk strategy, ?_⟩
  change Compose.Admissible Models.parts_disk_two_wireless (SearchStrategy.ofDisk strategy)
  exact ofDisk_admissible strategy

/-- The algorithm actually has two robots. -/
theorem solver_agents : Models.model_disk_two_wireless.agents solver = 2 := rfl

/-- Every native world has the algorithm's team and is admitted. -/
theorem solver_admits (w : Models.model_disk_two_wireless.World) :
    Models.model_disk_two_wireless.admits solver w := by
  change w.val.k = 2
  exact w.property.1

/-- Well-formedness makes `ofSearch` select the actual hidden point, rather
than its fallback, and makes the actual exit set precisely its singleton. -/
theorem native_exit_facts (w : Models.model_disk_two_wireless.World) :
    w.val.exits = {w.val.hidden} ∧
      (OneExit.ofSearch w.val).exit.pos = w.val.hidden := by
  have hw : Compose.WellFormed Models.parts_disk_two_wireless w.val := w.property
  have hf := wellFormed_disk_facts hw
  refine ⟨hf.1, ?_⟩
  rw [hf.2.2.2]

/-- Every robot is at the actual hidden exit at the exact absolute deadline,
for every well-formed native instance and every choice of coins. -/
theorem native_all_at_bound (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_two_wireless w) (r : Fin 2 → ℝ) (i : Fin 2) :
    (SearchStrategy.ofDisk strategy).γ w r i bound = w.hidden := by
  change path (OneExit.ofSearch w) i bound = w.hidden
  calc
    path (OneExit.ofSearch w) i bound = (OneExit.ofSearch w).exit.pos :=
      path_all_at_bound (OneExit.ofSearch w) i
    _ = w.hidden := by rw [(wellFormed_disk_facts hw).2.2.2]

/-- The actual deterministic evacuation task, with its original absolute time
bound, holds on ALL well-formed native worlds, not merely embedded worlds. -/
theorem native_taskWithin (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_two_wireless w) :
    Models.parts_disk_two_wireless.goal.within Models.parts_disk_two_wireless.algorithm (SearchStrategy.ofDisk strategy) w := by
  intro i _
  refine ⟨bound, le_of_lt bound_pos, le_rfl, w.hidden, ?_, ?_⟩
  · rw [(wellFormed_disk_facts hw).1]
    exact Finset.mem_singleton_self _
  · exact native_all_at_bound w hw (SearchStrategy.ofDisk strategy).coins i

/-- Universal native correctness. No embedding hypothesis or extra world filter
is needed, even though the framework only asks about admitted pairs. -/
theorem solver_solves (w : Models.model_disk_two_wireless.World) :
    Models.model_disk_two_wireless.Solves solver w := by
  change Models.parts_disk_two_wireless.goal.within Models.parts_disk_two_wireless.algorithm
    (SearchStrategy.ofDisk strategy) w.val
  exact native_taskWithin w.val w.property

/-- The generated real resource measure is an expectation of the constant
strategy deadline, hence exactly the source constant, not its natural ceiling. -/
theorem solver_cost (w : Models.model_disk_two_wireless.World) :
    Models.model_disk_two_wireless.cost solver w = bound := by
  change (SearchStrategy.ofDisk strategy).dist.expect
    (fun _ => (SearchStrategy.ofDisk strategy).T) = bound
  exact SearchDistribution.expect_const _ bound

/-- A concrete native legal world, independently of universal correctness. -/
noncomputable def exampleWorld : Models.model_disk_two_wireless.World :=
  ⟨SearchInstance.ofDisk ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩,
    ofDisk_wellFormed _⟩

/-- Successful exact declared real cost in the unchanged generated model. -/
theorem upper_real_exact :
    RClaim Models.model_disk_two_wireless Bound.finite Bound.finite Bound.finite
      (RBound.exact bound) := by
  refine ⟨solver, trivial, trivial, trivial, ?_, ⟨exampleWorld, solver_admits exampleWorld⟩, ?_⟩
  · intro w
    exact solver_cost w
  · intro w _
    exact solver_solves w

/-- The existing generated survey upper-bound obligation itself. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_two_wireless_0
      Models.model_disk_two_wireless Models.model_disk_two_wireless_assumptions := by
  refine ⟨solver, trivial, trivial, trivial, ?_, ⟨exampleWorld, solver_admits exampleWorld⟩, ?_⟩
  · intro w
    change Models.model_disk_two_wireless.cost solver w ≤
      1 + 2 * Real.pi / 3 + Real.sqrt 3
    rw [solver_cost w]
    exact le_rfl
  · intro w _
    exact solver_solves w

/-- The same two-robot solver admits and solves every native world. -/
theorem uniform_solver :
    ∃ A : Models.model_disk_two_wireless.Algo,
      Models.model_disk_two_wireless.agents A = 2 ∧
      ∀ w : Models.model_disk_two_wireless.World,
        Models.model_disk_two_wireless.admits A w ∧
          Models.model_disk_two_wireless.Solves A w :=
  ⟨solver, solver_agents, fun w => ⟨solver_admits w, solver_solves w⟩⟩

/-- The upper bound is witnessed by a genuinely admitted legal instance. -/
theorem nonvacuous :
    ∃ w : Models.model_disk_two_wireless.World,
      Models.model_disk_two_wireless.admits solver w ∧
        Models.model_disk_two_wireless.Solves solver w :=
  ⟨exampleWorld, solver_admits exampleWorld, solver_solves exampleWorld⟩

#print axioms solver
#print axioms native_all_at_bound
#print axioms native_taskWithin
#print axioms solver_solves
#print axioms solver_cost
#print axioms source_upper
#print axioms uniform_solver
#print axioms nonvacuous
end MobilityMatters.Survey.EvacuationDisk.TwoWireless.Assembled
