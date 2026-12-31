module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.NativeFacts
public import MobilityMatters.Survey.EvacuationDiskThreeSector.NativeCommunication
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeF2f

@[expose] public section

/-!
# The concrete sector protocol solves the unchanged generated model

This is a full-world export of the same three-robot upper bound, not an
additional source claim. Actual first-world discovery and the common centre
rendezvous discharge the native, asymmetric face-to-face information condition.
No correctness/admissibility hypothesis or restriction to embedded worlds remains.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The native world type is the entire original well-formed subtype. -/
theorem native_world_semantics :
    Models.model_disk_three_f2f.World =
      {w : SearchInstance // Compose.WellFormed Models.parts_disk_three_f2f w} := rfl

/-- The original task uses actual exits and the absolute strategy deadline.
On a disk, the default `oneWay` setting adds no extra movement condition. -/
theorem native_solves_iff (a : Models.model_disk_three_f2f.Algo)
    (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.Solves a w ↔
      ∀ i : Fin a.val.k, i.val ∉ w.val.faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ a.val.T ∧
          ∃ e ∈ w.val.exits, a.val.γ w.val a.val.coins i t = e := Iff.rfl

/-- Unconditional admissibility for all original well-formed native instances. -/
theorem native_admissible :
    Compose.Admissible Models.parts_disk_three_f2f nativePlan :=
  admissible_of_communication fun w w' hw _ => native_commOk w w' (actual_exit w hw)

/-- One strategy selected before the adversary chooses its world. -/
noncomputable def solver : Models.model_disk_three_f2f.Algo :=
  ⟨nativePlan, native_admissible⟩

/-- Every native instance is admitted: its team and this algorithm's team are three. -/
theorem solver_admitted (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.admits solver w := by
  change w.1.k = 3
  exact team_eq w.1 w.2

/-- All robots remain at the actual native exit after the absolute deadline. -/
theorem native_permanent (w : Models.model_disk_three_f2f.World)
    (r : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (ht : bound ≤ t) :
    nativePlan.γ w.1 r i t = w.1.hidden := by
  exact (path_permanent (OneExit.ofSearch w.1) i ht).trans (actual_exit w.1 w.2)

/-- Correctness is universal over native worlds, not only canonical embeddings. -/
theorem solver_solves (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.Solves solver w := by
  change Models.parts_disk_three_f2f.goal.within Models.parts_disk_three_f2f.algorithm nativePlan w.1
  exact nativeSolves w.1 w.2

/-- The untimed goal and the team-equality condition also hold. -/
theorem solver_goal (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.goal solver w := by
  change nativePlan.k = w.1.k ∧ EvacuationAll nativePlan w.1
  refine ⟨(team_eq w.1 w.2).symm, ?_⟩
  intro i hi
  obtain ⟨t, ht0, _, e, he, hpos⟩ := nativeSolves w.1 w.2 i hi
  exact ⟨t, ht0, e, he, hpos⟩

/-- The generated real-valued measure preserves the exact declared bound. -/
theorem solver_cost (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.cost solver w = bound :=
  native_cost native_admissible w

/-- A concrete admitted native instance, independently of universal correctness. -/
noncomputable def exampleWorld : Models.model_disk_three_f2f.World := by
  let e : OneExit := ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩
  refine ⟨{ SearchInstance.ofDisk e with k := 3 }, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · change MobilityMatters.Problems.OneExit ({e.exit.pos} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨e.exit.onBoundary, rfl, rfl, by simp [SearchInstance.ofDisk]⟩
  · change (0 : ℕ) < 3
    omega
  · change (0 : ℕ) < 3
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-- The original source upper obligation, now over the actual generated model. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_f2f_0
      Models.model_disk_three_f2f Models.model_disk_three_f2f_assumptions := by
  refine ⟨solver, trivial, trivial, trivial, ?_, ⟨exampleWorld, solver_admitted exampleWorld⟩, ?_⟩
  · intro w
    change Models.model_disk_three_f2f.cost solver w ≤ 3 + 2 * Real.pi / 3
    rw [solver_cost w]
    exact le_rfl
  · intro w _
    exact solver_solves w

/-- Explicit uniformity: one fixed algorithm and all original native worlds. -/
theorem uniform_solver :
    ∃ a : Models.model_disk_three_f2f.Algo,
      Models.model_disk_three_f2f.agents a = 3 ∧
      ∀ w : Models.model_disk_three_f2f.World,
        Models.model_disk_three_f2f.admits a w ∧
        Models.model_disk_three_f2f.Solves a w ∧
        Models.model_disk_three_f2f.goal a w :=
  ⟨solver, rfl, fun w => ⟨solver_admitted w, solver_solves w, solver_goal w⟩⟩

/-- Nonvacuity without changing the native instance universe. -/
theorem nonvacuous :
    ∃ (a : Models.model_disk_three_f2f.Algo) (w : Models.model_disk_three_f2f.World),
      Models.model_disk_three_f2f.admits a w ∧
      Models.model_disk_three_f2f.Solves a w ∧ Models.model_disk_three_f2f.goal a w :=
  ⟨solver, exampleWorld, solver_admitted exampleWorld, solver_solves exampleWorld,
    solver_goal exampleWorld⟩

#print axioms native_admissible
#print axioms native_permanent
#print axioms solver_solves
#print axioms solver_goal
#print axioms solver_cost
#print axioms source_upper
#print axioms uniform_solver
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled
