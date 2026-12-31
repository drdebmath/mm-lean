module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Survey.EvacuationDiskThreeSector.NativePlan
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeF2f

@[expose] public section

/-!
# Native facts for the three-robot sector plan

These facts use every well-formed instance of the existing generated model.
Only the communication condition is left as an explicit hypothesis; no
restriction to embedded worlds or two-robot well-formedness is used.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled

open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.Evacuation

/-- Every native instance has three robots. -/
theorem team_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) : w.k = 3 :=
  hw.1

/-- The actual exit set is the singleton containing the actual hidden point. -/
theorem exit_set (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) :
    w.exits = {w.hidden} := by
  classical
  have hcard : w.exits.card = 1 := hw.2.1
  have hmem : w.hidden ∈ w.exits := hw.2.2.1.2.2.2
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he] at hmem
  have heq : w.hidden = e := Finset.mem_singleton.mp hmem
  simpa only [heq] using he

/-- The native start is the centre of the disk. -/
theorem start_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) : w.start = 0 :=
  hw.2.2.1.2.2.1

/-- The native domain is the unit disk. -/
theorem domain_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) :
    w.domain = MobilityMatters.Search.unitDisk :=
  hw.2.2.1.2.1

/-- On every legal native world, `ofSearch` selects the actual hidden exit. -/
theorem actual_exit (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) :
    (OneExit.ofSearch w).exit.pos = w.hidden := by
  have hb : w.hidden ∈ Metric.sphere 0 1 := hw.2.2.1.1
  simp only [OneExit.ofSearch, dite_eq_left hb]

/-- The concrete paths start at the actual native start, for every coin choice. -/
theorem native_origin (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    nativePlan.γ w r i 0 = w.start := by
  change path (OneExit.ofSearch w) i 0 = w.start
  exact (path_physical.1 (OneExit.ofSearch w) i).trans (start_eq w hw).symm

/-- Unit speed is supplied by the concrete sector trajectory proof. -/
theorem native_speed (w : SearchInstance) :
    Models.parts_disk_three_f2f.speeds.ok nativePlan w := by
  change MobilityMatters.Search.EqualSpeeds (fun i t => path (OneExit.ofSearch w) i t)
  exact path_physical.2.1 (OneExit.ofSearch w)

/-- The concrete paths remain in the actual native domain at physical times. -/
theorem native_containment (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w)
    (r : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    nativePlan.γ w r i t ∈ w.domain := by
  rw [domain_eq w hw]
  exact path_physical.2.2.1 (OneExit.ofSearch w) i t ht

/-- The plan reports the actual hidden point exactly when it passes over it. -/
theorem native_reports_reliable (w : SearchInstance) :
    Models.parts_disk_three_f2f.faults.ok nativePlan w := by
  change MobilityMatters.Search.NoFaults
    (fun i t => path (OneExit.ofSearch w) i t) w.hidden (nativePlan.reports w)
  intro i
  exact reports_reliable (γ := fun i t => path (OneExit.ofSearch w) i t)
    (fun _ _ => rfl) i

/-- All native admissibility clauses, conditional only on native communication.
In particular, physicality and reliable reports are proved, not assumed. -/
theorem admissible_of_communication
    (hcomm : ∀ w w', Compose.WellFormed Models.parts_disk_three_f2f w →
      Compose.WellFormed Models.parts_disk_three_f2f w' → CommOk .f2f nativePlan w w') :
    Compose.Admissible Models.parts_disk_three_f2f nativePlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (3 : ℕ) = 3
    rfl
  · intro w hw r i
    exact native_origin w hw r i
  · intro w _
    exact native_speed w
  · intro w hw r i t ht
    exact native_containment w hw r i t ht
  · exact hcomm
  · intro w _
    exact native_reports_reliable w
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-- Every robot reaches the actual native exit at the common deadline. -/
theorem native_all_at_bound (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    nativePlan.γ w r i bound = w.hidden := by
  change path (OneExit.ofSearch w) i bound = w.hidden
  exact (path_bound (OneExit.ofSearch w) i).trans (actual_exit w hw)

/-- The original absolute-time task holds on every well-formed native instance.
This is a task proof, not an unconditional admissibility or source claim. -/
theorem nativeSolves (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_three_f2f w) :
    Models.parts_disk_three_f2f.goal.within Models.parts_disk_three_f2f.algorithm nativePlan w := by
  intro i _
  refine ⟨bound, bound_nonneg, le_rfl, w.hidden, ?_, ?_⟩
  · rw [exit_set w hw]
    exact Finset.mem_singleton_self _
  · exact native_all_at_bound w hw nativePlan.coins i

/-- Any admissible packaging of this plan has the exact declared real cost.
No claim of optimality or unconditional communication is made. -/
theorem native_cost (ha : Compose.Admissible Models.parts_disk_three_f2f nativePlan)
    (w : Models.model_disk_three_f2f.World) :
    Models.model_disk_three_f2f.cost ⟨nativePlan, ha⟩ w = bound := by
  change nativePlan.dist.expect (fun _ => nativePlan.T) = bound
  exact SearchDistribution.expect_const _ bound

end MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled
