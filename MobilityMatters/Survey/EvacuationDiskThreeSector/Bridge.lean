module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.Geometry
public import MobilityMatters.Survey.EvacuationDiskThreeSector.Motion
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeF2f
public import MobilityMatters.Survey.EvacuationDisk.DiskThreeF2f

@[expose] public section

/-!
# Three face-to-face robots evacuate the unit disk by 3 + 2π/3

Algorithm A4 / Theorem 8 of Czyzowicz et al. (2014), specialized to three:
spread to three boundary points, scan one sector each, rendezvous at the centre,
exchange any discovered exit, and move together to it. The discovery and meeting
are actual trajectory witnesses. No target-dependent motion occurs before that
meeting. The theorem uses the hand-written disk model, not the generated
assembler, and asserts an upper bound only, not optimality.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector

open MobilityMatters.Formalization

/-- Before the common meeting time the trajectories are independent of the exit;
afterwards, an actual discovery in each instance has already occurred. -/
theorem path_causal :
    ∀ w w' t, (∀ i, ¬ FoundExit path OneExit.exits w i t) →
      (∀ i, ¬ FoundExit path OneExit.exits w' i t) →
      ∀ i s, s ≤ t → path w i s = path w' i s := by
  intro w w' t hnot _ i s hst
  by_cases ht : t ≤ meetingTime
  · rw [path_eq_baseline w i (hst.trans ht), path_eq_baseline w' i (hst.trans ht)]
  · obtain ⟨j, τ, hτ0, hτscan, hpos⟩ := path_discovery w
    have hτt : τ ≤ t := by linarith [scanEnd_lt_meetingTime]
    exact False.elim (hnot j ⟨τ, hτ0, hτt, w.exit, by simp [OneExit.exits], hpos⟩)

/-- Concrete face-to-face evidence: a robot that visited the exit meets every
other robot at the centre before any exit-dependent movement can differ. -/
theorem path_f2f : FaceToFaceComm path OneExit.exits := by
  intro w w' i s hdiff
  have hs : meetingTime < s := by
    by_contra h
    have hle : s ≤ meetingTime := le_of_not_gt h
    rw [path_eq_baseline w i hle, path_eq_baseline w' i hle] at hdiff
    exact hdiff rfl
  obtain ⟨j, τ, hτ0, hτscan, hpos⟩ := path_discovery w
  refine ⟨w, j, meetingTime, τ, hτ0, ?_, le_of_lt hs, Or.inl rfl, ?_, ?_⟩
  · exact hτscan.trans (le_of_lt scanEnd_lt_meetingTime)
  · exact ⟨τ, hτ0, le_rfl, w.exit, by simp [OneExit.exits], hpos⟩
  · rw [path_meetingTime, path_meetingTime]

/-- Origin, unit speed, disk containment and pre-discovery causality. -/
theorem path_physical : Physical path OneExit.exits (fun _ _ => 1) :=
  ⟨path_zero, path_speedBounded, fun w i _ ht => path_mem_unitDisk w i ht, path_causal⟩

/-- One protocol is chosen before universally quantifying over hidden exits. -/
noncomputable def strategy : F2FStrategy 3 OneExit OneExit.exits where
  γ := path
  T := bound
  physical := path_physical
  comm := path_f2f

/-- Every robot reaches the actual exit by the same deadline and stays there. -/
theorem strategy_goal (w : OneExit) : GoalAll path OneExit.exits bound w := by
  intro i
  exact ⟨bound, bound_nonneg, le_rfl, w.exit, by simp [OneExit.exits], path_bound w i⟩

/-- Exact declared real cost with independently proved success. This is not an
optimality statement or a claim that every instance realizes that cost. -/
theorem upper_real_exact :
    RClaim model_disk_three_f2f Bound.finite Bound.finite Bound.finite (RBound.exact bound) := by
  refine ⟨strategy, trivial, trivial, trivial, ?_,
    ⟨(⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ : OneExit), trivial⟩, ?_⟩
  · intro w
    rfl
  · intro w _
    exact strategy_goal w

/-- The exact survey upper-bound row, with the real constant preserved. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_f2f_0
      model_disk_three_f2f rfl := by
  obtain ⟨A, ha, hc, hb, ht, hsol⟩ := upper_real_exact
  refine ⟨A, ha, hc, hb, ?_, hsol⟩
  intro w
  have heq := ht w
  change model_disk_three_f2f.cost A w = bound at heq
  change model_disk_three_f2f.cost A w ≤ 3 + 2 * Real.pi / 3
  rw [heq]
  exact le_rfl

/-- A single physical face-to-face algorithm solves every admitted exit. -/
theorem uniform_solver :
    ∃ A : model_disk_three_f2f.Algo, ∀ w : model_disk_three_f2f.World,
      model_disk_three_f2f.admits A w ∧ model_disk_three_f2f.Solves A w :=
  ⟨strategy, fun w => ⟨trivial, strategy_goal w⟩⟩

#print axioms path_speedBounded
#print axioms path_physical
#print axioms path_f2f
#print axioms path_all_at_bound
#print axioms path_permanent
#print axioms source_upper
#print axioms uniform_solver
end MobilityMatters.Survey.EvacuationDisk.ThreeSector
