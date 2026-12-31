module

public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Survey.EvacuationDiskSector.Geometry
public import MobilityMatters.Survey.EvacuationDiskSector.Motion
public import MobilityMatters.Survey.Evacuation.Models.DiskManyF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskManyF2f

@[expose] public section

/-!
The sector protocol in the unchanged generated many-robot face-to-face model.
For each positive team size, one strategy is fixed before choosing the world.
The primary bound is real-valued. The repaired generated source obligation
preserves this entire positive-team numerical family, not just feasibility.
No lower bound or optimality is asserted.
-/
namespace MobilityMatters.Survey.EvacuationDisk.Sector.Assembled

open Classical
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The original generated model, with no additional world restriction. -/
noncomputable abbrev nativeModel : Model := Models.model_disk_many_f2f

/-- A fixed team follows the sector paths, independently of its coins. -/
noncomputable def nativePlan (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => path (OneExit.ofSearch w) i t
  T := bound k
  reports := fun w i t =>
    if path (OneExit.ofSearch w) i t = w.hidden then some w.hidden else none

/-- The discoverer and the meeting are both in the FIRST world. Exit-dependent
motion can differ only after that actual discovery and centre rendezvous. -/
theorem native_comm (k : ℕ) (hk : 0 < k) (w w' : SearchInstance)
    (hexit : (OneExit.ofSearch w).exit.pos = w.hidden) :
    CommOk .f2f (nativePlan k) w w' := by
  intro _ r i s hdiff
  change path (OneExit.ofSearch w) i s ≠
    path (OneExit.ofSearch w') i s at hdiff
  have hs : meetingTime k < s := by
    by_contra h
    have hle : s ≤ meetingTime k := le_of_not_gt h
    rw [path_eq_baseline (OneExit.ofSearch w) i hle,
      path_eq_baseline (OneExit.ofSearch w') i hle] at hdiff
    exact hdiff rfl
  obtain ⟨j, τ, hτ0, hτscan, hpos⟩ := path_discovery hk (OneExit.ofSearch w)
  have hτmeeting : τ ≤ meetingTime k :=
    hτscan.trans (le_of_lt (scanEnd_lt_meetingTime k))
  have hfound : Found (nativePlan k) w j (meetingTime k) := by
    refine ⟨τ, hτ0, hτmeeting, ?_⟩
    change path (OneExit.ofSearch w) j τ = w.hidden
    exact hpos.trans hexit
  refine ⟨j, meetingTime k, meetingTime_nonneg hk, le_of_lt hs,
    Or.inl ⟨?_, hfound⟩⟩
  change FaceToFace (fun j t => path (OneExit.ofSearch w) j t)
    j i (meetingTime k) s
  refine Or.inr ⟨meetingTime k, le_rfl, le_of_lt hs, ?_⟩
  exact (path_meetingTime hk (OneExit.ofSearch w) j).trans
    (path_meetingTime hk (OneExit.ofSearch w) i).symm

/-- All original well-formed instances, including every positive world team. -/
theorem native_world_semantics :
    nativeModel.World =
      {w : SearchInstance // Compose.WellFormed Models.parts_disk_many_f2f w} := rfl

/-- The many-robot axes require positivity, not a fixed world team. -/
theorem world_team_positive (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) : 0 < w.k := by
  have hteam : 1 ≤ w.k := hw.1
  exact Nat.succ_le_iff.mp hteam

/-- The actual native exit set is the singleton of the hidden point. -/
theorem exit_set (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) :
    w.exits = {w.hidden} := by
  have hcard : w.exits.card = 1 := hw.2.1
  have hd : Models.parts_disk_many_f2f.domain.ok w := hw.2.2.1
  have hmem : w.hidden ∈ w.exits := hd.2.2.2
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he] at hmem
  have heq : w.hidden = e := Finset.mem_singleton.mp hmem
  simpa only [heq] using he

/-- Native robots start at the centre. -/
theorem start_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) : w.start = 0 := by
  have hd : Models.parts_disk_many_f2f.domain.ok w := hw.2.2.1
  exact hd.2.2.1

/-- The native domain is exactly the unit disk. -/
theorem domain_eq (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) : w.domain = unitDisk := by
  have hd : Models.parts_disk_many_f2f.domain.ok w := hw.2.2.1
  exact hd.2.1

/-- Domain well-formedness selects the actual boundary exit, not the fallback. -/
theorem actual_exit (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) :
    (OneExit.ofSearch w).exit.pos = w.hidden := by
  have hd : Models.parts_disk_many_f2f.domain.ok w := hw.2.2.1
  have hb : w.hidden ∈ Metric.sphere 0 1 := hd.1
  simp only [OneExit.ofSearch, dite_eq_left hb]

/-- All eight native admissibility clauses, on ALL original legal worlds.
Only the algorithm's team is fixed; no equality with the world team is assumed. -/
theorem native_admissible (k : ℕ) (hk : 0 < k) :
    Compose.Admissible Models.parts_disk_many_f2f (nativePlan k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ k
    exact Nat.succ_le_iff.mpr hk
  · intro w hw r i
    change path (OneExit.ofSearch w) i 0 = w.start
    exact (path_zero hk (OneExit.ofSearch w) i).trans (start_eq w hw).symm
  · intro w _
    change EqualSpeeds (fun i t => path (OneExit.ofSearch w) i t)
    intro i
    exact path_speedBounded hk (OneExit.ofSearch w) i
  · intro w hw r i t ht
    rw [domain_eq w hw]
    exact path_mem_unitDisk hk (OneExit.ofSearch w) i ht
  · intro w w' hw _
    exact native_comm k hk w w' (actual_exit w hw)
  · intro w _
    change NoFaults (fun i t => path (OneExit.ofSearch w) i t)
      w.hidden ((nativePlan k).reports w)
    intro i
    exact reports_reliable (γ := fun i t => path (OneExit.ofSearch w) i t)
      (fun _ _ => rfl) i
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-- One admissible algorithm, chosen before the adversary chooses a world. -/
noncomputable def solver (k : ℕ) (hk : 0 < k) : nativeModel.Algo :=
  ⟨nativePlan k, native_admissible k hk⟩

/-- The solver's resource measure is its fixed team size. -/
theorem solver_agents (k : ℕ) (hk : 0 < k) :
    nativeModel.agents (solver k hk) = k := rfl

/-- Admission remains exactly the original team-equality condition. -/
theorem solver_admits_iff (k : ℕ) (hk : 0 < k) (w : nativeModel.World) :
    nativeModel.admits (solver k hk) w ↔ w.1.k = k := Iff.rfl

/-- On a disk the default movement axis adds nothing to the absolute-time task. -/
theorem native_solves_iff (a : nativeModel.Algo) (w : nativeModel.World) :
    nativeModel.Solves a w ↔
      ∀ i : Fin a.1.k, i.val ∉ w.1.faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ a.1.T ∧
          ∃ e ∈ w.1.exits, a.1.γ w.1 a.1.coins i t = e := Iff.rfl

/-- Every trajectory permanently reaches the actual native exit, for all coins
and all original legal worlds, even when their team differs from `k`. -/
theorem native_permanent (k : ℕ) (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w)
    (r : Fin k → ℝ) (i : Fin k) (t : ℝ) (ht : bound k ≤ t) :
    (nativePlan k).γ w r i t = w.hidden := by
  change path (OneExit.ofSearch w) i t = w.hidden
  exact (path_permanent (OneExit.ofSearch w) i ht).trans (actual_exit w hw)

/-- The original task uses an actual exit and the absolute real deadline. -/
theorem native_taskWithin (k : ℕ) (hk : 0 < k) (w : SearchInstance)
    (hw : Compose.WellFormed Models.parts_disk_many_f2f w) :
    Models.parts_disk_many_f2f.goal.within Models.parts_disk_many_f2f.algorithm (nativePlan k) w := by
  intro i _
  refine ⟨bound k, bound_nonneg hk, le_rfl, w.hidden, ?_, ?_⟩
  · rw [exit_set w hw]
    exact Finset.mem_singleton_self _
  · exact native_permanent k w hw (nativePlan k).coins i (bound k) le_rfl

/-- Stronger than the framework requires: success on every original world. -/
theorem solver_solves (k : ℕ) (hk : 0 < k) (w : nativeModel.World) :
    nativeModel.Solves (solver k hk) w := by
  change Models.parts_disk_many_f2f.goal.within Models.parts_disk_many_f2f.algorithm (nativePlan k) w.1
  exact native_taskWithin k hk w.1 w.2

/-- Unlike the timed task, the goal also asks for team equality. Obtain that
only from the original admission hypothesis. -/
theorem solver_goal (k : ℕ) (hk : 0 < k) (w : nativeModel.World)
    (hadmit : nativeModel.admits (solver k hk) w) :
    nativeModel.goal (solver k hk) w := by
  change (nativePlan k).k = w.1.k ∧ EvacuationAll (nativePlan k) w.1
  refine ⟨((solver_admits_iff k hk w).mp hadmit).symm, ?_⟩
  intro i hi
  obtain ⟨t, ht0, _, e, he, hpos⟩ := native_taskWithin k hk w.1 w.2 i hi
  exact ⟨t, ht0, e, he, hpos⟩

/-- The native cost is the expectation of a constant real deadline, not a ceil. -/
theorem solver_cost (k : ℕ) (hk : 0 < k) (w : nativeModel.World) :
    nativeModel.cost (solver k hk) w = bound k := by
  change (nativePlan k).dist.expect (fun _ => (nativePlan k).T) = bound k
  exact SearchDistribution.expect_const _ (bound k)

/-- An arbitrary fixed boundary exit, used only to witness nonvacuity. -/
noncomputable def defaultExit : OneExit :=
  ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩

/-- There is an original native world of every positive team size, constructed
from its own domain and team meanings, without a second variant's well-formedness lemma. -/
noncomputable def exampleWorld (k : ℕ) (hk : 0 < k) : nativeModel.World := by
  refine ⟨{ SearchInstance.ofDisk defaultExit with k := k }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · change 1 ≤ k
    exact Nat.succ_le_iff.mpr hk
  · change MobilityMatters.Problems.OneExit ({defaultExit.exit.pos} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨defaultExit.exit.onBoundary, rfl, rfl, by simp [SearchInstance.ofDisk]⟩
  · exact hk
  · exact hk
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-- PRIMARY upper bound: for every positive team, fix one solver BEFORE
quantifying over worlds. The exact real expression is preserved. -/
theorem all_teams_upper (k : ℕ) (hk : 0 < k) :
    RClaim Models.model_disk_many_f2f (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost (3 + 2 * Real.pi / (k : ℝ))) := by
  refine ⟨solver k hk, ?_, trivial, trivial, ?_,
    ⟨exampleWorld k hk, (solver_admits_iff k hk _).mpr rfl⟩, ?_⟩
  · intro _
    exact solver_agents k hk
  · intro w
    change nativeModel.cost (solver k hk) w ≤ 3 + 2 * Real.pi / (k : ℝ)
    rw [solver_cost k hk w]
    exact le_rfl
  · intro w _
    exact solver_solves k hk w

/-- The repaired generated row is precisely the full numerical family.
No finite-only feasibility shortcut or single-team specialization is used. -/
theorem source_upper :
    Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_many_f2f_0
      Models.model_disk_many_f2f Models.model_disk_many_f2f_assumptions := by
  exact all_teams_upper

/-- Uniformity with the original admission relation and universal timed success. -/
theorem uniform_solver (k : ℕ) (hk : 0 < k) :
    ∃ a : nativeModel.Algo,
      nativeModel.agents a = k ∧
      (∀ w : nativeModel.World, nativeModel.admits a w ↔ w.1.k = k) ∧
      (∀ w : nativeModel.World, nativeModel.Solves a w) ∧
      ∀ w : nativeModel.World, nativeModel.admits a w → nativeModel.goal a w :=
  ⟨solver k hk, solver_agents k hk, solver_admits_iff k hk,
    solver_solves k hk, solver_goal k hk⟩

/-- Each fixed solver genuinely admits a legal world of its own team size. -/
theorem nonvacuous (k : ℕ) (hk : 0 < k) :
    ∃ w : nativeModel.World,
      w.1.k = k ∧ nativeModel.admits (solver k hk) w ∧
        nativeModel.Solves (solver k hk) w ∧ nativeModel.goal (solver k hk) w := by
  have hadmit : nativeModel.admits (solver k hk) (exampleWorld k hk) := by
    change k = k
    rfl
  exact ⟨exampleWorld k hk, rfl, hadmit, solver_solves k hk (exampleWorld k hk),
    solver_goal k hk (exampleWorld k hk) hadmit⟩

#print axioms native_admissible
#print axioms native_comm
#print axioms native_permanent
#print axioms all_teams_upper
#print axioms source_upper
#print axioms uniform_solver
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationDisk.Sector.Assembled
