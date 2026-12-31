module

public import MobilityMatters.Survey.Gathering.Proofs
public import MobilityMatters.Survey.Gathering.Models.LimitedCompassRigid
public import MobilityMatters.Survey.Gathering.Models.LimitedFsync
public import MobilityMatters.Survey.Gathering.Models.LimitedOneAxis

@[expose] public section

/-! The connected-start gathering models admit two distinct robots at distance one.
These witnesses check that the new start condition does not force an already
completed gathering. -/

namespace MobilityMatters.Survey.Gathering.ConnectedStart

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoRobotNormalised

/-- Two distinct robots at distance one have a connected radius-one graph. -/
theorem inst2_connected : (Scattering.visibilityGraph 1 inst2.start).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  fin_cases j
  · exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨by decide, Or.inl ?_⟩
    change dist (inst2.start 0) (inst2.start 1) ≤ 1
    have hd : dist (0 : P) e1 = 1 := by
      have hz : (0 : P) = !₂[0, 0] := by
        ext i
        fin_cases i <;> simp
      rw [hz, show e1 = !₂[1, 0] from rfl, EuclideanSpace.dist_eq]
      simp
    simpa [inst2] using hd.le

/-- All four repaired variants admit the same non-gathered connected start. -/
theorem connected_distinct_starts :
    parts_limited_compass.WellFormed axes_limited_compass goal_limited_compass ⟨2, inst2⟩ ∧
    parts_limited_compass_rigid.WellFormed axes_limited_compass_rigid
        goal_limited_compass_rigid ⟨2, inst2⟩ ∧
    parts_limited_one_axis.WellFormed axes_limited_one_axis goal_limited_one_axis ⟨2, inst2⟩ ∧
    parts_limited_fsync.WellFormed axes_limited_fsync goal_limited_fsync ⟨2, inst2⟩ ∧
    inst2.start 0 ≠ inst2.start 1 := by
  refine ⟨?_, ?_, ?_, ?_, inst2_ne⟩
  all_goals
    refine ⟨by show 2 ≤ 2; omega, trivial, ?_⟩
    exact inst2_connected

/-- The previously used separated start has no visibility edges. -/
theorem separated_start_disconnected :
    ¬ (Scattering.visibilityGraph 1 (Proofs.startLC 2)).Connected := by
  have heq : Scattering.visibilityGraph 1 (Proofs.startLC 2) = ⊥ := by
    ext i j
    simp only [Scattering.visibilityGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj,
      iff_false, Plane.SeesLimited]
    rintro ⟨hij, h | h⟩
    · exact (not_le_of_gt (Proofs.startLC_dist i j hij)) h
    · exact (not_le_of_gt (Proofs.startLC_dist j i hij.symm)) h
  rw [heq]
  exact SimpleGraph.not_connected_bot

/-- That disconnected start is excluded from each repaired variant. -/
theorem separated_start_rejected :
    ¬ parts_limited_compass.WellFormed axes_limited_compass goal_limited_compass ⟨2,
        ⟨Proofs.startLC 2, 0⟩⟩ ∧
    ¬ parts_limited_compass_rigid.WellFormed axes_limited_compass_rigid goal_limited_compass_rigid
        ⟨2, ⟨Proofs.startLC 2, 0⟩⟩ ∧
    ¬ parts_limited_one_axis.WellFormed axes_limited_one_axis goal_limited_one_axis ⟨2,
        ⟨Proofs.startLC 2, 0⟩⟩ ∧
    ¬ parts_limited_fsync.WellFormed axes_limited_fsync goal_limited_fsync ⟨2,
        ⟨Proofs.startLC 2, 0⟩⟩ := by
  repeat' constructor
  all_goals
    intro h
    exact separated_start_disconnected h.2.2

#print axioms connected_distinct_starts
#print axioms separated_start_rejected

end MobilityMatters.Survey.Gathering.ConnectedStart
