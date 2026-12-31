module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Survey.EvacuationDiskThreeSector.NativePlan

@[expose] public section

/-! Native face-to-face communication from actual discovery and rendezvous. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled

open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.Evacuation

/-- Exit-dependent motion starts only after the discoverer has met every robot
in the first world. Only that world's exit identity is needed. -/
theorem native_commOk (w wprime : SearchInstance)
    (actual_exit : (OneExit.ofSearch w).exit.pos = w.hidden) :
    CommOk .f2f nativePlan w wprime := by
  intro _ r i s hdiff
  change path (OneExit.ofSearch w) i s ≠
    path (OneExit.ofSearch wprime) i s at hdiff
  have hs : meetingTime < s := by
    by_contra h
    have hle : s ≤ meetingTime := le_of_not_gt h
    rw [path_eq_baseline (OneExit.ofSearch w) i hle,
      path_eq_baseline (OneExit.ofSearch wprime) i hle] at hdiff
    exact hdiff rfl
  obtain ⟨j, τ, hτ0, hτscan, hpos⟩ := path_discovery (OneExit.ofSearch w)
  have hτmeeting : τ ≤ meetingTime :=
    hτscan.trans (le_of_lt scanEnd_lt_meetingTime)
  have nativeFound : Found nativePlan w j meetingTime := by
    refine ⟨τ, hτ0, hτmeeting, ?_⟩
    change path (OneExit.ofSearch w) j τ = w.hidden
    exact hpos.trans actual_exit
  refine ⟨j, meetingTime, meetingTime_nonneg, le_of_lt hs, Or.inl ⟨?_, nativeFound⟩⟩
  change MobilityMatters.Search.FaceToFace
    (fun j t => path (OneExit.ofSearch w) j t) j i meetingTime s
  refine Or.inr ⟨meetingTime, le_rfl, le_of_lt hs, ?_⟩
  change path (OneExit.ofSearch w) j meetingTime = path (OneExit.ofSearch w) i meetingTime
  exact (path_meetingTime (OneExit.ofSearch w) j).trans
    (path_meetingTime (OneExit.ofSearch w) i).symm

end MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled
