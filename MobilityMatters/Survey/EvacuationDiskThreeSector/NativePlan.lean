module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.Bridge
public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-! Native strategy for the concrete sector protocol. Correctness and full-world
admissibility are proved in `Assembled.lean`, without changing the generated model. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.Evacuation

noncomputable def nativePlan : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => path (OneExit.ofSearch w) i t
  T := bound
  reports := fun w i t =>
    if path (OneExit.ofSearch w) i t = w.hidden then some w.hidden else none

end MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled
