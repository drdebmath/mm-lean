module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskPriorityOne
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityOneSearch1

@[expose] public section

/-!
# The rows of `evacuation/disk_priority_one` over the generated model (hub task 428)

The three rows of the variant "Disk, priority evacuation, queen and one servant", stated over
`model_disk_priority_one` with the reading of the accepted audit (hub task 221, commit
`dd87946e`; contract O1-O3 and the coordinator's rulings of 19 Nov 2026).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2018GodSaveQueen] Theorem 3.1 (arXiv 1804.06011; survey Thm 8), Algorithm `SEARCH1(α, β)`, time at most `4.81854` | `obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0` | PROVED (by `Search1.search1_upper`, file of subtask 521, from the real inequalities of subtask 520; both files sorry-free, axioms standard) |
| [Georgiou2025WeightedDisk] (the same algorithm; survey "best") | `obligation_Georgiou2025WeightedDisk_disk_priority_one_1` | PROVED (the same theorem; the row is definitionally the previous one) |
| [Georgiou2025WeightedDisk] Theorem 1, lower bound `4.56798` (LP relaxation over 9-gon instances, computer-assisted) | `obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0` | NOT FORMALISED (STATED ONLY; hub task 522, cancelled by the coordinator's ruling of 21 Nov 2026: [GW25] Thm 1 is computer-assisted, a 9-gon LP over all visiting orders; no theorem here) |

The figures in this table are the sources' figures; the generated row constants round the safe way (the upper bound `4.81854` is rounded up to `4.81855` (`RBound.atMost`), the lower bound `4.56798` is rounded down to `4.56797` (`RNeeds`)).

The upper rows use subtask 520 (`DiskPriorityOneCost`) and subtask 521
(`DiskPriorityOneSearch1`); both subtasks were accepted on 21 Nov 2026 (commit `cdc47892`).

**Declared deviations of the audit the proofs rely on** (hub task 221):
* N1: the model reads `speeds := .distinct`; with goal `queen` the disk's speed range forces
  every speed to `1` (`MobilityMatters/Assemble/Search/Assumptions/Family/Domain/Disk.lean`,
  the `speedRange` clause at lines 26-27: its `else` branch `∀ i, v i = 1` applies because
  goal `queen` has `everyRobot := false` (`Family/Evacuation/Goal/Queen.lean`, line 29)),
  the source's unit speeds.
* N2 does not apply to these rows: the upper rows only need the queen to receive (the engine
  lets every robot receive, which admits more algorithms, so an upper bound is implied), and
  [Georgiou2025WeightedDisk] is wireless with every agent informed (ruling item 2).
* The queen's index is shape (engine finding EF1), known to the strategy, as in the sources.
No other deviation is used.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

/-- [Czyzowicz2018GodSaveQueen] Theorem 3.1: the queen evacuates within `4.81855`. -/
theorem obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0 :
    Claims.evacuation.obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0
      model_disk_priority_one model_disk_priority_one_assumptions :=
  Search1.search1_upper

/-- [Georgiou2025WeightedDisk] (the algorithm of [Czyzowicz2018GodSaveQueen]): the same bound. -/
theorem obligation_Georgiou2025WeightedDisk_disk_priority_one_1 :
    Claims.evacuation.obligation_Georgiou2025WeightedDisk_disk_priority_one_1
      model_disk_priority_one model_disk_priority_one_assumptions :=
  Search1.search1_upper

end MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne
