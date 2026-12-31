module

public import MobilityMatters.Survey.EvacuationRows.DiskFaultFamily

@[expose] public section

/-!
# The lower bound of `disk_search_byzantine` (moved)

Hub task #6420: `search_byzantine_deadline` and
`lb_Georgiou2023OptimalCircle_disk_search_byzantine_0` moved verbatim, namespace unchanged, to
`Survey/Evacuation/Rows/DiskSearchByzantine.lean`, next to the row that uses them. This module does
not import that file, because a family does not import another family; it keeps only the shared
fault family that its importers used.
-/
