module

public import MobilityMatters.Formalization.Claims.SegmentSearch.TwoDiskEvacuation
public import MobilityMatters.Assemble.SegmentSearch.DiskEvacuation

@[expose] public section

/-! GENERATED FILE, by `scripts/formalize.py --family segment-search`. -/

namespace Claims.segment_search

open MobilityMatters.Assemble.SegmentSearch

/-- The row at the evacuation model `modelEvac` (hub task 351). -/
def obligation_Kranakis2026Disk_two_disk_evacuation_0_at_model : Prop := obligation_Kranakis2026Disk_two_disk_evacuation_0 (modelEvac assumptions_two_disk_evacuation) rfl

theorem obligation_Kranakis2026Disk_two_disk_evacuation_0_at_model_iff : obligation_Kranakis2026Disk_two_disk_evacuation_0_at_model ↔ obligation_Kranakis2026Disk_two_disk_evacuation_0 (modelEvac assumptions_two_disk_evacuation) rfl := Iff.rfl

/-- The row at the evacuation model `modelEvac` (hub task 351). -/
def obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_at_model : Prop := obligation_lb_Kranakis2026Segment_two_disk_evacuation_0 (modelEvac assumptions_two_disk_evacuation) rfl

theorem obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_at_model_iff : obligation_lb_Kranakis2026Segment_two_disk_evacuation_0_at_model ↔ obligation_lb_Kranakis2026Segment_two_disk_evacuation_0 (modelEvac assumptions_two_disk_evacuation) rfl := Iff.rfl

end Claims.segment_search
