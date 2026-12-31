module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.FetchTwoWireless
public import MobilityMatters.Survey.EvacuationRows.FetchModel

@[expose] public section

/-!
# The rows of the variant `fetch_two_wireless` of the family `evacuation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.evacuation

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

/-- `obligation_Georgiou2019SearchFetch_fetch_two_wireless_0` at the reviewed model `MobilityMatters.Survey.EvacuationRows.Fetch.wirelessModel`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  Two hidden points, the treasure and the exit, at a known arc distance ([Georgiou2019SearchFetch] §1.1, pp. 2-3). -/
def obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model : Prop :=
  obligation_Georgiou2019SearchFetch_fetch_two_wireless_0 (M := MobilityMatters.Survey.EvacuationRows.Fetch.wirelessModel) (hassumptions := MobilityMatters.Survey.EvacuationRows.Fetch.wirelessModel_assumptions)
    (arc := MobilityMatters.Assemble.Search.Fetch.fetchArc)

theorem obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model_iff : obligation_Georgiou2019SearchFetch_fetch_two_wireless_0_at_model ↔
    obligation_Georgiou2019SearchFetch_fetch_two_wireless_0 (M := MobilityMatters.Survey.EvacuationRows.Fetch.wirelessModel) (hassumptions := MobilityMatters.Survey.EvacuationRows.Fetch.wirelessModel_assumptions)
    (arc := MobilityMatters.Assemble.Search.Fetch.fetchArc) :=
  Iff.rfl

end Claims.evacuation
