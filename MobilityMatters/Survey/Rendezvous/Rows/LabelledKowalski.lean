module

public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled
public import MobilityMatters.Theorems.UniversalExploration
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalskiSchedule
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalskiMeet
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalskiEngine

@[expose] public section

/-! Hub task #907 subtask: the row `obligation_Kowalski2008Meet_labelled_1` at the variant's model `model_labelled`.

Hub task #2136 assembles four pieces (subtasks #2138–#2141) over the shared definitions of
`Theorems/UniversalExploration/Definitions.lean`:

* `KowalskiUXS.exists_uxs`: universal exploration sequences of length `C (N + 1)^6`
  ([Aleliunas1979Random]);
* `KowalskiSchedule.scheduleFacts`: the phase/segment/half schedule of the solo program `kStep`;
* `KowalskiMeet.solo_meet_poly`: the solo runs meet within
  `c ((log₂ λ + 1)^3 + n^15 (log₂ n)^12) + c` own rounds of each agent, whatever the delay
  (a large delay: the earlier agent explores while the later one is dormant, #310 M1; a small
  delay: a segment where the label codes differ, one agent walks inside the other's wait);
* `KowalskiEngine.claim_of_solo`: the engine bridge to the row at `model_labelled`.

The algorithm is not the source's: it is a variant built on an existential polynomial exploration
sequence, meeting the stated bound `O(log³ λ + n^15 log^12 n)` from the later wake-up.
Qualifier: restricted: a dormant agent can be met.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalski

theorem obligation_Kowalski2008Meet_labelled_1 :
    Claims.rendezvous.obligation_Kowalski2008Meet_labelled_1_at_model := by
  obtain ⟨U, C, hU⟩ := KowalskiUXS.exists_uxs
  obtain ⟨c, hc⟩ := KowalskiMeet.solo_meet_poly U C hU (KowalskiSchedule.scheduleFacts U)
  exact KowalskiEngine.claim_of_solo U c hc

end MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalski
