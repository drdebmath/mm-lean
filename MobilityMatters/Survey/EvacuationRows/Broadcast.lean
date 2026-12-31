module

public import MobilityMatters.Survey.EvacuationRows.BroadcastCore
public import MobilityMatters.Survey.EvacuationRows.Split

@[expose] public section

/-!
# Wireless broadcast imports

This entry point provides the generic broadcast and the boundary split lemmas
used by existing evacuation proofs. Proofs that use only the generic broadcast
can import `BroadcastCore`.
-/
