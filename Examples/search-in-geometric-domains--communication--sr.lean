/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/communication/sr
  asymmetric: senders and receivers
Problem: Evacuation, catalogued setting `disk-two-sr`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--communication--sr.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.SenderReceiver

-- Step 2. The assumption: its whole definition.
#print Search.SenderReceiver

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_communication_sr.assumption
#eval Representatives.rep_search_in_geometric_domains_communication_sr.problem
#eval Representatives.rep_search_in_geometric_domains_communication_sr.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.FaceToFace.senderReceiver
#print axioms Search.SenderReceiver.wireless
