/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/communication/wireless
  wireless: instant communication at any distance
Problem: Evacuation, catalogued setting `disk-two-wireless`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--communication--wireless.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.Wireless

-- Step 2. The assumption: its whole definition.
#print Search.Wireless

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_communication_wireless.assumption
#eval Representatives.rep_search_in_geometric_domains_communication_wireless.problem
#eval Representatives.rep_search_in_geometric_domains_communication_wireless.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.FaceToFace.senderReceiver
#print axioms Search.SenderReceiver.wireless
