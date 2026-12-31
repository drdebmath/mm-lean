/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/communication/global
  global (any agent can read any other agent's state)
Problem: Collaborative exploration, catalogued setting `tree-global`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--communication--global.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.globalReadable

-- Step 2. The assumption: its whole definition.
#print Graphs.globalReadable

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_communication_global.assumption
#eval Representatives.rep_mobile_agents_on_graphs_communication_global.problem
#eval Representatives.rep_mobile_agents_on_graphs_communication_global.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.localReadable_eq_hop_zero
#print axioms Graphs.hopReadable_mono
#print axioms Graphs.hopReadable_eq_global
#print axioms Graphs.silentView_eq_card_local
