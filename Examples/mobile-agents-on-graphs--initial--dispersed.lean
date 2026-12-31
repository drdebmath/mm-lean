/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/initial/dispersed
  dispersed or scattered (one agent per occupied node)
Problem: Broadcast by agents in dynamic graphs, catalogued setting `dynamic`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--initial--dispersed.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.Dispersed

-- Step 2. The assumption: its whole definition.
#print Graphs.Dispersed

-- Step 3. The problem: the name and type of its specification.
#check @Specs.IsMST

-- Step 4. The problem: its whole specification.
#print Specs.IsMST

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_initial_dispersed.assumption
#eval Representatives.rep_mobile_agents_on_graphs_initial_dispersed.problem
#eval Representatives.rep_mobile_agents_on_graphs_initial_dispersed.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.not_rooted_and_dispersed
