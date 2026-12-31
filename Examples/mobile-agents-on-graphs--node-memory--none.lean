/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/node-memory/none
  no whiteboards
Problem: Dispersion, catalogued setting `base`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--node-memory--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.NoWhiteboard

-- Step 2. The assumption: its whole definition.
#print Graphs.NoWhiteboard

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_node_memory_none.assumption
#eval Representatives.rep_mobile_agents_on_graphs_node_memory_none.problem
#eval Representatives.rep_mobile_agents_on_graphs_node_memory_none.setting
