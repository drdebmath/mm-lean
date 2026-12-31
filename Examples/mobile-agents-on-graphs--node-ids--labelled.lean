/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/node-ids/labelled
  labelled nodes (an agent can recognise a node it has visited)
Problem: Collaborative exploration, catalogued setting `tree-global`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--node-ids--labelled.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.LabelledNodes

-- Step 2. The assumption: its whole definition.
#print Graphs.LabelledNodes

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_node_ids_labelled.assumption
#eval Representatives.rep_mobile_agents_on_graphs_node_ids_labelled.problem
#eval Representatives.rep_mobile_agents_on_graphs_node_ids_labelled.setting
