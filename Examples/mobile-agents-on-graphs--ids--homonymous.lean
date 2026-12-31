/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/ids/homonymous
  homonymous: agents carry labels, but several may share a label
Problem: Gathering in graphs, catalogued setting `homonymous`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--ids--homonymous.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.Homonymous

-- Step 2. The assumption: its whole definition.
#print Graphs.Homonymous

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersInGraph

-- Step 4. The problem: its whole specification.
#print Specs.GathersInGraph

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_ids_homonymous.assumption
#eval Representatives.rep_mobile_agents_on_graphs_ids_homonymous.problem
#eval Representatives.rep_mobile_agents_on_graphs_ids_homonymous.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.Ids.solvable_mono
