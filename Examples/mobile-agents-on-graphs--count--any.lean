/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/count/any
  any number of agents, possibly k > n
Problem: Dispersion, catalogued setting `more-agents`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--count--any.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.AnyCount

-- Step 2. The assumption: its whole definition.
#print Graphs.AnyCount

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_count_any.assumption
#eval Representatives.rep_mobile_agents_on_graphs_count_any.problem
#eval Representatives.rep_mobile_agents_on_graphs_count_any.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.AtMostNodes.anyCount
