/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/initial/rooted
  rooted (all agents on one node)
Problem: Perpetual exploration with a gray hole, catalogued setting `ring-whiteboards`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--initial--rooted.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.Rooted

-- Step 2. The assumption: its whole definition.
#print Graphs.Rooted

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_initial_rooted.assumption
#eval Representatives.rep_mobile_agents_on_graphs_initial_rooted.problem
#eval Representatives.rep_mobile_agents_on_graphs_initial_rooted.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.not_rooted_and_dispersed
