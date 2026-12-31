/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/ids/anonymous
  anonymous: all agents are identical
Problem: Dispersion, catalogued setting `anonymous-randomized`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--ids--anonymous.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.Anonymous

-- Step 2. The assumption: its whole definition.
#print Graphs.Anonymous

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_ids_anonymous.assumption
#eval Representatives.rep_mobile_agents_on_graphs_ids_anonymous.problem
#eval Representatives.rep_mobile_agents_on_graphs_ids_anonymous.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.Ids.solvable_mono
