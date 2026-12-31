/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/algorithm/deterministic
  deterministic
Problem: Exploration by oblivious robots, catalogued setting `ring`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--algorithm--deterministic.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Randomness

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Randomness

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_algorithm_deterministic.assumption
#eval Representatives.rep_mobile_agents_on_graphs_algorithm_deterministic.problem
#eval Representatives.rep_mobile_agents_on_graphs_algorithm_deterministic.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.DeterministicStep.toRandomized
