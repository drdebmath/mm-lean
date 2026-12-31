/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/initial/arbitrary
  arbitrary (agents on any \ell \le k nodes)
Problem: Gathering by oblivious robots on graphs, catalogued setting `ring-rr`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--initial--arbitrary.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.ArbitraryStart

-- Step 2. The assumption: its whole definition.
#print Graphs.ArbitraryStart

-- Step 3. The problem: the name and type of its specification.
#check @Specs.IsMST

-- Step 4. The problem: its whole specification.
#print Specs.IsMST

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_initial_arbitrary.assumption
#eval Representatives.rep_mobile_agents_on_graphs_initial_arbitrary.problem
#eval Representatives.rep_mobile_agents_on_graphs_initial_arbitrary.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.not_rooted_and_dispersed
