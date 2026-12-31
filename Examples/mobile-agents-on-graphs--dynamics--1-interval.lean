/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/dynamics/1-interval
  dynamic graph, connected in every round (1-interval connected)
Problem: Broadcast by agents in dynamic graphs, catalogued setting `dynamic`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--dynamics--1-interval.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.OneIntervalConnected

-- Step 2. The assumption: its whole definition.
#print Graphs.OneIntervalConnected

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_1_interval.assumption
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_1_interval.problem
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_1_interval.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.Dynamics.monotone
