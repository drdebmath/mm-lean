/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/dynamics/temporal
  time-varying graph, only temporally connected
Problem: Exploration of dynamic graphs by teams, catalogued setting `temporal`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--dynamics--temporal.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.TemporallyConnected

-- Step 2. The assumption: its whole definition.
#print Graphs.TemporallyConnected

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_temporal.assumption
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_temporal.problem
#eval Representatives.rep_mobile_agents_on_graphs_dynamics_temporal.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.Dynamics.monotone
