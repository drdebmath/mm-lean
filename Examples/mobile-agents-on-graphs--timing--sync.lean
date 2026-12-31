/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/timing/sync
  synchronous rounds
Problem: Dispersion, catalogued setting `base`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--timing--sync.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Schedule.AgentSync

-- Step 2. The assumption: its whole definition.
#print Schedule.AgentSync

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_timing_sync.assumption
#eval Representatives.rep_mobile_agents_on_graphs_timing_sync.problem
#eval Representatives.rep_mobile_agents_on_graphs_timing_sync.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Schedule.fsyncAsAsync
#print axioms Schedule.fsyncAsAsync_isEpoch
