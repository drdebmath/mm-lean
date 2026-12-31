/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/faults/strong-byzantine
  up to f strong Byzantine agents (arbitrary behaviour, can fake identifiers)
Problem: Gathering in graphs, catalogued setting `byzantine`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--faults--strong-byzantine.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.StrongByzantine

-- Step 2. The assumption: its whole definition.
#print Graphs.StrongByzantine

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersInGraph

-- Step 4. The problem: its whole specification.
#print Specs.GathersInGraph

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_faults_strong_byzantine.assumption
#eval Representatives.rep_mobile_agents_on_graphs_faults_strong_byzantine.problem
#eval Representatives.rep_mobile_agents_on_graphs_faults_strong_byzantine.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.NoFaults.crash
#print axioms Graphs.CrashFaults.weakByzantine
#print axioms Graphs.WeakByzantine.strongByzantine
