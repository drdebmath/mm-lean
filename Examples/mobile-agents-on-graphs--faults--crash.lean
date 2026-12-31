/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/faults/crash
  up to f agents may crash (stop forever)
Problem: Dispersion, catalogued setting `crash`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--faults--crash.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Graphs.CrashFaults

-- Step 2. The assumption: its whole definition.
#print Graphs.CrashFaults

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_faults_crash.assumption
#eval Representatives.rep_mobile_agents_on_graphs_faults_crash.problem
#eval Representatives.rep_mobile_agents_on_graphs_faults_crash.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.NoFaults.crash
#print axioms Graphs.CrashFaults.weakByzantine
#print axioms Graphs.WeakByzantine.strongByzantine
