/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/connectivity/may-disconnect
  the system may disconnect temporarily
Problem: Leader election in programmable matter, catalogued setting `deterministic-chirality`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--connectivity--may-disconnect.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Connectivity.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Connectivity.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ElectsParticleLeader

-- Step 4. The problem: its whole specification.
#print Specs.ElectsParticleLeader

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_connectivity_may_disconnect.assumption
#eval Representatives.rep_programmable_matter_connectivity_may_disconnect.problem
#eval Representatives.rep_programmable_matter_connectivity_may_disconnect.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Matter.StaysConnected.connectedAtEnds
