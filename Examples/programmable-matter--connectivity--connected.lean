/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/connectivity/connected
  the system must stay connected
Problem: Coating, catalogued setting `universal`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--connectivity--connected.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Connectivity.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Connectivity.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Coats

-- Step 4. The problem: its whole specification.
#print Specs.Coats

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_connectivity_connected.assumption
#eval Representatives.rep_programmable_matter_connectivity_connected.problem
#eval Representatives.rep_programmable_matter_connectivity_connected.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Matter.StaysConnected.connectedAtEnds
