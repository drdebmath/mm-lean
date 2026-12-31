/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: rendezvous/start/delay
  arbitrary delay between the two starts
Problem: Rendezvous, catalogued setting `labelled`

Run it from the Lean folder with:
  lake env lean Examples/rendezvous--start--delay.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Delay

-- Step 2. The assumption: its whole definition.
#print Problems.Delay

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Meet

-- Step 4. The problem: its whole specification.
#print Specs.Meet

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_rendezvous_start_delay.assumption
#eval Representatives.rep_rendezvous_start_delay.problem
#eval Representatives.rep_rendezvous_start_delay.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.simultaneous_iff_delay_zero
