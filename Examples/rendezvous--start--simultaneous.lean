/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: rendezvous/start/simultaneous
  simultaneous start
Problem: Rendezvous, catalogued setting `labelled-infinite-trees-simultaneous`

Run it from the Lean folder with:
  lake env lean Examples/rendezvous--start--simultaneous.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Simultaneous

-- Step 2. The assumption: its whole definition.
#print Problems.Simultaneous

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Meet

-- Step 4. The problem: its whole specification.
#print Specs.Meet

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_rendezvous_start_simultaneous.assumption
#eval Representatives.rep_rendezvous_start_simultaneous.problem
#eval Representatives.rep_rendezvous_start_simultaneous.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.simultaneous_iff_delay_zero
