/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: gathering/team/any
  any n
Problem: Gathering, catalogued setting `limited-fsync`

Run it from the Lean folder with:
  lake env lean Examples/gathering--team--any.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.GatherAny

-- Step 2. The assumption: its whole definition.
#print Problems.GatherAny

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersPlane

-- Step 4. The problem: its whole specification.
#print Specs.GathersPlane

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_gathering_team_any.assumption
#eval Representatives.rep_gathering_team_any.problem
#eval Representatives.rep_gathering_team_any.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.gatherAny_iff
