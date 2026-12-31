/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: patrolling/domain/segment
  a segment (open fence)
Problem: Patrolling, catalogued setting `segment`

Run it from the Lean folder with:
  lake env lean Examples/patrolling--domain--segment.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.Segment

-- Step 2. The assumption: its whole definition.
#print Search.Segment

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_patrolling_domain_segment.assumption
#eval Representatives.rep_patrolling_domain_segment.problem
#eval Representatives.rep_patrolling_domain_segment.setting
