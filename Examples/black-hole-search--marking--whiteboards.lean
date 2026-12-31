/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: black-hole-search/marking/whiteboards
  whiteboards at the nodes
Problem: Black hole search, catalogued setting `async-whiteboards`

Run it from the Lean folder with:
  lake env lean Examples/black-hole-search--marking--whiteboards.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.WhiteboardsAt

-- Step 2. The assumption: its whole definition.
#print Problems.WhiteboardsAt

-- Step 3. The problem: the name and type of its specification.
#check @Specs.LocatesBlackHole

-- Step 4. The problem: its whole specification.
#print Specs.LocatesBlackHole

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_black_hole_search_marking_whiteboards.assumption
#eval Representatives.rep_black_hole_search_marking_whiteboards.problem
#eval Representatives.rep_black_hole_search_marking_whiteboards.setting
