/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: black-hole-search/knowledge/none
  no knowledge of the topology (n is known)
Problem: Black hole search, catalogued setting `async-whiteboards`

Run it from the Lean folder with:
  lake env lean Examples/black-hole-search--knowledge--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.BHSKnowsN

-- Step 2. The assumption: its whole definition.
#print Problems.BHSKnowsN

-- Step 3. The problem: the name and type of its specification.
#check @Specs.LocatesBlackHole

-- Step 4. The problem: its whole specification.
#print Specs.LocatesBlackHole

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_black_hole_search_knowledge_none.assumption
#eval Representatives.rep_black_hole_search_knowledge_none.problem
#eval Representatives.rep_black_hole_search_knowledge_none.setting
