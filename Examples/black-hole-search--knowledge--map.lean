/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: black-hole-search/knowledge/map
  a map of the graph
Problem: Black hole search, catalogued setting `sync-map`

Run it from the Lean folder with:
  lake env lean Examples/black-hole-search--knowledge--map.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsMap

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsMap

-- Step 3. The problem: the name and type of its specification.
#check @Specs.LocatesBlackHole

-- Step 4. The problem: its whole specification.
#print Specs.LocatesBlackHole

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_black_hole_search_knowledge_map.assumption
#eval Representatives.rep_black_hole_search_knowledge_map.problem
#eval Representatives.rep_black_hole_search_knowledge_map.setting
