/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: black-hole-search/marking/tokens
  tokens (pebbles) that agents carry and drop
Problem: Black hole search, catalogued setting `tokens`

Run it from the Lean folder with:
  lake env lean Examples/black-hole-search--marking--tokens.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Pebbles

-- Step 2. The assumption: its whole definition.
#print Problems.Pebbles

-- Step 3. The problem: the name and type of its specification.
#check @Specs.LocatesBlackHole

-- Step 4. The problem: its whole specification.
#print Specs.LocatesBlackHole

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_black_hole_search_marking_tokens.assumption
#eval Representatives.rep_black_hole_search_marking_tokens.problem
#eval Representatives.rep_black_hole_search_marking_tokens.setting
