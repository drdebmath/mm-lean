/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/markers/one-pebble
  one pebble (a movable marker)
Problem: Graph exploration by a single agent, catalogued setting `one-pebble`

Run it from the Lean folder with:
  lake env lean Examples/exploration--markers--one-pebble.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.OnePebble

-- Step 2. The assumption: its whole definition.
#print Problems.OnePebble

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_markers_one_pebble.assumption
#eval Representatives.rep_exploration_markers_one_pebble.problem
#eval Representatives.rep_exploration_markers_one_pebble.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.onePebble_iff
