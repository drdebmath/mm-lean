/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/markers/pebbles
  several pebbles; their number is a resource
Problem: Graph exploration by a single agent, catalogued setting `pebbles`

Run it from the Lean folder with:
  lake env lean Examples/exploration--markers--pebbles.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Pebbles

-- Step 2. The assumption: its whole definition.
#print Problems.Pebbles

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_markers_pebbles.assumption
#eval Representatives.rep_exploration_markers_pebbles.problem
#eval Representatives.rep_exploration_markers_pebbles.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.onePebble_iff
