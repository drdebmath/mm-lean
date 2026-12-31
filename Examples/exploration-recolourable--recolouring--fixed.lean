/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/recolouring/fixed
  colours fixed: the agent reads but cannot change them
Problem: Exploration of recolourable graphs, catalogued setting `label-guided`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--recolouring--fixed.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Recolouring.allows

-- Step 2. The assumption: its whole definition.
#print Problems.Recolouring.allows

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_recolouring_fixed.assumption
#eval Representatives.rep_exploration_recolourable_recolouring_fixed.problem
#eval Representatives.rep_exploration_recolourable_recolouring_fixed.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.Recolouring.allows_mono
