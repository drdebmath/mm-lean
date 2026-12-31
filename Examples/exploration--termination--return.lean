/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/termination/return
  explore, then stop at the start node
Problem: Graph exploration by a single agent, catalogued setting `trees-return`

Run it from the Lean folder with:
  lake env lean Examples/exploration--termination--return.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.ExploreReturn

-- Step 2. The assumption: its whole definition.
#print Problems.ExploreReturn

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_termination_return.assumption
#eval Representatives.rep_exploration_termination_return.problem
#eval Representatives.rep_exploration_termination_return.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.Termination.goal_anti
