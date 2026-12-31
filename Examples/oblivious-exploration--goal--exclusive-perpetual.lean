/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: oblivious-exploration/goal/exclusive-perpetual
  exclusive perpetual exploration
Problem: Exploration by oblivious robots, catalogued setting `ring-exclusive-perpetual`

Run it from the Lean folder with:
  lake env lean Examples/oblivious-exploration--goal--exclusive-perpetual.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.GoalKind

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.GoalKind

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_oblivious_exploration_goal_exclusive_perpetual.assumption
#eval Representatives.rep_oblivious_exploration_goal_exclusive_perpetual.problem
#eval Representatives.rep_oblivious_exploration_goal_exclusive_perpetual.setting
