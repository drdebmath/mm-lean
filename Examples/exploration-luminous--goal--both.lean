/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/goal/both
  both goals: terminating and perpetual
Problem: Exploration by luminous robots, no catalogued setting yet

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--goal--both.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.GoalKind

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.GoalKind

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_goal_both.assumption
#eval Representatives.rep_exploration_luminous_goal_both.problem
#eval Representatives.rep_exploration_luminous_goal_both.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.ExploreInfinitelyOften.perpetual
