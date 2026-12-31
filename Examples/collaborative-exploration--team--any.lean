/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: collaborative-exploration/team/any
  any number k of agents
Problem: Collaborative exploration, catalogued setting `tree-global`

Run it from the Lean folder with:
  lake env lean Examples/collaborative-exploration--team--any.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.TeamAny

-- Step 2. The assumption: its whole definition.
#print Problems.TeamAny

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_collaborative_exploration_team_any.assumption
#eval Representatives.rep_collaborative_exploration_team_any.problem
#eval Representatives.rep_collaborative_exploration_team_any.setting
