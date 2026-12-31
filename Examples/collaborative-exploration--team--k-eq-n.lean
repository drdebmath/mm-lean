/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: collaborative-exploration/team/k-eq-n
  k = n agents
Problem: Collaborative exploration, catalogued setting `tree-n-agents`

Run it from the Lean folder with:
  lake env lean Examples/collaborative-exploration--team--k-eq-n.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.TeamEqN

-- Step 2. The assumption: its whole definition.
#print Problems.TeamEqN

-- Step 3. The problem: the name and type of its specification.
#check @Specs.TeamExploresBy

-- Step 4. The problem: its whole specification.
#print Specs.TeamExploresBy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_collaborative_exploration_team_k_eq_n.assumption
#eval Representatives.rep_collaborative_exploration_team_k_eq_n.problem
#eval Representatives.rep_collaborative_exploration_team_k_eq_n.setting
