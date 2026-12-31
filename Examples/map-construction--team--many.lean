/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: map-construction/team/many
  several identical agents
Problem: Map construction, catalogued setting `team`

Run it from the Lean folder with:
  lake env lean Examples/map-construction--team--many.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.ManyAgents

-- Step 2. The assumption: its whole definition.
#print Problems.ManyAgents

-- Step 3. The problem: the name and type of its specification.
#check @Specs.BuildsMap

-- Step 4. The problem: its whole specification.
#print Specs.BuildsMap

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_map_construction_team_many.assumption
#eval Representatives.rep_map_construction_team_many.problem
#eval Representatives.rep_map_construction_team_many.setting
