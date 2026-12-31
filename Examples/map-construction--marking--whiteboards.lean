/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: map-construction/marking/whiteboards
  whiteboards at the nodes
Problem: Map construction, catalogued setting `team`

Run it from the Lean folder with:
  lake env lean Examples/map-construction--marking--whiteboards.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.WhiteboardsAt

-- Step 2. The assumption: its whole definition.
#print Problems.WhiteboardsAt

-- Step 3. The problem: the name and type of its specification.
#check @Specs.BuildsMap

-- Step 4. The problem: its whole specification.
#print Specs.BuildsMap

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_map_construction_marking_whiteboards.assumption
#eval Representatives.rep_map_construction_marking_whiteboards.problem
#eval Representatives.rep_map_construction_marking_whiteboards.setting
