/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: map-construction/markers/pebbles
  markers the agent carries
Problem: Map construction, catalogued setting `marker`

Run it from the Lean folder with:
  lake env lean Examples/map-construction--markers--pebbles.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.Pebbles

-- Step 2. The assumption: its whole definition.
#print Problems.Pebbles

-- Step 3. The problem: the name and type of its specification.
#check @Specs.BuildsMap

-- Step 4. The problem: its whole specification.
#print Specs.BuildsMap

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_map_construction_markers_pebbles.assumption
#eval Representatives.rep_map_construction_markers_pebbles.problem
#eval Representatives.rep_map_construction_markers_pebbles.setting
