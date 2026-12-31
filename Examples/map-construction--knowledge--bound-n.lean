/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: map-construction/knowledge/bound-n
  an upper bound on n
Problem: Map construction, catalogued setting `single`

Run it from the Lean folder with:
  lake env lean Examples/map-construction--knowledge--bound-n.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsBoundN

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsBoundN

-- Step 3. The problem: the name and type of its specification.
#check @Specs.BuildsMap

-- Step 4. The problem: its whole specification.
#print Specs.BuildsMap

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_map_construction_knowledge_bound_n.assumption
#eval Representatives.rep_map_construction_knowledge_bound_n.problem
#eval Representatives.rep_map_construction_knowledge_bound_n.setting
