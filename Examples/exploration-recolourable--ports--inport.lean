/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/ports/inport
  port numbers and the entry port
Problem: Exploration of recolourable graphs, catalogued setting `label-guided`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--ports--inport.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.MoveByPort

-- Step 2. The assumption: its whole definition.
#print Problems.MoveByPort

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_ports_inport.assumption
#eval Representatives.rep_exploration_recolourable_ports_inport.problem
#eval Representatives.rep_exploration_recolourable_ports_inport.setting
