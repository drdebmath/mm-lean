/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/ports/none
  no port numbers: the agent names a colour, the adversary picks the neighbour
Problem: Exploration of recolourable graphs, catalogued setting `recolourable`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--ports--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.MoveByColour

-- Step 2. The assumption: its whole definition.
#print Problems.MoveByColour

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_ports_none.assumption
#eval Representatives.rep_exploration_recolourable_ports_none.problem
#eval Representatives.rep_exploration_recolourable_ports_none.setting
