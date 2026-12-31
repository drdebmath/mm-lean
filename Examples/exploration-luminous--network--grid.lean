/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/network/grid
  finite grid
Problem: Exploration by luminous robots, catalogued setting `grid-fsync-perpetual-chirality-phi2`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--network--grid.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Topology

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Topology

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_network_grid.assumption
#eval Representatives.rep_exploration_luminous_network_grid.problem
#eval Representatives.rep_exploration_luminous_network_grid.setting
