/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/network/triangular
  rectangle-enclosed triangular grid
Problem: Exploration by luminous robots, catalogued setting `triangular-fsync-perpetual`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--network--triangular.lean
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
#eval Representatives.rep_exploration_luminous_network_triangular.assumption
#eval Representatives.rep_exploration_luminous_network_triangular.problem
#eval Representatives.rep_exploration_luminous_network_triangular.setting
