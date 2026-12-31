/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-agents-on-graphs/topology/arbitrary
  arbitrary connected graph
Problem: Perpetual exploration with a gray hole, catalogued setting `graph-home`

Run it from the Lean folder with:
  lake env lean Examples/mobile-agents-on-graphs--topology--arbitrary.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Topology

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Topology

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Disperses

-- Step 4. The problem: its whole specification.
#print Specs.Disperses

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_agents_on_graphs_topology_arbitrary.assumption
#eval Representatives.rep_mobile_agents_on_graphs_topology_arbitrary.problem
#eval Representatives.rep_mobile_agents_on_graphs_topology_arbitrary.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Graphs.IsTreeTopology.isBipartite
#print axioms Graphs.IsGrid.isBipartite
#print axioms Graphs.IsHypercube.isBipartite
