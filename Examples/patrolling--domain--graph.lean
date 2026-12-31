/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: patrolling/domain/graph
  the edges of a graph
Problem: Patrolling, catalogued setting `graph-faulty`

Run it from the Lean folder with:
  lake env lean Examples/patrolling--domain--graph.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.EdgePoint

-- Step 2. The assumption: its whole definition.
#print Search.EdgePoint

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_patrolling_domain_graph.assumption
#eval Representatives.rep_patrolling_domain_graph.problem
#eval Representatives.rep_patrolling_domain_graph.setting
