/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: subgraph-counting-agents/knowledge/none
  no knowledge of graph parameters
Problem: Triangle and butterfly counting by agents, catalogued setting `triangles`

Run it from the Lean folder with:
  lake env lean Examples/subgraph-counting-agents--knowledge--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsNothing

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsNothing

-- Step 3. The problem: the name and type of its specification.
#check @Specs.CountsSubgraphs

-- Step 4. The problem: its whole specification.
#print Specs.CountsSubgraphs

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_subgraph_counting_agents_knowledge_none.assumption
#eval Representatives.rep_subgraph_counting_agents_knowledge_none.problem
#eval Representatives.rep_subgraph_counting_agents_knowledge_none.setting
