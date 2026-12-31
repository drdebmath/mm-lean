/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: bfs-agents/knowledge/none
  no knowledge of graph parameters
Problem: BFS tree by agents, catalogued setting `dispersed`

Run it from the Lean folder with:
  lake env lean Examples/bfs-agents--knowledge--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsNothing

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsNothing

-- Step 3. The problem: the name and type of its specification.
#check @Specs.IsBFSTree

-- Step 4. The problem: its whole specification.
#print Specs.IsBFSTree

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_bfs_agents_knowledge_none.assumption
#eval Representatives.rep_bfs_agents_knowledge_none.problem
#eval Representatives.rep_bfs_agents_knowledge_none.setting
