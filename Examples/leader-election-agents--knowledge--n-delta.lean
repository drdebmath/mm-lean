/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: leader-election-agents/knowledge/n-delta
  n and \Delta are known
Problem: Leader election by agents, catalogued setting `known-n-delta`

Run it from the Lean folder with:
  lake env lean Examples/leader-election-agents--knowledge--n-delta.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsNDelta

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsNDelta

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ElectsLeader

-- Step 4. The problem: its whole specification.
#print Specs.ElectsLeader

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_leader_election_agents_knowledge_n_delta.assumption
#eval Representatives.rep_leader_election_agents_knowledge_n_delta.problem
#eval Representatives.rep_leader_election_agents_knowledge_n_delta.setting
