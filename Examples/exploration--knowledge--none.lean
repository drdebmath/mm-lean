/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/knowledge/none
  nothing known about the graph
Problem: Graph exploration by a single agent, catalogued setting `perpetual`

Run it from the Lean folder with:
  lake env lean Examples/exploration--knowledge--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsNothing

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsNothing

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_knowledge_none.assumption
#eval Representatives.rep_exploration_knowledge_none.problem
#eval Representatives.rep_exploration_knowledge_none.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.KnowsMap.card_eq
#print axioms Problems.KnowsExactN.boundN
