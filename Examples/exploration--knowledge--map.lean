/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/knowledge/map
  a complete map is known (for a dynamic graph: the whole schedule)
Problem: Graph exploration by a single agent, catalogued setting `temporal-offline`

Run it from the Lean folder with:
  lake env lean Examples/exploration--knowledge--map.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsMap

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsMap

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_knowledge_map.assumption
#eval Representatives.rep_exploration_knowledge_map.problem
#eval Representatives.rep_exploration_knowledge_map.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.KnowsMap.card_eq
#print axioms Problems.KnowsExactN.boundN
