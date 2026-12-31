/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/knowledge/exact-n
  the exact number of nodes n is known
Problem: Exploration of recolourable graphs, catalogued setting `once-known-n`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--knowledge--exact-n.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsExactN

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsExactN

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_knowledge_exact_n.assumption
#eval Representatives.rep_exploration_recolourable_knowledge_exact_n.problem
#eval Representatives.rep_exploration_recolourable_knowledge_exact_n.setting
