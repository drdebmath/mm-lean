/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/memory/oblivious
  oblivious (no memory, one state)
Problem: Exploration of recolourable graphs, catalogued setting `recolourable`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--memory--oblivious.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.ObliviousAgent

-- Step 2. The assumption: its whole definition.
#print Problems.ObliviousAgent

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_memory_oblivious.assumption
#eval Representatives.rep_exploration_recolourable_memory_oblivious.problem
#eval Representatives.rep_exploration_recolourable_memory_oblivious.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.ObliviousAgent.toFinite
