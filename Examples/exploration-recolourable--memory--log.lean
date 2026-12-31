/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/memory/log
  O(\log n) bits of memory
Problem: Exploration of recolourable graphs, no catalogued setting yet

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--memory--log.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.LogMemory

-- Step 2. The assumption: its whole definition.
#print Problems.LogMemory

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_memory_log.assumption
#eval Representatives.rep_exploration_recolourable_memory_log.problem
#eval Representatives.rep_exploration_recolourable_memory_log.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.ObliviousAgent.toFinite
