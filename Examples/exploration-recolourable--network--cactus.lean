/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/network/cactus
  cactus (every edge on at most one cycle)
Problem: Exploration of recolourable graphs, catalogued setting `recolourable-cactus`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--network--cactus.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.IsCactus

-- Step 2. The assumption: its whole definition.
#print Problems.IsCactus

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_network_cactus.assumption
#eval Representatives.rep_exploration_recolourable_network_cactus.problem
#eval Representatives.rep_exploration_recolourable_network_cactus.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.IsTreeNetwork.isCactus
