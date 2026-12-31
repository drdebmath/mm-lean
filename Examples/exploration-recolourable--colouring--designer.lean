/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/colouring/designer
  colours chosen by a designer who knows the graph
Problem: Exploration of recolourable graphs, catalogued setting `label-guided`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--colouring--designer.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.DesignerColouring

-- Step 2. The assumption: its whole definition.
#print Problems.DesignerColouring

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_colouring_designer.assumption
#eval Representatives.rep_exploration_recolourable_colouring_designer.problem
#eval Representatives.rep_exploration_recolourable_colouring_designer.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.AdversarialColouring.uniform
#print axioms Problems.UniformColouring.designer
