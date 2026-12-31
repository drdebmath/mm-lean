/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-recolourable/colouring/adversarial
  arbitrary initial colours (chosen by the adversary)
Problem: Exploration of recolourable graphs, catalogued setting `rotor-router`

Run it from the Lean folder with:
  lake env lean Examples/exploration-recolourable--colouring--adversarial.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.AdversarialColouring

-- Step 2. The assumption: its whole definition.
#print Problems.AdversarialColouring

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExploreReturn

-- Step 4. The problem: its whole specification.
#print Problems.ExploreReturn

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_recolourable_colouring_adversarial.assumption
#eval Representatives.rep_exploration_recolourable_colouring_adversarial.problem
#eval Representatives.rep_exploration_recolourable_colouring_adversarial.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.AdversarialColouring.uniform
#print axioms Problems.UniformColouring.designer
