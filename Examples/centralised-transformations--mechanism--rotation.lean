/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: centralised-transformations/mechanism/rotation
  rotation only
Problem: Centralised transformations of modular robots, catalogued setting `rotation`

Run it from the Lean folder with:
  lake env lean Examples/centralised-transformations--mechanism--rotation.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Mechanism.move

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Mechanism.move

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Transforms

-- Step 4. The problem: its whole specification.
#print Specs.Transforms

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_centralised_transformations_mechanism_rotation.assumption
#eval Representatives.rep_centralised_transformations_mechanism_rotation.problem
#eval Representatives.rep_centralised_transformations_mechanism_rotation.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.RotationMove.rotationOrSliding
