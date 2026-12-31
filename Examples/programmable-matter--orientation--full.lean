/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/orientation/full
  full common orientation (compass)
Problem: Shape formation in programmable matter, catalogued setting `silbot-line`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--orientation--full.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Orientation.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Orientation.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsShape

-- Step 4. The problem: its whole specification.
#print Specs.FormsShape

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_orientation_full.assumption
#eval Representatives.rep_programmable_matter_orientation_full.problem
#eval Representatives.rep_programmable_matter_orientation_full.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Matter.CommonDirection.full_of_chirality
#print axioms Matter.FullOrientation.commonDirection
#print axioms Matter.FullOrientation.flip_eq
