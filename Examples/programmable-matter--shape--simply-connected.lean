/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/shape/simply-connected
  simply connected (no holes)
Problem: Consensus by particles, catalogued setting `binary`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--shape--simply-connected.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Shape.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Shape.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsShape

-- Step 4. The problem: its whole specification.
#print Specs.FormsShape

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_shape_simply_connected.assumption
#eval Representatives.rep_programmable_matter_shape_simply_connected.problem
#eval Representatives.rep_programmable_matter_shape_simply_connected.setting
