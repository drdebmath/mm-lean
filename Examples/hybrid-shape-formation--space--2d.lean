/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: hybrid-shape-formation/space/2d
  the triangular lattice (planar)
Problem: Shape formation by hybrid programmable matter, catalogued setting `planar`

Run it from the Lean folder with:
  lake env lean Examples/hybrid-shape-formation--space--2d.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Space.nodes

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Space.nodes

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsShape

-- Step 4. The problem: its whole specification.
#print Specs.FormsShape

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_hybrid_shape_formation_space_2d.assumption
#eval Representatives.rep_hybrid_shape_formation_space_2d.problem
#eval Representatives.rep_hybrid_shape_formation_space_2d.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.triToFCC_adj
#print axioms Problems.triToFCC_node
