/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/multiplicity/none
  none: a point with several robots looks like one robot
Problem: Gathering, catalogued setting `defected-fsync-non-rigid`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--multiplicity--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Common.Multiplicity.observe

-- Step 2. The assumption: its whole definition.
#print Common.Multiplicity.observe

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersPlane

-- Step 4. The problem: its whole specification.
#print Specs.GathersPlane

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_none.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_none.problem
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_none.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.weakSnapshot_of_strong
#print axioms Plane.plainSnapshot_of_weak
