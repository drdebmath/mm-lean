/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/visibility/unlimited
  unlimited
Problem: Pattern formation, catalogued setting `async-disoriented`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--visibility--unlimited.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.PlaneVisibility

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.PlaneVisibility

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsPattern

-- Step 4. The problem: its whole specification.
#print Specs.FormsPattern

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_visibility_unlimited.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_visibility_unlimited.problem
#eval Representatives.rep_mobile_robots_in_the_plane_visibility_unlimited.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.seesLimited_of_unlimited
