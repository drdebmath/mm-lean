/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/ids/anonymous
  anonymous: all robots are identical
Problem: Pattern formation, catalogued setting `async-disoriented`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--ids--anonymous.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.AnonymousRobots

-- Step 2. The assumption: its whole definition.
#print Plane.AnonymousRobots

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsPattern

-- Step 4. The problem: its whole specification.
#print Specs.FormsPattern

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_ids_anonymous.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_ids_anonymous.problem
#eval Representatives.rep_mobile_robots_in_the_plane_ids_anonymous.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.anonymous_iff_homonymous_one
