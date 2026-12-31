/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/ids/unique
  distinct identifiers (eponymous): robots have pairwise distinct identifiers
Problem: Leader election in the plane, no catalogued setting yet

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--ids--unique.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.UniqueRobotIds

-- Step 2. The assumption: its whole definition.
#print Plane.UniqueRobotIds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ElectsPlaneLeader

-- Step 4. The problem: its whole specification.
#print Specs.ElectsPlaneLeader

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_ids_unique.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_ids_unique.problem
#eval Representatives.rep_mobile_robots_in_the_plane_ids_unique.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.anonymous_iff_homonymous_one
