/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/body/fat
  fat robots (unit discs)
Problem: Mutual visibility, catalogued setting `fat-fsync`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--body--fat.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Body

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Body

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ReachesMutualVisibility

-- Step 4. The problem: its whole specification.
#print Specs.ReachesMutualVisibility

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_body_fat.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_body_fat.problem
#eval Representatives.rep_mobile_robots_in_the_plane_body_fat.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.FatConfig.injective
