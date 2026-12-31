/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/memory/lights
  full light (LUMI): every robot sees all lights, including its own
Problem: Mutual visibility, catalogued setting `lights-async-time`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--memory--lights.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.LUMI

-- Step 2. The assumption: its whole definition.
#print Plane.LUMI

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ReachesMutualVisibility

-- Step 4. The problem: its whole specification.
#print Specs.ReachesMutualVisibility

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_memory_lights.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_memory_lights.problem
#eval Representatives.rep_mobile_robots_in_the_plane_memory_lights.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.LUMI_subsumes
#print axioms Plane.subsumes_OBLOT
#print axioms Plane.FSTA_FCOM_incomparable
