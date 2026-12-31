/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/memory/fcom
  external light only (FCOM): a robot sees the others' lights, not its own
Problem: Gathering, catalogued setting `two-fcom-ssync`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--memory--fcom.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.FCOM

-- Step 2. The assumption: its whole definition.
#print Plane.FCOM

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersPlane

-- Step 4. The problem: its whole specification.
#print Specs.GathersPlane

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_memory_fcom.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_memory_fcom.problem
#eval Representatives.rep_mobile_robots_in_the_plane_memory_fcom.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.LUMI_subsumes
#print axioms Plane.subsumes_OBLOT
#print axioms Plane.FSTA_FCOM_incomparable
