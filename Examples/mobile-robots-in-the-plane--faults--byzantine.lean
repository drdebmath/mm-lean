/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/faults/byzantine
  up to f Byzantine robots
Problem: Gathering, catalogued setting `byzantine-round-robin`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--faults--byzantine.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.PlaneByzantine

-- Step 2. The assumption: its whole definition.
#print Plane.PlaneByzantine

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersPlane

-- Step 4. The problem: its whole specification.
#print Specs.GathersPlane

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_faults_byzantine.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_faults_byzantine.problem
#eval Representatives.rep_mobile_robots_in_the_plane_faults_byzantine.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.PlaneNoFaults.crash
#print axioms Plane.PlaneCrash.byzantine
