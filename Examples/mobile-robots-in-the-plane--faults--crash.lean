/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/faults/crash
  up to f robots may crash
Problem: k-grouping, catalogued setting `equal-groups`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--faults--crash.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.PlaneCrash

-- Step 2. The assumption: its whole definition.
#print Plane.PlaneCrash

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsGroups

-- Step 4. The problem: its whole specification.
#print Specs.FormsGroups

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_faults_crash.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_faults_crash.problem
#eval Representatives.rep_mobile_robots_in_the_plane_faults_crash.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.PlaneNoFaults.crash
#print axioms Plane.PlaneCrash.byzantine
