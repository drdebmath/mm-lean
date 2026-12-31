/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/frames/one-axis
  agreement on one axis (no common chirality)
Problem: Separation, catalogued setting `async`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--frames--one-axis.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.OneAxis

-- Step 2. The assumption: its whole definition.
#print Plane.OneAxis

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Separates

-- Step 4. The problem: its whole specification.
#print Specs.Separates

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_frames_one_axis.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_frames_one_axis.problem
#eval Representatives.rep_mobile_robots_in_the_plane_frames_one_axis.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.Frames.monotone
#print axioms Plane.compass_iff_oneAxis_and_chirality
