/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/frames/chirality
  common chirality (same clockwise orientation)
Problem: Uniform deployment on a ring, catalogued setting `oriented`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--frames--chirality.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.CommonChirality

-- Step 2. The assumption: its whole definition.
#print Plane.CommonChirality

-- Step 3. The problem: the name and type of its specification.
#check @Specs.DeploysUniformly

-- Step 4. The problem: its whole specification.
#print Specs.DeploysUniformly

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_frames_chirality.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_frames_chirality.problem
#eval Representatives.rep_mobile_robots_in_the_plane_frames_chirality.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.Frames.monotone
#print axioms Plane.compass_iff_oneAxis_and_chirality
