/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/algorithm/randomized
  randomized
Problem: Scattering, catalogued setting `ssync-randomized`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--algorithm--randomized.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.RandomizedCompute

-- Step 2. The assumption: its whole definition.
#print Plane.RandomizedCompute

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Scatters

-- Step 4. The problem: its whole specification.
#print Specs.Scatters

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_algorithm_randomized.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_algorithm_randomized.problem
#eval Representatives.rep_mobile_robots_in_the_plane_algorithm_randomized.setting
