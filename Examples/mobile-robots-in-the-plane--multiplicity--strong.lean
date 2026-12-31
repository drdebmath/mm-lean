/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/multiplicity/strong
  strong: a robot sees how many robots are at each point
Problem: Scattering, catalogued setting `ssync-randomized`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--multiplicity--strong.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Common.Multiplicity.observe

-- Step 2. The assumption: its whole definition.
#print Common.Multiplicity.observe

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Scatters

-- Step 4. The problem: its whole specification.
#print Specs.Scatters

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_strong.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_strong.problem
#eval Representatives.rep_mobile_robots_in_the_plane_multiplicity_strong.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.weakSnapshot_of_strong
#print axioms Plane.plainSnapshot_of_weak
