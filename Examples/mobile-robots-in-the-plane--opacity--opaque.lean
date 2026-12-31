/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/opacity/opaque
  opaque: collinear robots hide each other
Problem: Gathering, catalogued setting `crash-one-axis-opaque`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--opacity--opaque.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Opacity

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Opacity

-- Step 3. The problem: the name and type of its specification.
#check @Specs.GathersPlane

-- Step 4. The problem: its whole specification.
#print Specs.GathersPlane

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_opacity_opaque.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_opacity_opaque.problem
#eval Representatives.rep_mobile_robots_in_the_plane_opacity_opaque.setting
