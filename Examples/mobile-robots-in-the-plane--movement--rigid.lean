/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/movement/rigid
  rigid: every move reaches its destination
Problem: Pattern sequences, catalogued setting `ssync-chirality`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--movement--rigid.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.PlaneMovement

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.PlaneMovement

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsSequence

-- Step 4. The problem: its whole specification.
#print Specs.FormsSequence

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_movement_rigid.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_movement_rigid.problem
#eval Representatives.rep_mobile_robots_in_the_plane_movement_rigid.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Plane.RigidMove.nonRigid
