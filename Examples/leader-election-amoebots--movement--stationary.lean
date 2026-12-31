/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: leader-election-amoebots/movement/stationary
  stationary: particles never move
Problem: Leader election in programmable matter, catalogued setting `stationary-chirality`

Run it from the Lean folder with:
  lake env lean Examples/leader-election-amoebots--movement--stationary.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Movement.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Movement.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ElectsParticleLeader

-- Step 4. The problem: its whole specification.
#print Specs.ElectsParticleLeader

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_leader_election_amoebots_movement_stationary.assumption
#eval Representatives.rep_leader_election_amoebots_movement_stationary.problem
#eval Representatives.rep_leader_election_amoebots_movement_stationary.setting
