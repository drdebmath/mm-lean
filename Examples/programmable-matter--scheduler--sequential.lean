/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/scheduler/sequential
  sequential: one particle active at a time
Problem: Energy distribution, catalogued setting `unfair`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--scheduler--sequential.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Scheduler.run

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Scheduler.run

-- Step 3. The problem: the name and type of its specification.
#check @Specs.DistributesEnergy

-- Step 4. The problem: its whole specification.
#print Specs.DistributesEnergy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_scheduler_sequential.assumption
#eval Representatives.rep_programmable_matter_scheduler_sequential.problem
#eval Representatives.rep_programmable_matter_scheduler_sequential.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Matter.SequentialScheduler.atomic
#print axioms Matter.SequentialScheduler.strong
