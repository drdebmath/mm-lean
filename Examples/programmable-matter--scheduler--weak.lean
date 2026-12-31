/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/scheduler/weak
  weak: non-atomic activations, an action may interleave with others
Problem: Black hole search by particles, catalogued setting `proximity`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--scheduler--weak.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Scheduler.run

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Scheduler.run

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ScattersParticles

-- Step 4. The problem: its whole specification.
#print Specs.ScattersParticles

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_scheduler_weak.assumption
#eval Representatives.rep_programmable_matter_scheduler_weak.problem
#eval Representatives.rep_programmable_matter_scheduler_weak.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Matter.SequentialScheduler.atomic
#print axioms Matter.SequentialScheduler.strong
