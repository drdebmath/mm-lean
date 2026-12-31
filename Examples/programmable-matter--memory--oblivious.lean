/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/memory/oblivious
  oblivious, silent particles (SILBOT)
Problem: Black hole search by particles, catalogued setting `proximity`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--memory--oblivious.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Memory.rule

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Memory.rule

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ScattersParticles

-- Step 4. The problem: its whole specification.
#print Specs.ScattersParticles

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_memory_oblivious.assumption
#eval Representatives.rep_programmable_matter_memory_oblivious.problem
#eval Representatives.rep_programmable_matter_memory_oblivious.setting
