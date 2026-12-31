/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: decontamination/knowledge/known
  the topology is known
Problem: Network decontamination, catalogued setting `trees`

Run it from the Lean folder with:
  lake env lean Examples/decontamination--knowledge--known.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsMap

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsMap

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Decontaminates

-- Step 4. The problem: its whole specification.
#print Specs.Decontaminates

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_decontamination_knowledge_known.assumption
#eval Representatives.rep_decontamination_knowledge_known.problem
#eval Representatives.rep_decontamination_knowledge_known.setting
