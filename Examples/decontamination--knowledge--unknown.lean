/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: decontamination/knowledge/unknown
  the topology is unknown
Problem: Network decontamination, catalogued setting `dynamic-monotone`

Run it from the Lean folder with:
  lake env lean Examples/decontamination--knowledge--unknown.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.KnowsNothing

-- Step 2. The assumption: its whole definition.
#print Problems.KnowsNothing

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Decontaminates

-- Step 4. The problem: its whole specification.
#print Specs.Decontaminates

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_decontamination_knowledge_unknown.assumption
#eval Representatives.rep_decontamination_knowledge_unknown.problem
#eval Representatives.rep_decontamination_knowledge_unknown.setting
