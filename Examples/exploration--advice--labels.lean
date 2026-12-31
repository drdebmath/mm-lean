/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/advice/labels
  short node labels chosen by the designer
Problem: Graph exploration by a single agent, catalogued setting `designer-labels`

Run it from the Lean folder with:
  lake env lean Examples/exploration--advice--labels.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.SomeLabelling

-- Step 2. The assumption: its whole definition.
#print Problems.SomeLabelling

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_advice_labels.assumption
#eval Representatives.rep_exploration_advice_labels.problem
#eval Representatives.rep_exploration_advice_labels.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.forAll_some
