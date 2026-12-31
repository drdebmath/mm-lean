/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration/advice/ports
  port numbers chosen by the designer
Problem: Graph exploration by a single agent, catalogued setting `designer-ports`

Run it from the Lean folder with:
  lake env lean Examples/exploration--advice--ports.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.SomePortNumbering

-- Step 2. The assumption: its whole definition.
#print Problems.SomePortNumbering

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_advice_ports.assumption
#eval Representatives.rep_exploration_advice_ports.problem
#eval Representatives.rep_exploration_advice_ports.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.forAll_some
