/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: chauffeuring/exits/any
  e \ge 1 exits
Problem: Chauffeuring a crashed robot, catalogued setting `any`

Run it from the Lean folder with:
  lake env lean Examples/chauffeuring--exits--any.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.SomeExits

-- Step 2. The assumption: its whole definition.
#print Problems.SomeExits

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Chauffeurs

-- Step 4. The problem: its whole specification.
#print Specs.Chauffeurs

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_chauffeuring_exits_any.assumption
#eval Representatives.rep_chauffeuring_exits_any.problem
#eval Representatives.rep_chauffeuring_exits_any.setting
