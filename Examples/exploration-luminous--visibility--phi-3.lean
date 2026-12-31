/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/visibility/phi-3
  \varphi = 3
Problem: Exploration by luminous robots, catalogued setting `grid-async-perpetual-phi3`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--visibility--phi-3.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Visibility

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Visibility

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_visibility_phi_3.assumption
#eval Representatives.rep_exploration_luminous_visibility_phi_3.problem
#eval Representatives.rep_exploration_luminous_visibility_phi_3.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.ballView_mono
