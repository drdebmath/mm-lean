/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/memory/fsta
  internal light only (FSTA)
Problem: Exploration by luminous robots, no catalogued setting yet

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--memory--fsta.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Plane.FSTA

-- Step 2. The assumption: its whole definition.
#print Plane.FSTA

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_memory_fsta.assumption
#eval Representatives.rep_exploration_luminous_memory_fsta.problem
#eval Representatives.rep_exploration_luminous_memory_fsta.setting
