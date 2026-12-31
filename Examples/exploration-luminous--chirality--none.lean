/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/chirality/none
  no common chirality
Problem: Exploration by luminous robots, catalogued setting `ring-fsync-stop`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--chirality--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.SnapshotUpTo

-- Step 2. The assumption: its whole definition.
#print Problems.SnapshotUpTo

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_chirality_none.assumption
#eval Representatives.rep_exploration_luminous_chirality_none.problem
#eval Representatives.rep_exploration_luminous_chirality_none.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.snapshotUpTo_subgroup
