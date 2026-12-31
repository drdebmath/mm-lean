/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/chirality/common
  common chirality (same clockwise direction)
Problem: Exploration by luminous robots, catalogued setting `grid-fsync-perpetual-chirality-phi2`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--chirality--common.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.snapshotUpTo_subgroup

-- Step 2. The assumption: its whole definition.
#print Problems.snapshotUpTo_subgroup

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_chirality_common.assumption
#eval Representatives.rep_exploration_luminous_chirality_common.problem
#eval Representatives.rep_exploration_luminous_chirality_common.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.snapshotUpTo_subgroup
