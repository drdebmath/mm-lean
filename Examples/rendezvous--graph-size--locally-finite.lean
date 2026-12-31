/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: rendezvous/graph-size/locally-finite
  finite or countably infinite, every degree finite
Problem: Rendezvous, catalogued setting `node-labels-paths`

Run it from the Lean folder with:
  lake env lean Examples/rendezvous--graph-size--locally-finite.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.LocallyFiniteGraph

-- Step 2. The assumption: its whole definition.
#print Problems.LocallyFiniteGraph

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Meet

-- Step 4. The problem: its whole specification.
#print Specs.Meet

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_rendezvous_graph_size_locally_finite.assumption
#eval Representatives.rep_rendezvous_graph_size_locally_finite.problem
#eval Representatives.rep_rendezvous_graph_size_locally_finite.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.FiniteGraph.locallyFinite
#print axioms Problems.LocallyFiniteGraph.countable
