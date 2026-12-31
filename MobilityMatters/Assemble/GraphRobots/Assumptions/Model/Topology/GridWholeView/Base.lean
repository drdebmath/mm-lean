module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Grid.Base

@[expose] public section

/-!
# The robots on graphs: the topology `grid` with the papers' whole view: the view

The full view of [Devismes2012Grid] (§2: the robots "observe their environment in order to get
the position of all other robots in the grid"): the φ-hop view with the range `a + b`, more than
the diameter of the grid.  Moved verbatim from `Assemble/ObliviousGridFull.lean` on 13 Nov 2026
(stage 3 of the split by assumption; namespace and full names unchanged); the assembler of the
topology, from the meanings of the assumptions, is `Topology/GridWholeView.lean`.
-/

namespace MobilityMatters.Assemble.ObliviousGridFull

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots

/-! ## The full view -/

/-- The **range of the full view** on a grid of `a` rows and `b` columns: `a + b`, more than
the diameter of the grid. -/
def fullRange (a b : ℕ) : ℕ := a + b

theorem nodeDiff_lt {n : ℕ} (u v : Fin n) : nodeDiff u v < n := by
  unfold nodeDiff
  split_ifs <;> omega

/-- Every two nodes of a grid are within the range of the full view. -/
theorem gridDist_le_fullRange {a b : ℕ} (x y : Fin a × Fin b) : gridDist x y ≤ fullRange a b := by
  unfold gridDist fullRange
  have := nodeDiff_lt x.1 y.1
  have := nodeDiff_lt x.2 y.2
  omega

/-- **The full view sees every node**: with the range `a + b`, the `φ`-hop view of a robot of
a grid is the whole grid. -/
theorem fullView_visible {a b : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame (gridGraph a b)) (c : ι → (Fin a × Fin b) × C) (i : ι) (x : Fin a × Fin b) :
    x ∈ (hopView (gridGraph a b) (gridDist_isHopDistance a b) (fullRange a b) adv c i).visible :=
  gridDist_le_fullRange _ _

/-- **The full view of a node** is the multiset of the colours of the robots on it (with one
colour: the number of robots on it), read through the frame of the robot. -/
theorem fullView_colours {a b : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame (gridGraph a b)) (c : ι → (Fin a × Fin b) × C) (i : ι) (x : Fin a × Fin b) :
    (hopView (gridGraph a b) (gridDist_isHopDistance a b) (fullRange a b) adv c i).colours x =
      coloursAt c ((adv i).invFun x) := by
  simp only [hopView]
  exact ite_eq_left (gridDist_le_fullRange (a := a) (b := b) _ _)

/-- The number of robots a robot sees on a node of its full view is the number of robots on
the node of the grid the local name stands for. -/
theorem fullView_card {a b : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame (gridGraph a b)) (c : ι → (Fin a × Fin b) × C) (i : ι) (x : Fin a × Fin b) :
    ((hopView (gridGraph a b) (gridDist_isHopDistance a b) (fullRange a b) adv c i).colours x).card =
      (Finset.univ.filter (fun j => (c j).1 = (adv i).invFun x)).card :=
  hopView_card adv c i x (fullView_visible adv c i x)

end MobilityMatters.Assemble.ObliviousGridFull
