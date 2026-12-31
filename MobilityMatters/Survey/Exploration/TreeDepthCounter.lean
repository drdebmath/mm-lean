module

public import MobilityMatters.Survey.Exploration.TreeStack
public import MobilityMatters.Survey.Exploration.TreeStopOrbit

@[expose] public section

/-!
# A depth counter alone does not identify the parent port

The suggested rule “follow CHOOSE-NEXT, increment depth on a child edge and
 decrement it on the parent edge” needs more information than the depth and the
local view.  On the five-node path below, two CHOOSE-NEXT runs reach the same
node with the same arrival port and the same depth, but the next edge goes
away from the start in one run and toward it in the other.

This is an obstruction to that particular shortcut, not a lower bound on tree
exploration algorithms with additional memory.  Diks et al. (2004), Section 4,
recover parent information through recursive subtree explorations; their
`hop-count` relies on that information.  Ambühl et al. (2011), Section 1,
separately note that an Euler tour of known length does not solve the unknown
size termination problem.  No survey obligation is proved in this file.
-/

namespace MobilityMatters.Survey.Exploration.TreeDepthCounter

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNext

/-- A five-node path, with ports 0 left and 1 right at internal nodes. -/
def path : PortGraph (Fin 5) 2 where
  degree := ![1, 2, 2, 2, 1]
  degree_le := by decide
  nbr := ![![1, 1], ![0, 2], ![1, 3], ![2, 4], ![3, 3]]
  nbr_inj := by decide
  rev := ![![0, 0], ![0, 0], ![1, 0], ![1, 0], ![1, 1]]
  rev_valid := by decide
  rev_spec := by decide

/-- The distance to the start in this particular path. -/
def depth (start current : Fin 5) : ℕ := Nat.dist start.val current.val

/-- The two unaugmented runs agree in position and arrival port at different times. -/
theorem runs_meet :
    (cnStep path)^[2] ((0 : Fin 5), none) = ((2 : Fin 5), some 0) ∧
    (cnStep path)^[6] ((4 : Fin 5), none) = ((2 : Fin 5), some 0) ∧
    cnStep path ((2 : Fin 5), some 0) = ((3 : Fin 5), some 0) := by
  decide

/-- Their depth is identical at that point, but the same move has opposite effects. -/
theorem opposite_depth_changes :
    depth 0 2 = 2 ∧ depth 4 2 = 2 ∧ depth 0 3 = 3 ∧ depth 4 3 = 1 := by
  decide

/-- A deterministic depth-update function of the arrival port, degree, arrival
map and current depth cannot maintain the true depth in both runs. -/
theorem no_local_depth_update
    (update : Option (Fin 2) → ℕ → (Fin 2 → Fin 2) → ℕ → ℕ) :
    ¬ (update (some 0) (path.degree 2) (path.rev 2) (depth 0 2) = depth 0 3 ∧
       update (some 0) (path.degree 2) (path.rev 2) (depth 4 2) = depth 4 3) := by
  intro h
  have hdepth := opposite_depth_changes
  rcases hdepth with ⟨ha, hb, hc, hd⟩
  rw [ha, hc] at h
  rw [hb, hd] at h
  omega

end MobilityMatters.Survey.Exploration.TreeDepthCounter
