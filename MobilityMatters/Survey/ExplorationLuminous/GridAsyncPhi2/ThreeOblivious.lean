module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineGrid

@[expose] public section

/-! Bramas2026AsyncGrid, Theorem 3, under the generated model of audit #240.  Caveat: the witness
is a `1 × n` line, admitted by the model (GR4) but excluded by Bramas2026AsyncGrid ("a finite grid
made of L ≥ n lines and C ≥ n columns", §2, PDF p. 4); this is not the paper's Theorem 3 and no
row is booked on it. -/

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid, Theorem 3 (PDF p. 9) | `threeOblivious` | PROVED over the generated model (hub task 604), by a model-specific argument; the witness is a `1 × n` line, admitted by the model (GR4) but excluded by Bramas2026AsyncGrid ("a finite grid made of L ≥ n lines and C ≥ n columns", §2, PDF p. 4). The theorem therefore does not establish the paper's Theorem 3, and the rows built on it are not booked. The paper's own proof is a sketch for exclusive ASYNC and is not formalised. |

Deviation from the source (audit #240, GR-async, GR-excl, GR3, GR4): the generated
model admits a one-row grid, towers and fair atomic rounds, and Compute knows the
dimensions. The proof does not follow the paper's interior-translation sketch: it takes
a `1 × n` grid and a fair round adversary on that line (`lineGridThree`, built on
`lineFiniteThree`, `lineInteriorThree` and `lineAtMostTwo`). The witness grid is
therefore a line, not a grid with both sides large; the statement asks only for some
admitted grid. Because the paper quantifies only over grids with at least `n` lines and
columns, this witness lies outside the source, and the result is not the paper's Theorem 3.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- A fair round adversary prevents perpetual exploration on some grid. -/
theorem threeOblivious (alg : EgoAlgorithm) (hteam : alg.team = 3)
    (hcol : alg.colours = 1) (hstate : alg.states = 1) :
    ∃ w : GridRobotInstance,
      ¬ Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_chirality_phi2 alg w := by
  cases alg with
  | mk colours states program =>
    change colours = 1 at hcol
    change states = 1 at hstate
    subst colours
    subst states
    exact lineGridThree program hteam

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
