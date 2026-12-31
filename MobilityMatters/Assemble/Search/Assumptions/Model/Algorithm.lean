module

public import MobilityMatters.Assemble.Search.Core

@[expose] public section

/-!
# The algorithm axis of the model `search-in-geometric-domains`

The **meaning** of the randomness of the algorithm: the condition on how a strategy uses its
random choices, and which reading of a task applies (on the one trajectory, or on every outcome
of the distribution).  The value files are `Algorithm/{Deterministic,Randomized}.lean`.

**The coin condition is a guard**, as the nominal speeds of `Speeds.lean` (the old engine's
`axes.randomness = .deterministic → …`), for the same reason; the plain reading is `ignoresCoins_iff`.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of the randomness of the algorithm. -/
structure Meaning where
  /-- the condition on the random choices -/
  ignoresCoins : SearchStrategy → Prop
  /-- the reading of a task: the deterministic one or the randomised one -/
  read : Prop → Prop → Prop

/-- **A strategy whose trajectories ignore the random choices meets the coin condition** (every
value of the axis has it). -/
def Meaning.AdmitsCoinFree (A : Meaning) : Prop :=
  ∀ alg : SearchStrategy, (∀ (w : SearchInstance) (r r' : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ),
    alg.γ w r i t = alg.γ w r' i t) → A.ignoresCoins alg

end MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm
