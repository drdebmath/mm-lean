module

public import MobilityMatters.Assemble.Search.Core

@[expose] public section

/-!
# The speed axis of the model `search-in-geometric-domains`

The **meaning** of a speed model: the speed condition on the trajectories, the speed vectors of
the instances it admits (given the range the domain and the goal set), the condition on the
strategy's nominal speeds, and whether the speeds are distinct (read by the measures of the line).
The value files are `Speeds/{Equal,Distinct}.lean`.

**The nominal-speed condition is a guard.**  The old engine states it as `axes.speeds = .equal →
∀ i, alg.speed i = 1`; the value files keep that proposition at their own value (for `distinct`,
`Speeds.distinct = .equal → …`), so that the composed models are *definitionally* the old ones and
the proof files that reach them by unfolding compile unchanged.  The plain reading is the lemma
`nominal_iff` of each value file.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Speeds

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of a speed model. -/
structure Meaning where
  /-- the speed condition on the trajectory of the coins' run of an instance -/
  ok : SearchStrategy → SearchInstance → Prop
  /-- the speed vectors admitted, given the range of the domain and the goal -/
  profile : ((ℕ → ℝ) → Prop) → (ℕ → ℝ) → Prop
  /-- the condition on the strategy's nominal speeds -/
  nominal : SearchStrategy → Prop
  /-- the speeds of the robots are distinct (a datum of the instance) -/
  distinct : Bool

/-- The **unit speeds fit the profile** whenever they fit the range (every value has it). -/
def Meaning.AdmitsUnit (S : Meaning) : Prop :=
  ∀ range : (ℕ → ℝ) → Prop, range (fun _ => 1) → S.profile range (fun _ => 1)

end MobilityMatters.Assemble.Search.Assumptions.Model.Speeds
