module

public import MobilityMatters.Assemble.Search.Tasks
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain

@[expose] public section

/-!
# The goal of a family of `search-in-geometric-domains`

The **meaning** of the goal of a variant: the family's task (given the randomness of the
algorithm), the task within the bound the strategy claims, the weight condition of an instance,
whether every robot has to evacuate (read by the speed range of the disk), where a robot of an
admissible strategy starts, and the deadline and the measure (given the domain and the speeds).
The goal files are `Family/Evacuation/Goal/<Value>.lean`, `Family/LinearSearch/Goal/<Value>.lean`
(the survey's goal axis of the two families) and `Family/{Patrolling,Chauffeuring}/Goal.lean`
(families without a goal axis).

**The weight condition is a guard** for the goals other than `weighted` (the old engine's
`axes.goal = .weighted → 1 ≤ w.weight`, at the variant's goal value), as the nominal speeds of
`Model/Speeds.lean` and for the same reason; the plain reading is the lemma `weightOk_iff` of each
goal file.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Goal

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The **meaning** of the goal of a variant. -/
structure Meaning where
  /-- the task, given the randomness of the algorithm -/
  task : Model.Algorithm.Meaning → SearchStrategy → SearchInstance → Prop
  /-- the task within the bound the strategy claims (its `T`, the deadline) -/
  within : Model.Algorithm.Meaning → SearchStrategy → SearchInstance → Prop
  /-- the weight condition of an instance -/
  weightOk : SearchInstance → Prop
  /-- every robot has to evacuate (the goal `all`) -/
  everyRobot : Bool
  /-- the start condition of an admissible strategy on an instance -/
  startOk : SearchStrategy → SearchInstance → Prop
  /-- the deadline of the task, given the domain and the speeds -/
  deadline : Family.Domain.Meaning → Model.Speeds.Meaning → SearchStrategy → SearchInstance → ℝ
  /-- the measure the strategy claims, given the domain and the speeds -/
  measure : Family.Domain.Meaning → Model.Speeds.Meaning → SearchStrategy → SearchInstance → ℝ

/-- The **common start**: every robot starts at the start of the instance (every family but
`patrolling`). -/
def commonStart (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k), alg.γ w r i 0 = w.start

/-- **A goal accepts the common start on a fence**: a strategy whose robots all start at the start
of the instance meets the start condition when that start is on the fence (every goal has it: the
common start, and the patrolling start on the fence). -/
def Meaning.AcceptsCommonStart (G : Meaning) : Prop :=
  ∀ (alg : SearchStrategy) (w : SearchInstance), w.start ∈ w.fence → commonStart alg w →
    G.startOk alg w

end MobilityMatters.Assemble.Search.Assumptions.Goal
