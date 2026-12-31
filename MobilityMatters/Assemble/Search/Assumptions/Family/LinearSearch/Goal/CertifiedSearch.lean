module

public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized

@[expose] public section

/-!
# The goal `certified-search` of the family `linear-search`

The goal `search` of the family `linear-search` asks only that a robot reach the target within the
ratio times its distance [BaezaYates1993Searching]; with Byzantine faults the sources ask also that
the other non-faulty robots be convinced of its location [Czyzowicz2021Byzantine] p.1: "The ultimate
goal is to minimize the time it takes all non-faulty robots to be certain that the correct location
of the target has been found", and p.2: "the search for a target can terminate only after at least
one robot that is provably reliable has visited the target and announced that it has been found"
(engine finding SE-search-cert, hub task 222).

This file is the linear-search counterpart of
`Assumptions/Family/Evacuation/Goal/CertifiedSearch.lean`: the transcript, `Consistent` and
`Certified` are reused from there unchanged (the target's location is determined when every
admissible alternative consistent with the transcript places it at the same point), and the
deadline is the family's: the ratio `T` times the distance to the target, the bound in the number
of rays on the star.  Both readings of the randomness keep the certification clause: the
deterministic one has separate visit and certification times under a common deadline.
The randomised one requires a non-faulty visit by the certification time on every supported
coin tape, and bounds the expected certification time.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2021Byzantine] p.1-2 (the clause), via `Evacuation/Goal/CertifiedSearch.lean` | `Certified` | DEFINED |
| the same clause as the goal of a `linear-search` variant | `meaningAt` | DEFINED |
| F1, deterministic reading: the certified goal implies the goal `search` | `deterministic_within_search` | PROVED |
| F1, randomised reading: the same | `randomized_within_search` | PROVED |

The facts F2-F4 are stated for the family `evacuation` in
`Assemble/Search/CertifiedSearchFacts.lean`; the transcript (`msg`, `Consistent`, `Certified`) is
the same definition, so the same reading of the messages applies here, and the F1 analogue is
proved in this file for both readings of the randomness.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.CertifiedSearch

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch
  (Certified)
open Classical

/-- A tape completes by `t` when a non-faulty visit has occurred and the corresponding
transcript determines the target. -/
def completedOn (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool) (alg : SearchStrategy)
    (w : SearchInstance) (r : Fin alg.k → ℝ) (t : ℝ) : Prop :=
  (∃ i s, i.val ∉ w.faulty ∧ 0 ≤ s ∧ s ≤ t ∧ alg.γ w r i s = w.hidden) ∧
    Certified D f byz { alg with coins := r } w t

/-- **The goal `certified-search` of the family `linear-search`**, at the domain meaning `D`, the
fault budget `f` and the fault model `byz`: a non-faulty robot reaches the target within `T` times
its distance, and by some time `t` the transcript determines its location. -/
noncomputable def meaningAt (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool) : Goal.Meaning where
  task := fun ρ alg w =>
    ρ.read (LinearSearch alg w ∧ ∃ t, 0 ≤ t ∧ Certified D f byz alg w t)
      (LinearSearchRandom alg w ∧
        ∀ p ∈ alg.dist.support, ∃ t, completedOn D f byz alg w p.1 t)
  within := fun ρ alg w =>
    ρ.read ((Goal.Search.meaning.within Model.Algorithm.Deterministic.meaning alg w) ∧
        ∃ t, 0 ≤ t ∧ t ≤ alg.T * dist w.start w.hidden ∧ Certified D f byz alg w t)
      (LinearSearchRandomWithin alg w ∧
        ∃ t : (Fin alg.k → ℝ) → ℝ,
          (∀ p ∈ alg.dist.support, completedOn D f byz alg w p.1 (t p.1)) ∧
          alg.dist.expect t ≤ alg.T * dist w.start w.hidden)
  weightOk := fun w => SearchGoalKind.search = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D _S alg w => bif D.rays then alg.raysBound w.rays else alg.T
  measure := measure

/-- **F1 for the deterministic reading**: the certified goal implies the goal `search` of the
family `linear-search`. -/
theorem deterministic_within_search (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool)
    (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D f byz).within Model.Algorithm.Deterministic.meaning alg w →
      Goal.Search.meaning.within Model.Algorithm.Deterministic.meaning alg w := by
  intro h
  exact h.1

/-- **F1 for the randomised reading**: the certified goal implies the goal `search` of the family
`linear-search`, which reads the distribution `LinearSearchRandomWithin`. -/
theorem randomized_within_search (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool)
    (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D f byz).within Model.Algorithm.Randomized.meaning alg w →
      Goal.Search.meaning.within Model.Algorithm.Randomized.meaning alg w := by
  intro h
  exact h.1

end MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.CertifiedSearch
