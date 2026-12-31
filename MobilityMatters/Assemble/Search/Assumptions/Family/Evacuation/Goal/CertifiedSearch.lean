module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Search
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine

@[expose] public section

/-!
# The goal `certified-search` of the family `evacuation`

The goal `search` of the family `evacuation` asks only that a non-faulty robot *visit* the exit.
With Byzantine faults the sources ask more: the exit is found when a non-faulty robot has visited it
and **the other non-faulty robots can be convinced of its location**
[Georgiou2023OptimalCircle] §1.1.4 p.2 ("A search is complete if the exit has been visited by a
non-faulty robot and the rest of the agents, if any, can be convinced (provably) of the (correct)
location of the exit"), and [Czyzowicz2021Byzantine] p.1 ("The ultimate goal is to minimize the time
it takes all non-faulty robots to be certain that the correct location of the target has been
found").

This file states that clause over the existing fault layer: the **transcript** of a run is the
sequence of messages (`msg`) the robots send, and the location is **determined** by the time `t`
(`Certified`) when every admissible alternative instance -- same shape up to the faults, at most `f`
faulty indices, consistent with the transcript up to `t` -- places the hidden point at the same
point.  The domain condition `D.ok` restricts the alternatives to the instances of the domain
(otherwise a point of the domain that no robot visits could never be excluded); `D` and `f` are
parameters because `Goal.Meaning.within` sees neither the domain nor the variant's budget, so the
generator passes them (`meaningAt Domain.Disk.meaning 1 true` for `disk-search-byzantine`).

Each broadcast includes the position of its sender, as in [Czyzowicz2021Byzantine] §1.1.
Silence yields no broadcast position. Any other position observations in the source are omitted.
The silent-fault projection uses only news from non-faulty robots, like the existing crash
communication layer. It does not model the time at which a robot crashes.

| source | Lean name | status |
|---|---|---|
| [Georgiou2023OptimalCircle] §1.1.4 p.2; [Czyzowicz2021Byzantine] p.1 (the clause) | `msg`, `Consistent`, `Certified` | DEFINED |
| the same clause as the goal of a variant | `meaningAt` | DEFINED |
| `Model/Faults/Byzantine.lean` `message` | `msg_true` | PROVED (by `rfl`) |

The facts (certified implies `search`; equivalence with `search` for no faults and for the silent-fault projection;
the sanity facts on the disk) are in `Assemble/Search/CertifiedSearchFacts.lean`; the linear-search
counterpart is `Assumptions/Family/LinearSearch/Goal/CertifiedSearch.lean`.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The **message** of robot `j` at the time `u` in the run of `w`, read under the fault model
`byz`: a Byzantine robot (`byz = true`) sends the claim the adversary has chosen
(`SearchInstance.lies`); under the silent-fault projection (`byz = false`) faulty indices
make no observable broadcast; a reliable one announces the
hidden point exactly when it stands on it. -/
noncomputable def msg (byz : Bool) (alg : SearchStrategy) (w : SearchInstance)
    (j : Fin alg.k) (u : ℝ) : Option (EuclideanSpace ℝ (Fin 2)) :=
  if j.val ∈ w.faulty then (bif byz then w.lies j.val u else none)
  else if alg.γ w alg.coins j u = w.hidden then some w.hidden else none

/-- Under Byzantine faults `msg` is the message of the fault axis
(`Model.Faults.Byzantine.message`). -/
theorem msg_true (alg : SearchStrategy) (w : SearchInstance) (j : Fin alg.k) (u : ℝ) :
    msg true alg w j u = Model.Faults.Byzantine.message alg w alg.coins j u := rfl

/-- **`w'` explains the transcript of `w` up to the time `t`**: it has the same shape up to the
faults, and every robot sends the same message and accompanying position at every time up to `t`. -/
def Consistent (byz : Bool) (alg : SearchStrategy) (w w' : SearchInstance) (t : ℝ) : Prop :=
  SameShapeUpToFaults w w' ∧
    (∀ (j : Fin alg.k) (u : ℝ), 0 ≤ u → u ≤ t → msg byz alg w' j u = msg byz alg w j u) ∧
    ∀ (j : Fin alg.k) (u : ℝ), 0 ≤ u → u ≤ t → msg byz alg w j u ≠ none →
      alg.γ w' alg.coins j u = alg.γ w alg.coins j u

/-- **By the time `t` the location of the hidden point is determined**: every instance of the
domain with at most `f` faulty indices that explains the transcript up to `t` places the hidden
point at the same point. -/
def Certified (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool) (alg : SearchStrategy)
    (w : SearchInstance) (t : ℝ) : Prop :=
  ∀ w' : SearchInstance, D.ok w' → w'.faulty.card ≤ f → Consistent byz alg w w' t →
    w'.hidden = w.hidden

/-- **The goal `certified-search` of the family `evacuation`**, at the domain meaning `D`, the
fault budget `f` and the fault model `byz`: a non-faulty robot reaches the hidden point by the
bound `T`, and by some time `t ≤ T` the transcript determines its location. -/
noncomputable def meaningAt (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool) : Goal.Meaning where
  task := fun _ alg w => LinearSearch alg w ∧ ∃ t, 0 ≤ t ∧ Certified D f byz alg w t
  within := fun ρ alg w =>
    Goal.Search.meaning.within ρ alg w ∧
      ∃ t, 0 ≤ t ∧ t ≤ alg.T ∧ Certified D f byz alg w t
  weightOk := fun w => SearchGoalKind.search = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun _ _ alg _ => alg.T
  measure := measure

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch
