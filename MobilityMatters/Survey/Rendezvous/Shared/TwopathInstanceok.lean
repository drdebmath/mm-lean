module

public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# The symmetric two-node path is a well-formed instance of `model_anonymous` (hub task #6717)

Shared lemma of `FeasibleStartsTwoPath.twoPath_instanceOk`, `Rows.AnonymousFeasible.twoPath_ok` and
`AnonymousRemaining.twoPath_instanceOk`, which had identical proofs.  No survey claim.

| source | Lean | status |
|---|---|---|
| well-formedness of `ComposeFacts.twoPathInstance` for `model_anonymous` | `twoPath_instanceOk` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models

/-- The two-node path `ComposeFacts.twoPathInstance` is well formed for `model_anonymous`. -/
theorem twoPath_instanceOk :
    parts_anonymous.instanceOk axes_anonymous ComposeFacts.twoPathInstance :=
  ⟨(by decide : 1 ≤ 2), trivial, fun i => i.isLt,
    ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

end MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok
