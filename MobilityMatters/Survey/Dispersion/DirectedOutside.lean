module

public import MobilityMatters.Assemble.GraphAgents.DirectedOutside
public import MobilityMatters.Survey.Dispersion.Models.Directed
public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Assemble.GraphAgents.DirectedInViewOutside

@[expose] public section

/-!
# The variants `directed` and `directed_hop` of `dispersion` with the class of Theorem 2

NOT GENERATED (task #43, step 2a, 16 Nov 2026; APPROVAL #43). Additive: the generated
`model_directed` and `model_directed_hop` are unchanged; the models below are them, with the class
`RootedUnreachable` of [Italiano2022Directed] Theorem 2 (p. 4): `k = n` agents with distinct
identifiers from `[0, k + k²)` on one node `u` from which some node is unreachable.

| Lean | reading |
|---|---|
| `model_directed_outside`, `model_directed_hop_outside` | the generated models with the class |
| `model_directed_outside_toModel`, `model_directed_hop_outside_toModel` | their models are the generated ones (`rfl`) |
| `model_directed_outside_nonempty`, `model_directed_hop_outside_nonempty` | the class has an instance |
| `model_directed_outside_not_admitted`, `model_directed_hop_outside_not_admitted` | no instance of the class is admitted by the generated model |

**The 1-hop half and the #1176 2b** (hub task #3099, 8 Dec 2026).  The generator patch of #1176
makes `model_directed_hop` the in-view model `composeDirectedInView` (programs `DInProgram`).
`model_directed_hop_outside` is therefore written as `model_directed_hop` with the class
`RootedUnreachable`, which is `composeDirectedOutside axes_directed_hop …` before the 2b and
`composeDirectedInViewOutside axes_directed_hop familyGoal`
(`Assemble/GraphAgents/DirectedInViewOutside.lean`) after it, both by `rfl`; its theorems hold in
both. The `directed` half is unchanged.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents

/-- **The variant `directed` with the class of [Italiano2022Directed] Theorem 2.** -/
noncomputable def model_directed_outside : ModelWithClass :=
  composeDirectedOutside axes_directed familyGoal parts_directed.communication

/-- **The variant `directed_hop` with the class of [Italiano2022Directed] Theorem 2.** -/
noncomputable def model_directed_hop_outside : ModelWithClass where
  toModel := model_directed_hop
  outside := RootedUnreachable

/-- The model of `model_directed_outside` is the generated `model_directed`. -/
theorem model_directed_outside_toModel : model_directed_outside.toModel = model_directed := rfl

/-- The model of `model_directed_hop_outside` is the generated `model_directed_hop`. -/
theorem model_directed_hop_outside_toModel :
    model_directed_hop_outside.toModel = model_directed_hop := rfl

/-- The assumptions are those of the generated `model_directed`. -/
theorem model_directed_outside_assumptions :
    model_directed_outside.assumptions = model_directed.assumptions := rfl

/-- The assumptions are those of the generated `model_directed_hop`. -/
theorem model_directed_hop_outside_assumptions :
    model_directed_hop_outside.assumptions = model_directed_hop.assumptions := rfl

/-- **The class of `model_directed_outside` is not empty.** -/
theorem model_directed_outside_nonempty : ∃ w, model_directed_outside.outside w :=
  composeDirectedOutside_nonempty _ _ _

/-- **The class of `model_directed_hop_outside` is not empty.** -/
theorem model_directed_hop_outside_nonempty : ∃ w, model_directed_hop_outside.outside w :=
  ⟨rootedUnreachableWitness, rootedUnreachableWitness_mem⟩

/-- No instance of the class is admitted by `model_directed`: the class lies outside the family. -/
theorem model_directed_outside_not_admitted (alg : model_directed_outside.Algo)
    (w : model_directed_outside.World) (h : model_directed_outside.outside w) :
    ¬ model_directed_outside.admits alg w :=
  RootedUnreachable.not_instanceOk h

/-- No instance of the class is admitted by `model_directed_hop`. -/
theorem model_directed_hop_outside_not_admitted (alg : model_directed_hop_outside.Algo)
    (w : model_directed_hop_outside.World) (h : model_directed_hop_outside.outside w) :
    ¬ model_directed_hop_outside.admits alg w :=
  RootedUnreachable.not_instanceOk h

end MobilityMatters.Survey.Dispersion.Models
