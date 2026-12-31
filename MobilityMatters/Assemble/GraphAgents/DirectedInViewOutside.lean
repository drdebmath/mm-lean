module

public import MobilityMatters.Assemble.GraphAgents.DirectedInView
public import MobilityMatters.Assemble.GraphAgents.DirectedOutside
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop

@[expose] public section

/-!
# The in-view directed model with the class of [Italiano2022Directed] Theorem 2

NOT GENERATED (hub task #3099, prerequisite of the #1176 generator 2b). Additive leaf next to
`DirectedInView.lean`; `DirectedCore.lean`, `DirectedOutside.lean` and `DirectedInView.lean` are
unchanged.

After the #1176 2b, `model_directed_hop` is `composeDirectedInView` (programs `DInProgram`, which
also read the registers on occupied in-neighbours). This file gives that engine the companions the
consumers of `model_directed_hop` used from the outgoing-only engine:

| Lean | reading | Status |
|---|---|---|
| `composeDirectedInViewOutside` | the 1-hop `composeDirectedInView` with the class `RootedUnreachable` of Theorem 2 (p. 4) | DEFINED |
| `composeDirectedInViewOutside_toModel`, `_outside` | its model and its class | PROVED (`rfl`) |
| `composeDirectedInViewOutside_nonempty` | the class has an instance | PROVED |
| `composeDirectedInViewOutside_not_admitted` | no instance of the class is admitted (1-hop) | PROVED |
| `InView.dTime_ge` | a lower bound on every dispersion round bounds `InView.dTime` | PROVED |
| `InView.log2_team_le_dBits` | the identifier charge: every in-view program is charged `≥ log₂ k` bits | PROVED |

The identifier charge of `InView.dBits` is the same `Nat.clog 2 (k + k²)` as in `dBits`
(`DirectedCore.lean`), so the `Ω(log k)` memory row keeps its reading.
-/

namespace MobilityMatters.Assemble.DirectedAgents

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal)

/-- **The in-view directed model with the class of Theorem 2**: the 1-hop `composeDirectedInView`
(communication `h-hop`, the only one with incoming visibility), unchanged, with the rooted
instances from whose root some node is unreachable. -/
noncomputable def composeDirectedInViewOutside (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    ModelWithClass where
  toModel := composeDirectedInView axes goal GraphAgents.Assumptions.Model.Communication.HHop.meaning
  outside := RootedUnreachable

/-- The model of `composeDirectedInViewOutside` is the 1-hop `composeDirectedInView`. -/
theorem composeDirectedInViewOutside_toModel (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (composeDirectedInViewOutside axes goal).toModel =
      composeDirectedInView axes goal GraphAgents.Assumptions.Model.Communication.HHop.meaning :=
  rfl

/-- The class of `composeDirectedInViewOutside` is `RootedUnreachable`. -/
theorem composeDirectedInViewOutside_outside (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (w : DInstance) : (composeDirectedInViewOutside axes goal).outside w ↔ RootedUnreachable w :=
  Iff.rfl

/-- **The class is not empty**. -/
theorem composeDirectedInViewOutside_nonempty (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    ∃ w, (composeDirectedInViewOutside axes goal).outside w :=
  ⟨rootedUnreachableWitness, rootedUnreachableWitness_mem⟩

/-- **The class lies outside the admitted instances**: they are not strongly connected, so
`InstanceOk` fails. -/
theorem composeDirectedInViewOutside_not_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (alg : (composeDirectedInViewOutside axes goal).Algo)
    (w : (composeDirectedInViewOutside axes goal).World)
    (h : (composeDirectedInViewOutside axes goal).outside w) :
    ¬ (composeDirectedInViewOutside axes goal).admits alg w :=
  RootedUnreachable.not_instanceOk h

namespace InView

/-- A lower bound on every round at which the run is dispersed bounds `dTime`, when the run
disperses at all. -/
theorem dTime_ge {alg : DInProgram} {w : DInstance} (hb : ∃ T, DTimeBound alg w T)
    {t₀ : ℕ} (hlate : ∀ t, DispersedAt alg w t → t₀ ≤ t) : t₀ ≤ dTime alg w := by
  classical
  unfold dTime
  rw [dite_eq_left hb]
  obtain ⟨t, ht, hd⟩ := Nat.find_spec hb
  exact (hlate t hd).trans ht

/-- **The identifier charge**: every in-view program, solving or not, is charged at least
`log₂ k` bits, since `Nat.log2 k ≤ Nat.clog 2 k ≤ Nat.clog 2 (k + k²)`. -/
theorem log2_team_le_dBits (alg : DInProgram) (w : DInstance) :
    Nat.log2 w.team ≤ dBits alg w := by
  unfold dBits
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_clog 2 w.team).trans (Nat.clog_mono_right 2 (Nat.le_add_right _ _))

end InView

end MobilityMatters.Assemble.DirectedAgents

#print axioms MobilityMatters.Assemble.DirectedAgents.composeDirectedInViewOutside_not_admitted
#print axioms MobilityMatters.Assemble.DirectedAgents.InView.log2_team_le_dBits
