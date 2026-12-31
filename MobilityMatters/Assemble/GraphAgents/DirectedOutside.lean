module

public import MobilityMatters.Assemble.GraphAgents.Directed
public import MobilityMatters.Formalization.Framework.OutsideClass

@[expose] public section

/-!
# The directed model with the rooted, not strongly connected instances (task #43, step 2a)

NOT GENERATED. Additive (APPROVAL #43, 15 Nov 2026): `DirectedCore.lean`, `Directed.lean` and
`composeDirected` are unchanged.

[Italiano2022Directed] Theorem 2 (p. 4): "It may not always be possible to solve Dispersion on a
directed graph that is not strongly connected." Its proof places `n` robots on one node `u` of a
digraph with a node `v` not reachable from `u`. The directed engine admits only strongly
connected instances (`InstanceOk`), but its instances (`DInstance`), runs and goal
(`DispersedAt`) are defined on every port-labelled digraph. The class of the theorem,
`RootedUnreachable`, keeps every condition of `InstanceOk` except strong connectivity, and
strengthens `k ≤ n` to the proof's `k = n` (the survey's record omits it; APPROVAL #43):

* `k = n` agents;
* distinct identifiers from `[0, k + k²)`, as in `InstanceOk`;
* a **rooted** start: every agent on one node `u`;
* a node `v` **not reachable** from `u`.

`composeDirectedOutside` is `composeDirected` with this class; its `toModel` is
`composeDirected` itself (`composeDirectedOutside_toModel`, by `rfl`).
-/

namespace MobilityMatters.Assemble.DirectedAgents

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents

/-- **The class of [Italiano2022Directed] Theorem 2** (p. 4): `k = n` agents with distinct
identifiers from `[0, k + k²)`, all on one node `u`, from which some node `v` is not reachable.
Only strong connectivity is dropped from `InstanceOk` (and `k ≤ n` is strengthened to `k = n`). -/
def RootedUnreachable (w : DInstance) : Prop :=
  w.team = w.n ∧ Function.Injective w.labels ∧ (∀ i, w.labels i < w.team + w.team ^ 2) ∧
    ∃ u : Fin w.n, (∀ i, w.start i = u) ∧ ∃ v : Fin w.n, ¬ w.G.Reach u v

/-- **The directed model with the class of Theorem 2**: `composeDirected`, unchanged, with the
rooted instances from whose root some node is unreachable. -/
noncomputable def composeDirectedOutside (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning) : ModelWithClass where
  toModel := composeDirected axes goal communication
  outside := RootedUnreachable

/-- The model of `composeDirectedOutside` is `composeDirected`. -/
theorem composeDirectedOutside_toModel (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning) :
    (composeDirectedOutside axes goal communication).toModel =
      composeDirected axes goal communication := rfl

/-- The class of `composeDirectedOutside` is `RootedUnreachable`. -/
theorem composeDirectedOutside_outside (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning) (w : DInstance) :
    (composeDirectedOutside axes goal communication).outside w ↔ RootedUnreachable w := Iff.rfl

/-! ## The class is not empty -/

/-- The digraph on `Fin n` with no arc. -/
def DiGraph.empty (n : ℕ) : DiGraph n where
  deg _ := 0
  head _ p := p.elim0

/-- In the digraph with no arc, a node reaches only itself. -/
theorem DiGraph.empty_reach {n : ℕ} {u v : Fin n} (h : (DiGraph.empty n).Reach u v) : u = v := by
  induction h with
  | refl => rfl
  | step _ p _ _ _ => exact p.elim0

/-- **The witness**: two nodes and no arc, two agents with labels `0` and `1` on node `0`;
node `1` is not reachable from node `0`. -/
def rootedUnreachableWitness : DInstance where
  n := 2
  G := DiGraph.empty 2
  team := 2
  hteam := by decide
  start _ := 0
  labels i := i.val

/-- The witness `rootedUnreachableWitness` belongs to the class `RootedUnreachable`: it has `k = n = 2` agents, injective labels `0` and `1` below `2 + 2 ^ 2`, every agent starts on node `0`, and node `1` is not reachable from node `0` because the digraph has no arc (`DiGraph.empty_reach`). -/
theorem rootedUnreachableWitness_mem : RootedUnreachable rootedUnreachableWitness := by
  refine ⟨rfl, fun i j h => Fin.ext h, fun i => ?_, (0 : Fin 2), fun _ => rfl, (1 : Fin 2), fun h => ?_⟩
  · show i.val < 2 + 2 ^ 2
    have := i.isLt
    change i.val < 2 at this
    omega
  · exact absurd (DiGraph.empty_reach (n := 2) h) (by decide)

/-- **The class of Theorem 2 is not empty**, in every `composeDirectedOutside` model. -/
theorem composeDirectedOutside_nonempty (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (communication : GraphAgents.Assumptions.Model.Communication.Meaning) :
    ∃ w, (composeDirectedOutside axes goal communication).outside w :=
  ⟨rootedUnreachableWitness, rootedUnreachableWitness_mem⟩

/-- **The class lies outside the admitted instances**: no instance of `RootedUnreachable` is
strongly connected, so `InstanceOk` fails on it (the class is genuinely outside the family). -/
theorem RootedUnreachable.not_instanceOk {w : DInstance} (h : RootedUnreachable w) :
    ¬ InstanceOk w := by
  obtain ⟨-, -, -, u, -, v, hv⟩ := h
  exact fun hok => hv (hok.1 u v)

end MobilityMatters.Assemble.DirectedAgents
