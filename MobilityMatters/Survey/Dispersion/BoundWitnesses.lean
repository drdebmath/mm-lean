module

public import MobilityMatters.Formalization.Bound.Dispersion.Crash
public import MobilityMatters.Formalization.Bound.Dispersion.Silent
public import MobilityMatters.Formalization.Bound.Dispersion.StrongByzantine
public import MobilityMatters.Formalization.Bound.Dispersion.DynamicRing

@[expose] public section

/-!
# Non-vacuity witnesses of six held `dispersion` rows (repair 3; hub task 970)

Repair 3 of the formalisation audit (Lean commits edd89f4e, 64e4ee14) credits a row on a class
of instances only with a proof that the class has a member **admitted by the variant's model
for some program**: the generated statement `Claims.dispersion.<row>_at_model_inhabited`,
`∃ alg w, M.admits alg w ∧ Rooted w.start`
(`MobilityMatters/Formalization/Bound/Dispersion/<Variant>.lean`). For the six rows below the
class is the rooted starts, `MobilityMatters.Graphs.Rooted w.start`, over the models
`model_crash`, `model_silent`, `model_strong_byzantine` (team from the instance, uniform
programs) and `model_dynamic_ring` (programs with capabilities, `composeCap`).

The witness instance `ring3` is the ring of three nodes (the triangle `⊤` on `Fin 3`; port `0`
leads to the successor, port `1` to the predecessor, so the ports are chiral) with a team of
three agents, labels `0, 1, 2`, all on node `0`: a rooted start with `k = n`, connected,
2-regular, all agents good. It is admitted by each of the four models (`*_admits`): the count
`k ≤ n`, unique labels below the team, the arbitrary (static models) or ring (`dynamic_ring`)
topology, undirected edges, countable graph, anonymous nodes, the default label space, and for
`dynamic_ring` the chirality of the ports. The program is `idleProgram`, a one-state uniform
program that stays and reads no other agent (so it is admissible also under `communication =
none`, the silent variant); for `dynamic_ring` it is `CapProgram.ofUniform idleProgram`. The ring
instance of `RingTimeLowerLemmas.lean` is not imported: it would put the closure at 72 files,
over the budget of 60.

| Row (`Claims.dispersion.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_Chand2023FaultTolerant_crash_1_at_model_inhabited` | `obligation_Chand2023FaultTolerant_crash_1_at_model_inhabited` | PROVED |
| `obligation_Gorain2022Silent_silent_0_at_model_inhabited` | `obligation_Gorain2022Silent_silent_0_at_model_inhabited` | PROVED |
| `obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_inhabited` | `obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_inhabited` | PROVED |
| `obligation_Pattanayak2021Tolerating_crash_0_at_model_inhabited` | `obligation_Pattanayak2021Tolerating_crash_0_at_model_inhabited` | PROVED |
| `obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_at_model_inhabited` | `obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_at_model_inhabited` | PROVED |
| `obligation_optimal_time_dynamic_ring_at_model_inhabited` | `obligation_optimal_time_dynamic_ring_at_model_inhabited` | PROVED |

Scope: each theorem proves exactly the generated statement. The witness shows that the class
is not vacuous in the model (some program, some admitted instance with a rooted start); it says
nothing about whether `idleProgram` solves the instance (it does not).
-/

namespace MobilityMatters.Survey.Dispersion.BoundWitnesses

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-- The ring of three nodes: port `0` leads to the successor, port `1` to the predecessor. -/
def ring3PortGraph : PortGraph (Fin 3) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v q => if q.val = 0 then v + 1 else v - 1
  nbr_inj := by decide
  rev := fun _ q => if q.val = 0 then 1 else 0
  rev_valid := by decide
  rev_spec := by decide

/-- The ring of three nodes (the triangle) with three agents, labels `0, 1, 2`, all on node `0`
(a rooted start). -/
def ring3 : GraphAgentInstance where
  n := 3
  D := 2
  G := ring3PortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by
    intro v w
    rw [SimpleGraph.top_adj]
    revert v w
    decide
  team := 3
  hteam := by decide
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := 3
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

theorem ring3_rooted : MobilityMatters.Graphs.Rooted ring3.start :=
  fun _ _ => rfl

theorem ring3_connected : ring3.H.Connected := by
  show (⊤ : SimpleGraph (Fin 3)).Connected
  exact SimpleGraph.connected_top

theorem ring3_regular : letI := ring3.hAdj; ring3.H.IsRegularOfDegree 2 := by
  show (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2
  have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
  simpa using h

/-- The ports of `ring3` are chiral: leaving by the port `q`, an agent enters by `1 - q`. -/
theorem ring3_chiral : PortsChiral ring3 := by
  show ∀ (v : Fin 3) (q : Fin 2), q.val < 2 → (if q.val = 0 then (1 : Fin 2) else 0).val + q.val = 1
  decide

/-- `ring3` is well formed for parts whose count, ids, start, topology, team, size and node-id
meanings accept it; the other conditions hold for any parts. -/
theorem ring3_instanceOk (X : Compose.Parts) (axes : GraphAgentAxes)
    (hc : X.count.ok ring3.team ring3.n) (hi : X.ids.admits ring3.labels)
    (hin : X.initial.ok ring3.start) (ht : X.topology.ok ring3)
    (hteam : X.team.ok ring3.team ring3.n) (hg : X.graphSize.ok ring3)
    (hn : X.nodeIds.ok ring3) : X.instanceOk axes ring3 :=
  ⟨hc, hi, fun i => Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _),
    ⟨by decide, by decide, fun _ => rfl⟩, hin, ht, fun _ => ring3_connected,
    fun _ _ _ h => h.symm, hteam, hg, hn, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The idle uniform program: one state, it stays and reads no other agent. -/
def idleProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-! ## Admission in the four models -/

theorem crash_admits :
    Models.model_crash.admits ⟨idleProgram, fun _ _ _ _ => rfl⟩ ring3 :=
  ⟨(Nat.max_eq_right ring3.hteam).symm,
    ring3_instanceOk Models.parts_crash Models.axes_crash ⟨by decide, by decide⟩
      (fun _ _ h => Fin.val_injective h) trivial ring3_connected
      (show 1 ≤ ring3.team by decide) (inferInstance : Countable (Fin 3)) rfl⟩

theorem silent_admits :
    Models.model_silent.admits ⟨idleProgram, fun _ _ _ _ => rfl⟩ ring3 :=
  ⟨(Nat.max_eq_right ring3.hteam).symm,
    ring3_instanceOk Models.parts_silent Models.axes_silent ⟨by decide, by decide⟩
      (fun _ _ h => Fin.val_injective h) trivial ring3_connected
      (show 1 ≤ ring3.team by decide) (inferInstance : Countable (Fin 3)) rfl⟩

theorem strong_byzantine_admits :
    Models.model_strong_byzantine.admits ⟨idleProgram, fun _ _ _ _ => rfl⟩ ring3 :=
  ⟨(Nat.max_eq_right ring3.hteam).symm,
    ring3_instanceOk Models.parts_strong_byzantine Models.axes_strong_byzantine
      ⟨by decide, by decide⟩ (fun _ _ h => Fin.val_injective h) trivial ring3_connected
      (show 1 ≤ ring3.team by decide) (inferInstance : Countable (Fin 3)) rfl⟩

theorem dynamic_ring_admits :
    Models.model_dynamic_ring.admits (CapProgram.ofUniform idleProgram) ring3 :=
  ⟨ring3_instanceOk Models.parts_dynamic_ring Models.axes_dynamic_ring ⟨by decide, by decide⟩
      (fun _ _ h => Fin.val_injective h) trivial ⟨ring3_connected, ring3_regular⟩
      (show 1 ≤ ring3.team by decide) (inferInstance : Countable (Fin 3)) rfl,
    fun _ => ring3_chiral⟩

/-! ## The rows -/

theorem obligation_Chand2023FaultTolerant_crash_1_at_model_inhabited :
    Claims.dispersion.obligation_Chand2023FaultTolerant_crash_1_at_model_inhabited :=
  ⟨_, ring3, crash_admits, ring3_rooted⟩

theorem obligation_Pattanayak2021Tolerating_crash_0_at_model_inhabited :
    Claims.dispersion.obligation_Pattanayak2021Tolerating_crash_0_at_model_inhabited :=
  ⟨_, ring3, crash_admits, ring3_rooted⟩

theorem obligation_Gorain2022Silent_silent_0_at_model_inhabited :
    Claims.dispersion.obligation_Gorain2022Silent_silent_0_at_model_inhabited :=
  ⟨_, ring3, silent_admits, ring3_rooted⟩

theorem obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_inhabited :
    Claims.dispersion.obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_inhabited :=
  ⟨_, ring3, strong_byzantine_admits, ring3_rooted⟩

theorem obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_at_model_inhabited :
    Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_at_model_inhabited :=
  ⟨_, ring3, dynamic_ring_admits, ring3_rooted⟩

theorem obligation_optimal_time_dynamic_ring_at_model_inhabited :
    Claims.dispersion.obligation_optimal_time_dynamic_ring_at_model_inhabited :=
  ⟨_, ring3, dynamic_ring_admits, ring3_rooted⟩

end MobilityMatters.Survey.Dispersion.BoundWitnesses
