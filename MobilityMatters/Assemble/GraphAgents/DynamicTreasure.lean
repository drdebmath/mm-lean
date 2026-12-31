module

public import MobilityMatters.Assemble.GraphAgents.DynamicGoal

@[expose] public section

/-!
# Treasure hunt on dynamic graphs: the any-agent hunter reading (hub task 1177)

| Source | Lean name | Status |
|---|---|---|
| Ayoubi2026Online, §3, p. 4 ("the first time any agent of k agents reaches T") | `DynGoal.treasureHuntAny` | DEFINED |
| Relation to the agent-0 reading of #383 | `treasureHuntAny_read_one`, `treasureHuntAny_holdsAt_one` (equal at `k = 1`); `treasureHuntAny_read_of_hunter`, `treasureHuntAny_holdsAt_of_hunter` (implied by agent 0) | PROVED |
| Model-level transfer | `composeUDynGoal_treasureHuntAny_of_hunter`, `composeUDynGoal_hunter_impossible_of_any` | PROVED |
| Model sanity (generic in the parts) | `treasureHuntAny_met`, `treasureHuntAny_not_all` | PROVED on admitted ring witnesses |

`DynGoal.treasureHunt` (`DynamicGoal.lean`) reads agent `0` only. [Ayoubi2026Online] §3 p. 4
measures "the first time any agent of k agents reaches T", so `treasureHuntAny` is met as soon as
some agent stands on the treasure node, and its time reading is the first round at which one does.
The any-agent goal is the weaker requirement (`treasureHuntAny_read_of_hunter`), so an impossibility
proved over it (no algorithm meets it) implies the agent-0 impossibility
(`composeUDynGoal_hunter_impossible_of_any`) and is the paper's statement. With one agent the two
readings agree (`treasureHuntAny_read_one`).

The model of treasure-hunt / `dynamic` that the coordinator 2b of this task composes is
`composeUDynGoal axes_dynamic familyGoal (dynamicsReading .oneInterval) parts_dynamic
DynGoal.treasureHuntAny` (plain dynamic engine of `Dynamic.lean`, uniform program, team in the
instance). The sanity facts below are stated for every parts record `X` and axes, like
`dynGoal_met`/`dynGoal_not_all`; the admission of the witnesses for the generated `parts_dynamic`
is discharged in the staged file `Survey/TreasureHunt/DynamicSanity.lean` (posted with the patch;
this file cannot import the treasure-hunt model, which will import it).

Witnesses: the ring `C_3` (`ComposeFacts.ring3PortGraph`; every round graph the full ring, which is
connected) with one agent at node `0`. The idle program finds a treasure at node `0`
(`treasureHuntAny_met`) and does not find a treasure at node `1` (`treasureHuntAny_not_all`). The
pair uses two treasure placements on the same ring rather than a moving finder for one placement:
with a single agent on a ring, the 1-interval adversary may delete, in every round, the edge the
agent asks to cross (the rest of the ring stays connected), so no program reaches a treasure away
from the start node. This remark is not formalised here; it is the one-agent case of the
impossibility that hub task #116 states ([Ayoubi2026Online] Theorem 1).
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions
open MobilityMatters.Specs

noncomputable section

/-! ## The any-agent hunter reading -/

/-- **Treasure hunt, any agent** ([Ayoubi2026Online] §3 p. 4): some agent of the team stands on
the treasure node at some round; the time reading is the first round by which one has. -/
def DynGoal.treasureHuntAny : DynGoal where
  read := fun _ w {_} _ _ pos => ∃ t, ∃ i, pos t i = w.treasure
  holdsAt := fun _ w {_} _ _ pos t => ∃ s ≤ t, ∃ i, pos s i = w.treasure

/-- With one agent, the any-agent reading is the agent-0 reading. -/
theorem treasureHuntAny_read_one (T : Family.Termination.Meaning) (w : GraphAgentInstance)
    (hk : 0 < 1) (G : ℕ → SimpleGraph (Fin w.n)) (pos : ℕ → Fin 1 → Fin w.n) :
    DynGoal.treasureHuntAny.read T w hk G pos ↔ DynGoal.treasureHunt.read T w hk G pos := by
  constructor
  · rintro ⟨t, i, h⟩
    refine ⟨t, ?_⟩
    show pos t ⟨0, hk⟩ = w.treasure
    rwa [Subsingleton.elim (⟨0, hk⟩ : Fin 1) i]
  · rintro ⟨t, h⟩
    exact ⟨t, ⟨0, hk⟩, h⟩

/-- With one agent, the any-agent time reading is the agent-0 time reading. -/
theorem treasureHuntAny_holdsAt_one (T : Family.Termination.Meaning) (w : GraphAgentInstance)
    (hk : 0 < 1) (G : ℕ → SimpleGraph (Fin w.n)) (pos : ℕ → Fin 1 → Fin w.n) (t : ℕ) :
    DynGoal.treasureHuntAny.holdsAt T w hk G pos t ↔
      DynGoal.treasureHunt.holdsAt T w hk G pos t := by
  constructor
  · rintro ⟨s, hs, i, h⟩
    exact ⟨s, hs, by rwa [Subsingleton.elim (⟨0, hk⟩ : Fin 1) i]⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, ⟨0, hk⟩, h⟩

/-- Agent 0 finding the treasure meets the any-agent goal: the any-agent goal is weaker. -/
theorem treasureHuntAny_read_of_hunter {T : Family.Termination.Meaning} {w : GraphAgentInstance}
    {k : ℕ} (hk : 0 < k) (G : ℕ → SimpleGraph (Fin w.n)) (pos : ℕ → Fin k → Fin w.n)
    (h : DynGoal.treasureHunt.read T w hk G pos) : DynGoal.treasureHuntAny.read T w hk G pos := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ⟨0, hk⟩, ht⟩

/-- Agent 0 on the treasure by round `t` meets the any-agent time reading at `t`. -/
theorem treasureHuntAny_holdsAt_of_hunter {T : Family.Termination.Meaning}
    {w : GraphAgentInstance} {k : ℕ} (hk : 0 < k) (G : ℕ → SimpleGraph (Fin w.n))
    (pos : ℕ → Fin k → Fin w.n) (t : ℕ) (h : DynGoal.treasureHunt.holdsAt T w hk G pos t) :
    DynGoal.treasureHuntAny.holdsAt T w hk G pos t := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, ⟨0, hk⟩, h⟩

/-- The task over the agent-0 reading implies the task over the any-agent reading. -/
theorem Parts.dynGoalTask_treasureHuntAny_of_hunter (X : Parts) (graphs : GraphReading)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : X.dynGoalTask graphs DynGoal.treasureHunt a w) :
    X.dynGoalTask graphs DynGoal.treasureHuntAny a w := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun h e hs he ho => treasureHuntAny_read_of_hunter _ _ _ (h3 h e hs he ho)⟩

/-- The admitted instances of the uniform dynamic goal model are the well-formed ones. -/
theorem composeUDynGoal_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (g : DynGoal) (u : X.UniformAlgo)
    (w : GraphAgentInstance) :
    (composeUDynGoal axes goal graphs X g).admits u w ↔ X.instanceOk axes w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes w) ↔ _
  rw [Nat.max_eq_right w.hteam]
  simp

/-- **Model-level transfer**: a program that solves an instance for the agent-0 reading solves it
for the any-agent reading; the admitted pairs are the same. -/
theorem composeUDynGoal_treasureHuntAny_of_hunter (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (u : X.UniformAlgo) (w : GraphAgentInstance)
    (h : (composeUDynGoal axes goal graphs X DynGoal.treasureHunt).Solves u w) :
    (composeUDynGoal axes goal graphs X DynGoal.treasureHuntAny).Solves u w :=
  Parts.dynGoalTask_treasureHuntAny_of_hunter X graphs _ w h

/-- **An impossibility over the any-agent reading is one over the agent-0 reading**: if no program
solves an admitted instance of a class for the any-agent goal, none solves it for agent 0. -/
theorem composeUDynGoal_hunter_impossible_of_any (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (C : GraphAgentInstance → Prop)
    (h : ∀ u w, (composeUDynGoal axes goal graphs X DynGoal.treasureHuntAny).admits u w → C w →
      ¬ (composeUDynGoal axes goal graphs X DynGoal.treasureHuntAny).Solves u w) :
    ∀ u w, (composeUDynGoal axes goal graphs X DynGoal.treasureHunt).admits u w → C w →
      ¬ (composeUDynGoal axes goal graphs X DynGoal.treasureHunt).Solves u w :=
  fun u w ha hc hs => h u w ha hc (composeUDynGoal_treasureHuntAny_of_hunter axes goal graphs X u w hs)

/-! ## Sanity witnesses: one agent on the ring `C_3` -/

/-- The ring `C_3` (ports of `ComposeFacts.ring3PortGraph`) with one agent at node `0` and the
treasure at node `t`. -/
def ringTreasure (t : Fin 3) : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := t

/-- The ring `C_3` is connected, so the constant run of round graphs is 1-interval connected. -/
theorem ringTreasure_connected (t : Fin 3) : (ringTreasure t).H.Connected := by
  change (⊤ : SimpleGraph (Fin 3)).Connected
  exact SimpleGraph.connected_top

/-- The base program of the idle uniform dynamic program is silent: it never writes to the board, by definition of the idle step (every output is `rfl`). -/
theorem idleDynUniform_base_silent : idleDynUniform.base.Silent := fun _ _ _ => rfl

/-- The idle uniform program (stays, keeps its memory), as an algorithm of every parts record. -/
def idleTreasureAlgo (X : Parts) : X.UniformAlgo :=
  ⟨idleDynUniform.base, fun _ => idleDynUniform_base_silent⟩

/-- The run of the idle program on the plain dynamic engine: every round graph is the footprint,
every agent is active, the boards are empty. -/
def idleDynRunP (X : Parts) (w : GraphAgentInstance) :
    DynRun (idleDynUniform.base.runAlgorithm w.team) w where
  conf := fun _ => X.dynInitialConf w (idleDynUniform.base.runProgram w.team)
    (Nat.max_eq_right w.hteam)
  sched := fun _ => Set.univ
  adv := fun _ => toDynEnvP w ⟨fun _ => 0, ()⟩

/-- The idle run `idleDynRunP X w` has no faults: in every round each agent, being active with the idle program, keeps its position, its light and its state, so the next configuration agrees with the current one. Proved from `dynSystem_step_full` and the step lemmas of `Common`. -/
theorem idleDynRunP_noFaults (X : Parts) (w : GraphAgentInstance) :
    Common.NoFaults (idleDynRunP X w) := by
  intro t
  let p := idleDynUniform.base.runProgram w.team
  intro (i : Fin p.agents)
  let c : Common.Configuration (graphAgentSystem w p) p.stateType :=
    X.dynInitialConf w p (Nat.max_eq_right w.hteam)
  refine Eq.trans ?_ (congrFun (dynSystem_step_full w p Set.univ ⟨fun _ => 0, ()⟩ c) i).symm
  have hi : i ∈ (Set.univ : Set (Fin p.agents)) := Set.mem_univ i
  have hcomp : (p.toAlgorithm w).compute (c i).2
      ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) =
      ((0 : Fin 1), (c i).1.2, (AgentAct.stay : AgentAct (Fin w.D))) := by
    simp only [GraphAgentProgram.toAlgorithm]
    rfl
  have hpos : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
      ⟨fun _ => 0, ()⟩ c i).1.1 = (c i).1.1 := by
    refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
    rw [hcomp]
    simp [graphAgentSystem, labelledAgentSystem]
  have hlight : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
      ⟨fun _ => 0, ()⟩ c i).1.2 = (c i).1.2 := by
    refine (Common.step_active_light _ _ _ _ _ hi).trans ?_
    rw [hcomp]
  have hstate : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
      ⟨fun _ => 0, ()⟩ c i).2 = (c i).2 := by
    refine (Common.step_active _ _ _ _ _ hi).trans ?_
    rw [hcomp]
    rfl
  exact (Prod.ext (Prod.ext hpos hlight) hstate).symm

/-- For an instance whose footprint graph `w.H` is connected, the idle run is an admissible execution of the plain dynamic engine under the 1-interval reading: no faults, constant footprint graphs, full scheduling, and every round graph is the connected footprint (`dynamicsReading_full`). -/
theorem idleDynRunP_ok (X : Parts) (w : GraphAgentInstance) (hH : w.H.Connected) :
    X.DynExecOk (dynamicsReading .oneInterval) w (idleDynRunP X w) :=
  ⟨idleDynRunP_noFaults X w, fun _ _ _ => rfl, fun _ => rfl, dynamicsReading_full _ w hH⟩

/-- **The model is not empty**: on the admitted ring with the treasure at the start node, the idle
program meets the any-agent goal (at round `0`). -/
theorem treasureHuntAny_met (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts)
    (hw : X.instanceOk axes (ringTreasure 0)) :
    let M := composeUDynGoal axes goal (dynamicsReading .oneInterval) X DynGoal.treasureHuntAny
    ∃ u : M.Algo, ∃ w : M.World, M.admits u w ∧ M.Solves u w := by
  dsimp only
  refine ⟨idleTreasureAlgo X, ringTreasure 0,
    (composeUDynGoal_admits _ _ _ _ _ _ _).2 hw, ?_⟩
  change X.dynGoalTask (dynamicsReading .oneInterval) DynGoal.treasureHuntAny
    (idleDynUniform.base.runAlgorithm (ringTreasure 0).team) (ringTreasure 0)
  refine ⟨Nat.max_eq_right (ringTreasure 0).hteam,
    ⟨runProgram_silent _ (fun _ => idleDynUniform_base_silent) _, ⟨0, ?_⟩⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  · intro h e _ he0 _
    refine ⟨0, ⟨0, Nat.le_max_left 1 _⟩, ?_⟩
    show (e.conf 0 _).1.1 = _
    rw [he0]
    rfl

/-- **The model is not trivial**: on the admitted ring with the treasure at node `1`, the idle
program does not meet the any-agent goal (the run whose every round graph is the ring). -/
theorem treasureHuntAny_not_all (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts)
    (hSync : X.timing = Model.Timing.Sync.meaning)
    (hw : X.instanceOk axes (ringTreasure 1)) :
    let M := composeUDynGoal axes goal (dynamicsReading .oneInterval) X DynGoal.treasureHuntAny
    ∃ u : M.Algo, ∃ w : M.World, M.admits u w ∧ ¬ M.Solves u w := by
  dsimp only
  refine ⟨idleTreasureAlgo X, ringTreasure 1,
    (composeUDynGoal_admits _ _ _ _ _ _ _).2 hw, ?_⟩
  change ¬ X.dynGoalTask (dynamicsReading .oneInterval) DynGoal.treasureHuntAny
    (idleDynUniform.base.runAlgorithm (ringTreasure 1).team) (ringTreasure 1)
  rintro ⟨_, _, h⟩
  obtain ⟨t, i, hi⟩ := h (Nat.max_eq_right (ringTreasure 1).hteam)
    (idleDynRunP X (ringTreasure 1)) (by rw [hSync]; exact fun _ => rfl) rfl
    (idleDynRunP_ok X _ (ringTreasure_connected 1))
  change (0 : Fin 3) = 1 at hi
  exact absurd hi (by decide)

#print axioms treasureHuntAny_read_one
#print axioms treasureHuntAny_holdsAt_one
#print axioms treasureHuntAny_read_of_hunter
#print axioms treasureHuntAny_holdsAt_of_hunter
#print axioms composeUDynGoal_hunter_impossible_of_any
#print axioms treasureHuntAny_met
#print axioms treasureHuntAny_not_all

end

end MobilityMatters.Assemble.GraphAgents.Compose
