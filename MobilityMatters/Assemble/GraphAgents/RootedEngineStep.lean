module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.GraphDFS.RootedMIS
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# The engine step of the rooted MDS/MIS program (shared by `MdsAgents.RootedBridge` and `MisAgents.Rows.RootedRemaining`)

Declarations that depend only on the program `RootedProgram.mdsProgram` and not on the model
(`parts_no_knowledge` or `parts_rooted`): the engine algorithm and its executions, the view
`eView`/`eO`, `engine_step` (one engine round follows `rule`), `port_adj`, `ports_connected`,
`fin_surjective` and the entry-port narrowing `smallEntry`. Moved here once by hub task 6493.

| source | Lean name | status |
|---|---|---|
| engine step of the rooted program | `engine_step` | PROVED |
| view of co-located memories | `mem_eO` | PROVED |
-/

namespace MobilityMatters.Survey.MdsAgents.RootedEngineStep

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MdsAgents.RootedProgram

/-- The engine algorithm of `mdsProgram` for the team of the instance `w`; the executions below are runs of this algorithm. -/
noncomputable def bridgeAlgorithm (w : GraphAgentInstance) : GraphAgentAlgorithm :=
  mdsProgram.runAlgorithm w.team

/-- An execution of `bridgeAlgorithm w` on the instance `w` in the graph-agent engine. -/
abbrev BridgeExecution (w : GraphAgentInstance) :=
  GraphAgentExecution (bridgeAlgorithm w) w

/-- The node of agent `i` at round `t` of the execution `e` (first component of its configuration). -/
noncomputable def ePos {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) : Fin w.n :=
  (e.conf t i).1.1

/-- The memory (the program's state, of type `Mem w.D`) of agent `i` at round `t` of the execution `e`. -/
noncomputable def eLt {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) : Mem w.D :=
  (e.conf t i).1.2

open MobilityMatters.Graphs.AgentsRound in
/-- The view (snapshot) that agent `i` receives at round `t` of `e`: what the engine's `look` returns for the adversary choice `e.adv t` and the current positions. -/
noncomputable def eView {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) :
    AgentSnap (Fin (bridgeAlgorithm w).program.agents) (Mem w.D) (Fin w.D) ℕ ℕ :=
  (graphAgentSystem w (bridgeAlgorithm w).program).look
    (e.adv t) (fun j => (e.conf t j).1) i

/-- The multiset of memories of the other agents co-located with agent `i` at round `t`, read from its view with `collapseView`. -/
noncomputable def eO {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) : Multiset (Mem w.D) :=
  (collapseView (eView e t i)).others

open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound in
/-- In `graphAgentSystem`, agent `i` sees the light `m` of agent `a` exactly when `a ≠ i`, `a` stands on the node of `i` and carries `m` (co-located lights are visible). -/
theorem other_light {w : GraphAgentInstance} (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs <;> simp_all
  exact Option.some_inj

/-- Membership in `eO e t i`: `m` is in it exactly when some agent `a ≠ i` is at the same node as `i` at round `t` and has memory `m`. -/
theorem mem_eO {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) (m : Mem w.D) :
    m ∈ eO e t i ↔ ∃ a, a ≠ i ∧ ePos e t a = ePos e t i ∧ eLt e t a = m := by
  unfold eO collapseView
  simp only [Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and, id]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, hx⟩
    rw [hx] at ha
    exact ⟨a, (other_light (bridgeAlgorithm w).program _ _ i a m).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ⟨a, (other_light (bridgeAlgorithm w).program _ _ i a m).mpr ha⟩, rfl⟩

/-- `exploreStep` never changes the label of the agent's memory. -/
theorem explore_label (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D)
    (par : Option (Fin D)) :
    (exploreStep D deg arr me par).1.label = me.label := by
  unfold exploreStep
  split
  · split <;> rfl
  · rfl

/-- The rule `rule` of the MDS program never changes the label of the agent's memory, whatever its role (probe, explore, wait, check, away, black, white). -/
theorem rule_label (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D)
    (O : Multiset (Mem D)) :
    (rule D deg arr me O).1.label = me.label := by
  cases h : role me with
  | probe =>
    simp only [rule, h]
    split <;> split <;> rfl
  | explore =>
    simp only [rule, h]
    split <;> first | rfl | apply explore_label
  | wait =>
    simp only [rule, h]
    split <;> first | rfl | apply explore_label
  | check b =>
    simp only [rule, h]
    split <;> rfl
  | away b =>
    simp only [rule, h]
    split <;> rfl
  | black => simp [rule, h]
  | white => simp [rule, h]

/-- If a memory already has the label `l`, then overwriting its label with `l` leaves it unchanged. -/
theorem update_same_label {D : ℕ} (m : Mem D) (l : Option ℕ)
    (h : m.label = l) : ({ m with label := l } : Mem D) = m := by
  subst l
  cases m
  rfl

/-- One engine step of a scheduled agent that follows the step relation: its next node is `moveTo` the port chosen by `rule`, and its next memory is the memory returned by `rule` (the label is kept, by `rule_label` and `update_same_label`). Here `rule` is applied to the degree, the reverse-port map, the agent's memory and `eO`. -/
theorem engine_step {w : GraphAgentInstance} (e : BridgeExecution w) (t : ℕ)
    (i : Fin (bridgeAlgorithm w).program.agents) (ha : i ∈ e.sched t)
    (hf : e.FollowsStep t i) :
    ePos e (t + 1) i = MobilityMatters.Survey.Dispersion.UniformRotor.moveTo (w.G.mask) (ePos e t i)
      (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i) (eO e t i)).2 ∧
    eLt e (t + 1) i =
      (rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i) (eO e t i)).1 := by
  let result :=
    rule w.D (w.G.degree (ePos e t i)) ((w.G.mask).rev (ePos e t i)) (eLt e t i) (eO e t i)
  unfold MobilityMatters.Common.RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (bridgeAlgorithm w).program).move
          (e.adv t) (fun j => (e.conf t j).1) i result.2,
        ({ result.1 with label := (eLt e t i).label } : Mem w.D)), (e.conf t i).2) := by
    rw [hf, MobilityMatters.Common.step]
    simp only [ha, ↓reduceIte]
    rfl
  constructor
  · change (e.conf (t + 1) i).1.1 = MobilityMatters.Survey.Dispersion.UniformRotor.moveTo (w.G.mask) (ePos e t i) result.2
    rw [hs]
    generalize result.2 = act
    cases act <;> rfl
  · change (e.conf (t + 1) i).1.2 = result.1
    rw [hs]
    exact update_same_label result.1 _ (rule_label _ _ _ _ _)

/-- Adjacency in the instance graph `w.H` is the same as port adjacency `PAdj` of the masked port-labelled graph `w.G.mask` (the compatibility field of the instance; masking changes no valid port). -/
theorem port_adj (w : GraphAgentInstance) (u v : Fin w.n) :
    w.H.Adj u v ↔ MobilityMatters.Survey.Dispersion.UniformRotor.PAdj (w.G.mask) u v := by
  rw [w.compat u v]
  exact exists_congr fun p => and_congr_right fun hp => by simp [MobilityMatters.Graphs.AgentsRound.PortGraph.mask, hp]

/-- If `w.H` is connected, any node is reachable from any other by a chain of port-adjacency steps. -/
theorem ports_connected (w : GraphAgentInstance) (hc : w.H.Connected)
    (u v : Fin w.n) :
    Relation.ReflTransGen (MobilityMatters.Survey.Dispersion.UniformRotor.PAdj (w.G.mask)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact .refl
  | cons ha _ ih => exact .head ((port_adj w _ _).mp ha) ih

/-- An injective map between `Fin a` and `Fin b` with `a = b` is surjective. -/
theorem fin_surjective {a b : ℕ} (h : a = b) {f : Fin a → Fin b}
    (hf : Function.Injective f) : Function.Surjective f := by
  subst b
  exact Finite.injective_iff_surjective.mp hf

/-- Mapping the port values `Fin D → ℕ` over an optional port is injective. -/
theorem entry_values_injective (D : ℕ) :
    Function.Injective (Option.map (Fin.val : Fin D → ℕ)) := by
  intro x y h
  cases x with
  | none => cases y <;> simp_all
  | some a =>
    cases y with
    | none => simp at h
    | some b => exact congrArg some (Fin.ext (Option.some.inj h))

/-- Re-types an optional port `o : Option (Fin D)`, all of whose values are below `n`, as an optional element of `Fin n`. -/
def smallEntry {D n : ℕ} (o : Option (Fin D))
    (h : ∀ q, o = some q → q.val < n) : Option (Fin n) :=
  match o with
  | none => none
  | some q => some ⟨q.val, h q rfl⟩

/-- `smallEntry` keeps the numerical value of the optional port. -/
theorem smallEntry_val {D n : ℕ} (o : Option (Fin D))
    (h : ∀ q, o = some q → q.val < n) :
    (smallEntry o h).map Fin.val = o.map Fin.val := by
  cases o <;> rfl

end MobilityMatters.Survey.MdsAgents.RootedEngineStep
