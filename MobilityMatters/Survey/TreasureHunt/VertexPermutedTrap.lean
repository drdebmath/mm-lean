module

public import MobilityMatters.Survey.TreasureHunt.Models.Dynamic
public import MobilityMatters.Assemble.GraphAgents.DynamicTreasure

@[expose] public section

/-!
# [Ayoubi2026Online] Theorem 1 (TrapIn adversary) on the 1-interval dynamic treasure-hunt model (hub task 116)

| Source | Lean name | Status |
|---|---|---|
| Ayoubi2026Online, Thm 1, p. 6 (deterministic agents, `k` agents at one node, `1 ≤ k ≤ n - 3`) | `lb_questionOnT` (restated row, class `ayoubiClass`), `lb_inhabited` | PROVED over `modelDyn` (see below) |
| the same, unrestricted row as generated today (`Question M finite finite finite finite`) | `lb_question` | PROVED over `modelDyn` |
| engine-level adversary (every complete-footprint instance with `k + 2 ≤ n`, no agent on the treasure) | `trap_not_solves` | PROVED |
| Ayoubi2026Online, Thm 1, randomized agents | none | NOT FORMALISED (the engine's programs are deterministic) |

**The model.** `modelDyn` is `composeUDynGoal axes_dynamic familyGoal (dynamicsReading .oneInterval)
parts_dynamic DynGoal.treasureHuntAny`: the model that the coordinator 2b of hub task 1177 makes
`model_dynamic` (posted patch to `scripts/generate_models.py`; at the time of writing the generated
`model_dynamic` is still the static `Compose.compose`).  Once that 2b lands, `model_dynamic` is
`modelDyn` by `rfl` and the rows bind as `lb_questionOnT`/`lb_question`.  Until then the rows of
`Formalization/Claims/TreasureHunt/Dynamic.lean` are not proved over the generated model.

**The adversary** (TrapIn, adapted to the engine).  The engine's agents walk on the ports of the
instance's port graph; a move whose edge is absent from the round's snapshot is blocked; the
1-interval reading admits every connected spanning subgraph of the footprint `H`.  On `H = ⊤`, in
each round the adversary shows the star centred at a node that is neither the treasure nor occupied
(it exists when `k + 2 ≤ n`; the paper's `k ≤ n - 3` is the bound for ring snapshots).  An agent
then either stays or moves to the centre, so no agent ever reaches the treasure (`trap_avoids`).
The run is synchronous, fault-free, with empty boards (`trapRun_ok`).

**Deviations, declared.**
* The snapshots are stars, not vertex-permuted rings: the model's 1-interval adversary is the
  class of all connected spanning subgraphs, larger than VP rings, so the formal statement does
  not say "even when every snapshot is a ring" (Thm 1's strengthening).
* The agents see what the engine shows (co-located agents, own port data, node board), less than
  the paper's agents (full snapshot, chirality, node labels): the impossibility is for these agents.
* The goal is the paper's ("any agent reaches T", §3 p. 4: `DynGoal.treasureHuntAny`).
* `QuestionOnT` asks for one failing instance of the class per algorithm; the witness is `K_4`,
  one agent at node `0`, treasure at node `3` (`k4Treasure`), and `trap_not_solves` gives the
  failure on every complete-footprint instance of the class.
-/

namespace MobilityMatters.Survey.TreasureHunt.VertexPermutedTrap

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.TreasureHunt.Models

noncomputable section

/-- The star on `Fin n` centred at `c`. -/
def starGraph {n : ℕ} (c : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun x _ => x = c)

/-- Adjacency in `starGraph c`: `x` and `y` are adjacent exactly when they are distinct and one of them is the centre `c`. -/
theorem starGraph_adj {n : ℕ} {c x y : Fin n} :
    (starGraph c).Adj x y ↔ x ≠ y ∧ (x = c ∨ y = c) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The star `starGraph c` on `Fin n` is connected: every node is reachable from the centre `c`, hence any two nodes are joined through `c`. -/
theorem starGraph_connected {n : ℕ} (c : Fin n) : (starGraph c).Connected := by
  have : Nonempty (Fin n) := ⟨c⟩
  have hc : ∀ x, (starGraph c).Reachable x c := by
    intro x
    by_cases h : x = c
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (starGraph_adj.2 ⟨h, Or.inr rfl⟩)
  exact SimpleGraph.Connected.mk (fun x y => (hc x).trans (hc y).symm)

/-- If the map `f` sends `Fin m` into `Fin n` and `m + 2 ≤ n`, then some node `v` differs from `T` and is not in the image of `f`. -/
theorem exists_free {m n : ℕ} (f : Fin m → Fin n) (T : Fin n) (h : m + 2 ≤ n) :
    ∃ v, v ≠ T ∧ ∀ i, f i ≠ v := by
  classical
  by_contra hne
  push Not at hne
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ insert T (Finset.univ.image f) := by
    intro v _
    by_cases hv : v = T
    · simp [hv]
    · obtain ⟨i, hi⟩ := hne v hv
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le T (Finset.univ.image f)
  have h3 : (Finset.univ.image f).card ≤ m := Finset.card_image_le.trans (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- Under `hvalid` (every port `q` is below the degree of every node) and `hb` (the move `a` from `(cc i).1` is not blocked in `G'`), the move of agent `i` under `a` either stays at `(cc i).1` or lands on a node adjacent to `(cc i).1` in `G'`. -/
theorem gmove_cases (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env0 : AgentEnv (Fin w.n) ℕ Unit)
    (cc : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (G' : SimpleGraph (Fin w.n)) (a : AgentAct (Fin w.D))
    (hvalid : ∀ v (q : Fin w.D), q.val < w.G.degree v)
    (hb : ¬ dynMoveBlocked w G' (cc i).1 a) :
    ((graphAgentSystem w p).move env0 cc i a : Fin w.n) = (cc i).1 ∨
      G'.Adj (cc i).1 ((graphAgentSystem w p).move env0 cc i a) := by
  cases a with
  | stay => left; rfl
  | terminate => left; rfl
  | leave q =>
    right
    have hmv : (graphAgentSystem w p).move env0 cc i (.leave q) = w.G.nbr (cc i).1 q :=
      if_pos (hvalid _ q)
    rw [hmv]
    by_contra hn
    exact hb ⟨hvalid _ q, hn⟩

/-- One round of the plain dynamic engine moves an agent at most along one edge of the round
graph (all ports valid). -/
theorem dynStep_pos (w : GraphAgentInstance) (p : GraphAgentProgram) (A : Set (Fin p.agents))
    (env : AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)))
    (c : Common.Configuration (dynSystem w p) p.stateType) (i : Fin p.agents)
    (hvalid : ∀ v (q : Fin w.D), q.val < w.G.degree v) :
    (Common.step (dynSystem w p) (dynAlgorithm p w) A env c i).1.1 = (c i).1.1 ∨
      env.extra.Adj (c i).1.1 (Common.step (dynSystem w p) (dynAlgorithm p w) A env c i).1.1 := by
  classical
  by_cases hi : i ∈ A
  · rw [Common.step_active_position (dynSystem w p) (dynAlgorithm p w) A env c hi]
    generalize ((dynAlgorithm p w).compute (c i).2
      ((dynSystem w p).look env (fun j => (c j).1) i)).2.2 = a
    generalize hm : (dynSystem w p).move env (fun j => (c j).1) i a = m
    have hm' : (if dynMoveBlocked w env.extra (c i).1.1 a then (c i).1.1
        else (graphAgentSystem w p).move ⟨env.board, ()⟩ (fun j => (c j).1) i a) = m := hm
    rcases em (dynMoveBlocked w env.extra (c i).1.1 a) with hb | hb
    · left
      exact hm'.symm.trans (ite_eq_left hb)
    · have hm2 : m = (graphAgentSystem w p).move ⟨env.board, ()⟩ (fun j => (c j).1) i a :=
        hm'.symm.trans (ite_eq_right hb)
      rw [hm2]
      exact gmove_cases w p ⟨env.board, ()⟩ (fun j => (c j).1) i env.extra a hvalid hb
  · left
    rw [Common.step_inactive (dynSystem w p) (dynAlgorithm p w) A env c hi]

/-- The adversary's centre: a node that is not the treasure and holds no agent. -/
def trapCenter (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : Common.Configuration (dynSystem w p) p.stateType) : Fin w.n := by
  classical
  exact if h : ∃ v : Fin w.n, v ≠ w.treasure ∧ ∀ i, (c i).1.1 ≠ v then Classical.choose h
    else w.treasure

/-- If `p.agents + 2 ≤ w.n`, then `trapCenter w p c` is neither the treasure `w.treasure` nor the position `(c i).1.1` of any agent `i`. -/
theorem trapCenter_spec (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : Common.Configuration (dynSystem w p) p.stateType) (h : p.agents + 2 ≤ w.n) :
    trapCenter w p c ≠ w.treasure ∧ ∀ i, (c i).1.1 ≠ trapCenter w p c := by
  classical
  have hex : ∃ v : Fin w.n, v ≠ w.treasure ∧ ∀ i, (c i).1.1 ≠ v :=
    exists_free (fun i => (c i).1.1) w.treasure h
  unfold trapCenter
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- The adversary's choice: empty boards, the star centred at `c`. -/
def trapEnv (w : GraphAgentInstance) (c : Fin w.n) :
    AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)) :=
  ⟨fun _ => 0, starGraph c⟩

/-- The configurations of the trapping run. -/
def trapConf (X : Parts) (w : GraphAgentInstance) (a : GraphAgentAlgorithm)
    (h : a.program.agents = w.team) :
    ℕ → Common.Configuration (dynSystem w a.program) a.program.stateType
  | 0 => X.dynInitialConf w a.program h
  | t + 1 => Common.step (dynSystem w a.program) (dynAlgorithm a.program w) Set.univ
      (trapEnv w (trapCenter w a.program (trapConf X w a h t))) (trapConf X w a h t)

/-- **The trapping run**: synchronous, every snapshot a star whose centre holds no agent and is
not the treasure. -/
def trapRun (X : Parts) (w : GraphAgentInstance) (a : GraphAgentAlgorithm)
    (h : a.program.agents = w.team) : DynRun a w where
  conf := trapConf X w a h
  sched := fun _ => Set.univ
  adv := fun t => trapEnv w (trapCenter w a.program (trapConf X w a h t))

/-- If the footprint is complete (`w.H = ⊤`), then `trapRun X w a h` is an execution of the plain 1-interval dynamic engine: each round's star snapshot is contained in `w.H` and is connected. -/
theorem trapRun_ok (X : Parts) (w : GraphAgentInstance) (a : GraphAgentAlgorithm)
    (h : a.program.agents = w.team) (hH : w.H = ⊤) :
    X.DynExecOk (dynamicsReading .oneInterval) w (trapRun X w a h) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
  show (∀ t, starGraph _ ≤ w.H) ∧ ∀ t, (starGraph _).Connected
  exact ⟨fun _ => hH ▸ le_top, fun _ => starGraph_connected _⟩

/-- Under `hvalid`, `hstart` (no agent starts on `w.treasure`) and `hsize` (`w.team + 2 ≤ w.n`), no agent is ever on the treasure in `trapConf X w a h`, at any time `t`. -/
theorem trap_avoids (X : Parts) (w : GraphAgentInstance) (a : GraphAgentAlgorithm)
    (h : a.program.agents = w.team)
    (hvalid : ∀ v (q : Fin w.D), q.val < w.G.degree v)
    (hstart : ∀ i, w.start i ≠ w.treasure) (hsize : w.team + 2 ≤ w.n) :
    ∀ t i, (trapConf X w a h t i).1.1 ≠ w.treasure := by
  intro t
  induction t with
  | zero => intro i; exact hstart _
  | succ t ih =>
    intro i
    obtain ⟨hcT, hcfree⟩ := trapCenter_spec w a.program (trapConf X w a h t) (h ▸ hsize)
    rcases dynStep_pos w a.program Set.univ (trapEnv w (trapCenter w a.program (trapConf X w a h t)))
      (trapConf X w a h t) i hvalid with heq | hadj
    · show (Common.step _ _ _ _ _ i).1.1 ≠ _
      rw [heq]; exact ih i
    · show (Common.step _ _ _ _ _ i).1.1 ≠ _
      rcases (starGraph_adj.1 hadj).2 with hc | hc
      · exact absurd hc (hcfree i)
      · rw [hc]; exact hcT

/-- **The TrapIn adversary, engine level**: on an instance with a complete footprint, all ports
valid, no agent starting on the treasure and `team + 2 ≤ n`, no program meets the any-agent
treasure goal of the plain 1-interval dynamic engine (synchronous timing). -/
theorem trap_not_solves (X : Parts) (hSync : X.timing = Model.Timing.Sync.meaning)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (hH : w.H = ⊤)
    (hvalid : ∀ v (q : Fin w.D), q.val < w.G.degree v)
    (hstart : ∀ i, w.start i ≠ w.treasure) (hsize : w.team + 2 ≤ w.n) :
    ¬ X.dynGoalTask (dynamicsReading .oneInterval) DynGoal.treasureHuntAny a w := by
  rintro ⟨h, -, hall⟩
  obtain ⟨t, i, hti⟩ := hall h (trapRun X w a h) (by rw [hSync]; exact fun _ => rfl) rfl
    (trapRun_ok X w a h hH)
  exact trap_avoids X w a h hvalid hstart hsize t i hti

/-! ## The witness: `K_4`, one agent at node `0`, the treasure at node `3` -/

/-- The complete port graph on `Fin 4` with degree `3` at every node: port `p` at node `v` leads to `(v.val + p.val + 1) % 4`, with reverse port `2 - p.val`. -/
def k4PortGraph : PortGraph (Fin 4) 3 where
  degree := fun _ => 3
  degree_le := fun _ => le_rfl
  nbr := fun v p => ⟨(v.val + p.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  nbr_inj := by decide
  rev := fun _ p => ⟨2 - p.val, by omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- The witness instance: `n = 4`, `D = 3`, port graph `k4PortGraph`, complete footprint `H = ⊤`, one agent (`team = 1`) starting at node `0`, all labels and weights `0`, and the treasure at node `3`. -/
def k4Treasure : GraphAgentInstance where
  n := 4
  D := 3
  G := k4PortGraph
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
  treasure := 3

/-- The footprint `k4Treasure.H`, which is the complete graph `⊤` on `Fin 4`, is connected. -/
theorem k4Treasure_connected : k4Treasure.H.Connected := by
  change (⊤ : SimpleGraph (Fin 4)).Connected
  exact SimpleGraph.connected_top

/-- `k4Treasure` is an admitted instance of the dynamic treasure-hunt parts: `parts_dynamic.instanceOk axes_dynamic k4Treasure`. -/
theorem k4TreasureAdmitted : parts_dynamic.instanceOk axes_dynamic k4Treasure :=
  ⟨k4Treasure.hteam, trivial, fun _ => Nat.one_pos, ⟨le_rfl, le_rfl, fun _ => rfl⟩,
    trivial, k4Treasure_connected, fun _ => k4Treasure_connected, fun _ _ _ h => h.symm,
    k4Treasure.hteam, ComposeFacts.finite_ok _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The class of [Ayoubi2026Online] Theorem 1: all agents start at one node, `k ≤ n - 3`
(`1 ≤ k` is `GraphAgentInstance.hteam`). -/
def ayoubiClass (w : GraphAgentInstance) : Prop :=
  (∀ i j, w.start i = w.start j) ∧ w.team + 3 ≤ w.n

/-- The model of treasure-hunt / `dynamic` after the #1177 2b (see the module docstring). -/
abbrev modelDyn : Model :=
  composeUDynGoal axes_dynamic familyGoal (dynamicsReading .oneInterval) parts_dynamic
    DynGoal.treasureHuntAny

/-- No algorithm `u` of `modelDyn` solves `modelDyn` on the witness instance `k4Treasure`. -/
theorem k4_not_solves (u : modelDyn.Algo) : ¬ modelDyn.Solves u k4Treasure :=
  trap_not_solves parts_dynamic rfl _ k4Treasure rfl (fun _ q => q.isLt)
    (fun _ => show (0 : Fin 4) ≠ 3 by decide)
    (by decide)

/-- **[Ayoubi2026Online] Theorem 1, deterministic part**, as the restated row: no uniform program
finds the treasure on every admitted instance of the class. -/
theorem lb_questionOnT :
    QuestionOnT modelDyn ayoubiClass Bound.finite Bound.finite Bound.finite Bound.finite :=
  QuestionOnT.of_forall fun u _ _ =>
    ⟨k4Treasure, ⟨(composeUDynGoal_admits _ _ _ _ _ u _).2 k4TreasureAdmitted, trivial⟩,
      ⟨fun _ _ => rfl, le_rfl⟩, k4_not_solves u⟩

theorem lb_inhabited : QuestionOnT.Inhabited modelDyn ayoubiClass Bound.finite :=
  ⟨idleTreasureAlgo parts_dynamic, 0, k4Treasure,
    ⟨(composeUDynGoal_admits _ _ _ _ _ _ _).2 k4TreasureAdmitted, trivial⟩, ⟨fun _ _ => rfl, le_rfl⟩⟩

theorem lb_question : Question modelDyn Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨u, -, -, -, -, -, hall⟩
  exact k4_not_solves u (hall k4Treasure
    ((composeUDynGoal_admits _ _ _ _ _ u _).2 k4TreasureAdmitted))

#print axioms lb_questionOnT
#print axioms lb_inhabited
#print axioms lb_question
#print axioms trap_not_solves

end

end MobilityMatters.Survey.TreasureHunt.VertexPermutedTrap
