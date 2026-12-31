module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Engine

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: `O(D²)` rounds with `k = n` agents on trees

Row `obligation_Disser2020General_tree_n_agents_0` (hub tasks 407/470; re-proved over the
**global view** by hub task 1649), pinned at `measures axes_tree_n_agents`.  [Disser2020General]
Sect. 2 p.5 (`D²`, breadth-first phases); in the model the row is met by a robot program that
records its node and acts only on the co-located robots, after [Augustine2018Tradeoffs] Thm 6 p.12
(dispersion of `n` robots on rooted trees in `O(D²)` rounds, co-located communication).
-/

/-!
## How the statement is proved (hub task 1649, over the global view)

Since hub task 362 (engine finding GA-global) `model_tree_n_agents` reads `communication = global`
with the global view: an admitted run follows the step of `graphAgentSystemG true`, whose `others`
holds the light of **every** other robot, wherever it is (`graphAgentSystemG_look_others_global`).
The dispersion program `TreeRootedLogN.logNProgram` reads `others` as the co-located robots, so it
is not silent and its co-located proof does not transfer (the withdrawal of 26 Nov 2026).

The program here is `tagProgram`, two phases per abstract round (control states `0`, `1`):

* **phase 0** (state `0`): stay, and write the label of the node, read off the view field `node`
  (`some (w.nodeLabel x)` since the nodes are labelled, `NodeIds.Labelled`: `labelsVisible`), as
  the tag of the register `Nat.pair tag record`;
* **phase 1** (state `1`): keep the lights whose tag is the robot's own tag (`tagObs`), apply the
  rule `TreeRootedLogN.step` of `logNProgram` (unchanged) to them, write `Nat.pair 0 record'`, move.

**Projection over the global step** (the agreement lemma the amended brief asks for): in phase 1
the tag of every robot is the label of the node it stood on in phase 0, written in a round in
which nobody moved, and `nodeLabel` is injective; so a robot's tag equals robot `i`'s tag exactly
when the two are co-located, and `tagObs` of the global view is the co-located observation
`absObs` of the abstract run (`hO` in `tag_engine_inv`).  The far robots' lights are read and
discarded.  Hence (`tag_engine_inv`) in round `2 t` of every admitted run every robot is in state
`0`, at the node and with the record of the abstract run `TreeRootedLogN.absRun` in round `t`.
With `k = n` that run is dispersed in round `T = d² + 3 d + 1`, `d` the depth
(`TreeRootedLogN.absRun_disperses`), so it occupies every node, and the team has visited every
node by round `2 T` (`tag_explores`).  Time `≤ 2 (d² + 3 d + 1) ≤ 10 d² + 10` (`execDelay = 0`
under FSYNC); registers bounded on each instance (`tag_regBounded`: tag at most the largest node
label, record of `RecInv (max 1 k)`, `absRun_recInv`).

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Sect. 2 p.5, `O(D²)` with `k = n` (row `tree_n_agents_0`), met by the co-located rule of [Augustine2018Tradeoffs] Thm 6 p.12 run over the global view | `treeNAgents_roundUpper_depthSq` | PROVED (hub task 1649, over the global step) |
| the two-phase program and its phase outputs | `tagProgram`, `tagObs`, `tagOut`, `tag_compute_zero`, `tag_compute_one` | PROVED |
| one round of the global step; the global view reads every other robot | `tag_engine_step`, `tagView_others` | PROVED |
| projection: phase 0 tags the node; phase 1 sees exactly the co-located robots; engine round `2 t` = abstract round `t` | `tag_engine_odd`, `tag_engine_inv` | PROVED |
| dispersion with `k = n` visits every node within `2 (d² + 3 d + 1)` rounds | `tag_explores` | PROVED |
| bounded registers | `absRun_recInv`, `tag_regBounded` | PROVED |
| the variant is inhabited (one node, `k = n = 1`) | `oneInstance`, `oneInstance_ok` | PROVED |

Readings: time to the first round by which every node has been visited (`TeamExploresBy`, the
model's measure), not termination; `D` is the depth of the rooted tree, as in the row.  The
program uses the node labels the model provides (labelled nodes, Disser p.2 "vertices are
distinguishable") only to recognise co-location; it does not use the global information beyond
that.  The constant factor `2` of the phases is absorbed in `O(D²)`.  Axioms: `propext`,
`Classical.choice`, `Quot.sound`.  Import closure: see the task notes (the dispersion program and
its proof, `Survey/Dispersion/TreeRootedLogN/*`).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsDepthSquaredUpper

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Graphs.AgentsRound in
/-- The port graph with one node and no ports. -/
def onePortGraph : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)
  rev := fun _ p => p
  rev_valid := fun _ _ hp => absurd hp (Nat.not_lt_zero _)
  rev_spec := fun _ _ hp => absurd hp (Nat.not_lt_zero _)

/-- One node, one agent, labelled nodes: `k = n = 1`, an instance of the variant. -/
def oneInstance : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance where
  n := 1
  D := 0
  G := onePortGraph
  H := ⊥
  hAdj := fun _ _ => isFalse (by simp)
  compat := fun v w => by
    constructor
    · intro h; simp at h
    · rintro ⟨p, -, -⟩; exact p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0
  labelsVisible := true

/-- The one-node instance is well formed for the variant. -/
theorem oneInstance_ok : parts_tree_n_agents.instanceOk axes_tree_n_agents oneInstance := by
  have hc : (⊥ : SimpleGraph (Fin 1)).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨0, fun v => by rw [Subsingleton.elim v 0]⟩
  refine ⟨(le_rfl : 1 ≤ 1), fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun i => by show 0 < 1 + 0; omega,
    ⟨le_rfl, le_rfl, fun _ => rfl⟩, fun a b => rfl, ?_, fun _ => hc, fun _ _ _ h => h.symm,
    rfl, inferInstanceAs (Countable (Fin 1)), rfl, trivial⟩
  exact ⟨hc, SimpleGraph.isAcyclic_bot⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **The co-located others in a phase-1 view**: the labels and decoded records of the lights
whose tag (the first component of the register) is the robot's own tag. -/
def tagObs (D : ℕ) (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Multiset (ℕ × Rec) :=
  (v.others.filter (fun m => (Nat.unpair m.reg).1 = (Nat.unpair v.own.reg).1)).map
    (fun m => (lab m.label, Rec.dec (Nat.unpair m.reg).2))

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- The output of the dispersion rule `step` on a phase-1 view, on the tag-filtered others. -/
def tagOut (D : ℕ) (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Rec × Option ℕ :=
  Dispersion.TreeRootedLogN.step v.degree
    (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0)
    (lab v.own.label) (Rec.dec (Nat.unpair v.own.reg).2) (tagObs D v)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **The two-phase program** (hub task 1649).  Phase 0 (state `0`): stay, and write the label of
the node into the tag of the register (`Nat.pair tag record`).  Phase 1 (state `1`): keep the
others whose tag is the robot's own tag (the co-located robots: in phase 0 nobody moved and node
labels are distinct), apply the dispersion rule `step` of `logNProgram` to them, write the new
record with tag `0`, and move. -/
def tagProgram : GraphUniformProgram where
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D s v =>
    if s.val = 0 then
      (1, ⟨⟨none, 0⟩, v.own.label, Nat.pair (lab v.node) (Nat.unpair v.own.reg).2⟩, .stay)
    else
      (0, ⟨⟨none, 0⟩, v.own.label, Nat.pair 0 (tagOut D v).1.enc⟩, logNAct D (tagOut D v).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **Phase 0 output of `tagProgram`**: in a control state with value `0`, on any view, the next state is `1`, the new register is `Nat.pair (lab v.node) (Nat.unpair v.own.reg).2` (the node label as tag, the record kept) and the action is `.stay`. Used by `tag_engine_odd`. -/
theorem tag_compute_zero (D : ℕ) (s : Fin tagProgram.states) (hs : s.val = 0)
    (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Fin.val (tagProgram.compute D s v).1 = 1 ∧
      (tagProgram.compute D s v).2.1.reg = Nat.pair (lab v.node) (Nat.unpair v.own.reg).2 ∧
      (tagProgram.compute D s v).2.2 = .stay := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tagProgram, hs]

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **Phase 1 output of `tagProgram`**: in a control state with nonzero value, on any view, the next state is `0`, the new register is `Nat.pair 0 (tagOut D v).1.enc` (tag `0`, the record of the dispersion rule `step` on the tag-filtered others) and the action is `logNAct D (tagOut D v).2`. Used by `tag_engine_inv`. -/
theorem tag_compute_one (D : ℕ) (s : Fin tagProgram.states) (hs : s.val ≠ 0)
    (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Fin.val (tagProgram.compute D s v).1 = 0 ∧
      (tagProgram.compute D s v).2.1.reg = Nat.pair 0 (tagOut D v).1.enc ∧
      (tagProgram.compute D s v).2.2 = logNAct D (tagOut D v).2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tagProgram, hs]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The node an agent at `x` reaches with the action `act`. -/
def tagMove (w : GraphAgentInstance) (x : Fin w.n) : AgentAct (Fin w.D) → Fin w.n
  | .leave q => (MobilityMatters.Survey.Dispersion.EngineMask.maskG w.G).nbr x q
  | _ => x

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The move of the global system: through the port the agent leaves by, or nowhere. -/
theorem tag_sysG_move (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystemG true w p).Adv)
    (c : Fin p.agents → (graphAgentSystemG true w p).Pos × (graphAgentSystemG true w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystemG true w p).move env c i act = tagMove w (c i).1 act := by
  cases act <;> rfl

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- The move for the action `logNAct w.D o` from node `x` equals the next position `logNPosNext w x o` of the dispersion program: stay on `none`, leave by port `q` when `q < w.D`. Used by `tag_engine_inv`. -/
theorem tag_move_act (w : GraphAgentInstance) (x : Fin w.n) (o : Option ℕ) :
    tagMove w x (logNAct w.D o) = logNPosNext w x o := by
  rcases o with _ | q
  · rfl
  · by_cases hq : q < w.D
    · simp [hq, logNAct, logNPosNext, tagMove]
    · simp [hq, logNAct, logNPosNext, tagMove]

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The light of agent `a` in round `t` of a run. -/
def tagLight (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (a : Fin (tagProgram.runProgram w.team).agents) : GraphAgentMem 1 w.D (RegType true) :=
  (e.conf t a).1.2

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The uniform view of agent `i` in round `t` of a run, **on the global view**. -/
noncomputable def tagView (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (tagProgram.runProgram w.team).agents) :
    GraphUniformView (GraphAgentMem 1 w.D (RegType true)) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystemG true w (tagProgram.runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- **One round on the global step** of an active agent that follows the global step. -/
theorem tag_engine_step (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (tagProgram.runProgram w.team).agents) (hf : (e.viewAs true).FollowsStep t i)
    (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 =
        tagMove w (e.conf t i).1.1 (tagProgram.compute w.D (e.conf t i).2 (tagView w e t i)).2.2 ∧
      (e.conf (t + 1) i).1.2.reg = (tagProgram.compute w.D (e.conf t i).2 (tagView w e t i)).2.1.reg ∧
      (e.conf (t + 1) i).1.2.label = (e.conf t i).1.2.label ∧
      (e.conf (t + 1) i).2 = (tagProgram.compute w.D (e.conf t i).2 (tagView w e t i)).1 := by
  unfold RelaxedExecution.FollowsStep at hf
  have hf' : e.conf (t + 1) i = Common.step (graphAgentSystemG true w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]
  exact ⟨tag_sysG_move w _ (e.adv t) _ i _, rfl, rfl, rfl⟩

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents in
/-- The others of a global view: the lights of all the other agents. -/
theorem tagView_others (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (tagProgram.runProgram w.team).agents) :
    (tagView w e t i).others =
      (Finset.univ.val.filter (fun a => a ≠ i)).map (tagLight w e t) := by
  classical
  unfold tagView collapseView
  dsimp only
  rw [Multiset.filterMap_map]
  apply Dispersion.TreeRootedLogN.logN_filterMap_eq
  · intro a ha
    simp only [Function.comp, id]
    exact (graphAgentSystemG_look_others_global w _ _ _ i a).trans (by simp [ha]; rfl)
  · intro a ha
    simp only [Function.comp, id]
    exact (graphAgentSystemG_look_others_global w _ _ _ i a).trans (by simp [not_not.mp ha]; rfl)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **Phase 0 on the global step**: from an even round where every robot is in state `0`, each
robot stays, keeps its record and tags it with the label of its node. -/
theorem tag_engine_odd (w : GraphAgentInstance)
    (hw : parts_tree_n_agents.instanceOk axes_tree_n_agents w)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_n_agents.timing.predicate e.sched)
    (hnf : NoFaults (e.viewAs true)) (s : ℕ) (i : Fin (tagProgram.runProgram w.team).agents)
    (hs0 : Fin.val (e.conf s i).2 = 0) :
    Fin.val (e.conf (s + 1) i).2 = 1 ∧ (e.conf (s + 1) i).1.1 = (e.conf s i).1.1 ∧
      (e.conf (s + 1) i).1.2.reg =
        Nat.pair (w.nodeLabel (e.conf s i).1.1) (Nat.unpair (e.conf s i).1.2.reg).2 ∧
      (e.conf (s + 1) i).1.2.label = (e.conf s i).1.2.label := by
  have hvis : w.labelsVisible = true := hw.2.2.2.2.2.2.2.2.2.2.1
  have ha : i ∈ e.sched s := by rw [show e.sched s = Set.univ from htime s]; trivial
  obtain ⟨hp, hr, hl, hst⟩ := tag_engine_step w e s i (hnf s i) ha
  obtain ⟨c1, c2, c3⟩ := tag_compute_zero w.D (e.conf s i).2 hs0 (tagView w e s i)
  rw [c3] at hp
  refine ⟨by rw [hst]; exact c1, hp, ?_, hl⟩
  rw [hr, c2]
  show Nat.pair (lab (if w.labelsVisible then some (w.nodeLabel (e.conf s i).1.1) else none)) _ = _
  rw [hvis]
  rfl

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **The induction over the global step**: in round `2 t` every robot is in state `0`, at the
node of the abstract run `absRun` in round `t`, with its record (tag `0`) and its label. -/
theorem tag_engine_inv (w : GraphAgentInstance)
    (hw : parts_tree_n_agents.instanceOk axes_tree_n_agents w)
    (h : (tagProgram.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_n_agents.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_n_agents.initialConf w (tagProgram.runProgram w.team) h)
    (hok : parts_tree_n_agents.execOk axes_tree_n_agents w h e)
    (t : ℕ) (i : Fin (tagProgram.runProgram w.team).agents) :
    Fin.val (e.conf (2 * t) i).2 = 0 ∧
      (e.conf (2 * t) i).1.1 = (absRun (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).1 ∧
      (Nat.unpair (e.conf (2 * t) i).1.2.reg).1 = 0 ∧
      Rec.dec (Nat.unpair (e.conf (2 * t) i).1.2.reg).2 =
        (absRun (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).2 ∧
      (e.conf (2 * t) i).1.2.label = some (w.labels (Fin.cast h i)) := by
  have hnf : NoFaults (e.viewAs true) := hok.1
  induction t generalizing i with
  | zero =>
    have h0i := congrFun h0 i
    simp [Parts.initialConf] at h0i
    rw [Nat.mul_zero, h0i]
    have hr : parts_tree_n_agents.initial.ok w.start := hw.2.2.2.2.1
    refine ⟨rfl, hr _ _, ?_, ?_, ?_⟩
    · show (Nat.unpair 0).1 = 0
      simp [Nat.unpair_zero]
    · show Rec.dec (Nat.unpair 0).2 = Rec.dec 0
      simp [Nat.unpair_zero]
    · simp [parts_tree_n_agents, Assumptions.Model.Ids.Unique.meaning]
  | succ t ih =>
    set A := absRun (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) (w.start ⟨0, w.hteam⟩) t
    -- the odd round `2 t + 1`
    have hodd : ∀ a, Fin.val (e.conf (2 * t + 1) a).2 = 1 ∧
        (e.conf (2 * t + 1) a).1.1 = (A (Fin.cast h a)).1 ∧
        (Nat.unpair (e.conf (2 * t + 1) a).1.2.reg).1 = w.nodeLabel (A (Fin.cast h a)).1 ∧
        Rec.dec (Nat.unpair (e.conf (2 * t + 1) a).1.2.reg).2 = (A (Fin.cast h a)).2 ∧
        (e.conf (2 * t + 1) a).1.2.label = some (w.labels (Fin.cast h a)) := by
      intro a
      obtain ⟨hs0, hp0, -, hr0, hl0⟩ := ih a
      obtain ⟨hs1, hp1, hr1, hl1⟩ := tag_engine_odd w hw e htime hnf (2 * t) a hs0
      refine ⟨hs1, hp1.trans hp0, ?_, ?_, hl1.trans hl0⟩
      · rw [hr1, Nat.unpair_pair, hp0]
      · rw [hr1, Nat.unpair_pair, hr0]
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have ha : i ∈ e.sched (2 * t + 1) := by
      rw [show e.sched (2 * t + 1) = Set.univ from htime (2 * t + 1)]; trivial
    obtain ⟨hp, hr, hl, hst⟩ := tag_engine_step w e (2 * t + 1) i (hnf (2 * t + 1) i) ha
    obtain ⟨hs1, hp1, ht1, hr1, hl1⟩ := hodd i
    have hne : Fin.val (e.conf (2 * t + 1) i).2 ≠ 0 := by rw [hs1]; omega
    obtain ⟨c1, c2, c3⟩ := tag_compute_one w.D (e.conf (2 * t + 1) i).2 hne (tagView w e (2 * t + 1) i)
    rw [c3] at hp
    rw [c2] at hr
    have hO : tagObs w.D (tagView w e (2 * t + 1) i) = absObs w A (Fin.cast h i) := by
      classical
      unfold tagObs
      rw [tagView_others, Multiset.filter_map, Multiset.map_map, Multiset.filter_filter]
      unfold absObs
      rw [← logN_reindex (finCongr h), Finset.filter_val]
      have hfun : ((fun m : GraphAgentMem 1 w.D (RegType true) =>
          (lab m.label, Rec.dec (Nat.unpair m.reg).2)) ∘ tagLight w e (2 * t + 1)) =
          fun a => (w.labels ((finCongr h) a), (A ((finCongr h) a)).2) := by
        funext a
        simp only [Function.comp, finCongr_apply, tagLight]
        rw [(hodd a).2.2.2.2, (hodd a).2.2.2.1]
        rfl
      erw [hfun]
      congr 1
      apply Multiset.filter_congr
      intro a _
      simp only [Function.comp, finCongr_apply, tagLight]
      show (Nat.unpair (e.conf (2 * t + 1) a).1.2.reg).1 =
          (Nat.unpair (e.conf (2 * t + 1) i).1.2.reg).1 ∧ a ≠ i ↔ _
      rw [(hodd a).2.2.1, ht1, w.nodeLabel.injective.eq_iff]
      exact and_comm.trans (and_congr (not_congr (Fin.cast_inj h).symm) Iff.rfl)
    have hout : tagOut w.D (tagView w e (2 * t + 1) i) =
        Dispersion.TreeRootedLogN.step (w.G.degree (A (Fin.cast h i)).1)
          (fun q => if hq : q < w.D then ((MobilityMatters.Survey.Dispersion.EngineMask.maskG w.G).rev (A (Fin.cast h i)).1 ⟨q, hq⟩).val else 0)
          (w.labels (Fin.cast h i)) (A (Fin.cast h i)).2 (absObs w A (Fin.cast h i)) := by
      unfold tagOut
      rw [hO]
      change Dispersion.TreeRootedLogN.step (w.G.degree (e.conf (2 * t + 1) i).1.1)
        (fun q => if hq : q < w.D then ((MobilityMatters.Survey.Dispersion.EngineMask.maskG w.G).rev (e.conf (2 * t + 1) i).1.1 ⟨q, hq⟩).val else 0)
        (lab (e.conf (2 * t + 1) i).1.2.label)
        (Rec.dec (Nat.unpair (e.conf (2 * t + 1) i).1.2.reg).2) _ = _
      rw [hp1, hr1, hl1]
      rfl
    refine ⟨by rw [hst]; exact c1, ?_, ?_, ?_, ?_⟩
    · rw [hp]
      refine (tag_move_act w _ _).trans ?_
      rw [hp1, hout]
      rfl
    · rw [hr]
      exact congrArg Prod.fst (Nat.unpair_pair _ _)
    · rw [hr]
      show Rec.dec (Nat.unpair (Nat.pair 0 (tagOut w.D (tagView w e (2 * t + 1) i)).1.enc)).2 = _
      rw [Nat.unpair_pair, Rec.dec_enc, hout]
      rfl
    · rw [hl, hl1]

open MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- The abstract records keep the register invariant (at most `team` co-located others). -/
theorem absRun_recInv (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance)
    (root : Fin w.n) : ∀ t i, RecInv (max 1 w.team) (absRun w root t i).2 := by
  intro t
  induction t with
  | zero =>
    intro i
    show RecInv _ (Rec.dec 0)
    rw [Rec.dec_zero]
    exact recInv_zero _
  | succ t ih =>
    intro i
    have hc : Multiset.card (absObs w (absRun w root t) i) ≤ max 1 w.team := by
      unfold absObs
      rw [Multiset.card_map, Finset.card_val]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact le_max_right _ _
    exact recInv_step _ _ _ hc (ih i)

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **The registers are bounded** on every instance of the variant: a register is
`Nat.pair tag record`, the tag a node label (or `0`) and the record of `RecInv (max 1 k)`. -/
theorem tag_regBounded (w : GraphAgentInstance)
    (hw : parts_tree_n_agents.instanceOk axes_tree_n_agents w) :
    parts_tree_n_agents.RegBoundedOn axes_tree_n_agents w (tagProgram.runProgram w.team) := by
  set M := Finset.univ.sup (fun v : Fin w.n => w.nodeLabel v)
  set L := 128 * (Nat.log2 (max 1 w.team) + 5)
  refine ⟨Nat.size ((M + 2 ^ L + 1) ^ 2), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  have htime' : parts_tree_n_agents.timing.predicate e.sched := htime
  show Nat.size ((e.conf t i).1.2.reg : ℕ) ≤ _
  have hM : ∀ v : Fin w.n, w.nodeLabel v ≤ M := fun v =>
    Finset.le_sup (f := fun v : Fin w.n => w.nodeLabel v) (Finset.mem_univ v)
  -- the tag is at most `M`, the record satisfies the invariant
  have key : (Nat.unpair (e.conf t i).1.2.reg).1 ≤ M ∧
      RecInv (max 1 w.team) (Rec.dec (Nat.unpair (e.conf t i).1.2.reg).2) := by
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' t
    · obtain ⟨-, -, ht, hr, -⟩ := tag_engine_inv w hw h e htime' h0 hok s i
      rw [ht, hr]
      exact ⟨Nat.zero_le _, absRun_recInv (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) _ s _⟩
    · obtain ⟨hs0, -, -, hr, -⟩ := tag_engine_inv w hw h e htime' h0 hok s i
      obtain ⟨-, -, hr1, -⟩ := tag_engine_odd w hw e htime' hok.1 (2 * s) i hs0
      rw [hr1, Nat.unpair_pair, hr]
      exact ⟨hM _, absRun_recInv (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) _ s _⟩
  obtain ⟨hA, hB⟩ := key
  have hb : (Nat.unpair (e.conf t i).1.2.reg).2 < 2 ^ L :=
    Nat.size_le.mp (size_le_of_recInv (Nat.le_max_left _ _) hB)
  apply Nat.size_le_size
  rw [← Nat.pair_unpair (e.conf t i).1.2.reg]
  refine (Nat.pair_lt_max_add_one_sq _ _).le.trans (Nat.pow_le_pow_left ?_ 2)
  have := max_le_iff.mpr ⟨hA.trans (Nat.le_add_right M (2 ^ L)),
    hb.le.trans (Nat.le_add_left (2 ^ L) M)⟩
  omega

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Dispersion.TreeRootedLogN in
/-- **Every admitted run explores within `2 (d² + 3 d + 1)` rounds**, `d` the depth: in round
`2 T` the robots stand where the abstract run puts them in round `T`, and with `k = n` the
abstract run occupies every node in round `T = d² + 3 d + 1` (`absRun_disperses`). -/
theorem tag_explores (w : GraphAgentInstance)
    (hw : parts_tree_n_agents.instanceOk axes_tree_n_agents w)
    (h : (tagProgram.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (tagProgram.runProgram w.team))
      ((tagProgram.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_n_agents.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_n_agents.initialConf w (tagProgram.runProgram w.team) h)
    (hok : parts_tree_n_agents.execOk axes_tree_n_agents w h e) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e)
      (2 * (depth w ^ 2 + 3 * depth w + 1)) := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hkn : w.team = w.n := hw.2.2.2.2.2.2.2.2.1
  have hd : ∀ v, w.H.dist (w.start ⟨0, w.hteam⟩) v ≤ depth w := fun v =>
    Finset.le_sup (f := fun v => w.H.dist (w.start ⟨0, w.hteam⟩) v) (Finset.mem_univ v)
  obtain ⟨hA, -⟩ := absRun_disperses (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) htree hlab hkn _ _ hd
  set T := depth w ^ 2 + 3 * depth w + 1
  let f : Fin w.team → Fin w.n := fun a => (absRun (MobilityMatters.Survey.Dispersion.EngineMask.maskInst w) (w.start ⟨0, w.hteam⟩) T a).1
  have hf : Function.Injective f := fun a b hab => by
    by_contra hne; exact hA a b hne hab
  have hsurj : Function.Surjective f := by
    have hcard : Fintype.card (Fin w.team) = Fintype.card (Fin w.n) := by simp [hkn]
    exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩ |>.2
  intro v
  obtain ⟨a, ha⟩ := hsurj v
  refine ⟨2 * T, le_rfl, Fin.cast h.symm a, ?_⟩
  show (e.conf (2 * T) (Fin.cast h.symm a)).1.1 = v
  rw [(tag_engine_inv w hw h e htime h0 hok T _).2.1]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact ha

/-- **`O(D²)` rounds with `k = n` agents on trees**, at the variant's model and the family's
measures, over the global view (hub task 1649): the two-phase program `tagProgram` explores within
`2 (d² + 3 d + 1) ≤ 10 d² + 10` rounds. -/
theorem treeNAgents_roundUpper_depthSq :
    RoundUpper model_tree_n_agents
      (fun w => ((measures axes_tree_n_agents (by decide)).depth w) ^ 2) := by
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  let ua : parts_tree_n_agents.UniformAlgo := ⟨tagProgram, fun h => absurd h (by decide)⟩
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  refine ⟨ua, ⟨oneInstance, (composeU_admits _ _ _ _ ua _).2 oneInstance_ok⟩, 10, ?_⟩
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  intro w hadm
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  have hw : parts_tree_n_agents.instanceOk axes_tree_n_agents w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  have hag : (tagProgram.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  set d := depth w
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  have hTB : parts_tree_n_agents.TimeBound axes_tree_n_agents
      (tagProgram.runAlgorithm w.team) w hag (2 * (d ^ 2 + 3 * d + 1)) := by
    intro e htime h0 hok
    refine ⟨2 * (d ^ 2 + 3 * d + 1), ?_, tag_explores w hw hag e htime h0 hok⟩
    rw [MobilityMatters.Assemble.GraphAgents.execDelay_of_FSync e htime]; omega
  have hsq : 2 * (d ^ 2 + 3 * d + 1) ≤ 10 * d ^ 2 + 10 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0]; norm_num
    · nlinarith
  open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
  refine ⟨?_, ⟨hag, _, hTB⟩, ?_⟩
  · refine ⟨hag, ⟨fun h => absurd h (by decide), tag_regBounded w hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
    intro h e htime h0 hok
    exact ⟨_, tag_explores w hw h e htime h0 hok⟩
  · exact (leastTime_le hag _ hTB).trans hsq

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsDepthSquaredUpper
