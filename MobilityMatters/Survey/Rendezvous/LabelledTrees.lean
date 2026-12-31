module

public import MobilityMatters.Techniques.TreeExploration.ChooseNextWalk
public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Models.LabelledTrees

@[expose] public section

/-!
# Labelled rendezvous in every finite tree, over the generated model

The survey's row `obligation_Dessmark2006Deterministic_labelled_trees_0` (variant
`labelled-trees` of the family `rendezvous`) is the generated `Claim` with every bound
`Bound.finite`: **some algorithm of the generated model `model_labelled_trees_bounded_labels` meets the
goal in every instance it admits**.  The generator could not read the time bound
`O(n + log λ)` off the survey's text, so the obligation leaves the time unconstrained.

**What is proved** (`labelled_trees_claim`, `obligation_..._generated`): in the generated
model -- every finite tree, the adversary's start nodes and labels, FSYNC, no faults --
the two-agent program `wfmProgram` meets: the agent whose label is `0` waits, and the
other agent runs **CHOOSE-NEXT** ([Diks2004Tree], Proposition 2.2: after entering a node
of degree `d` by port `i`, leave by port `(i + 1) mod d`).  The CHOOSE-NEXT orbit visits
every node of a finite tree (`ChooseNextTree.orbit_visits`), so the walker reaches the
waiter.  The meeting round is bounded by the orbit (`walker_reaches`), and the time
measure is therefore a uniform bound (`timeBound_wfm`).

**Why this is not the paper's algorithm, and what the model fixes.**  The generated model
draws the labels from `{0, …, team - 1}` (`LabelsOk`), so for the two agents of a
rendezvous instance the labels are `0` and `1`: the label length `λ` of the survey is a
constant of the model, not a parameter (the tracker's "What each model still needs").
With the labels fixed, "the agent with label `0` waits" is available to a program, and it
is the algorithm used here.  The statement proved is the generated obligation, over the
generated model, and nothing more: it is the case `λ = 2` of [Dessmark2006Deterministic]
Theorem 2.2 without its time bound.  The paper's procedure (exploration, the central node
or edge, Extend-Labels on arbitrary labels) is proved on `K₂` in the paper's own model
(`Proofs.labelled_trees_dessmark_k2`).
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledTrees

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Exploration.ChooseNext
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Schedule

/-- **Wait for the other one**: two agents, one state, one data value.  The agent whose
label is `0` stays forever; the other one runs CHOOSE-NEXT (it writes the arrival port
into its memory when it leaves). -/
def wfmProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D _ snap =>
    if snap.own.label = some 0 then (0, snap.own, .stay)
    else if h : cnPort snap.entry snap.degree < snap.degree ∧
        cnPort snap.entry snap.degree < D then
      (0, ⟨⟨some (snap.arrival ⟨_, h.2⟩), 0⟩, snap.own.label, ()⟩, .leave ⟨_, h.2⟩)
    else (0, snap.own, .stay)

/-- The program, with an output channel that produces nothing. -/
def wfmAlgorithm : GraphAgentAlgorithm where
  program := wfmProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents.  (Task 90: the legacy
`wfmProgram.Admissible axes`, unfolded.) -/
theorem wfm_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → wfmProgram.Silent :=
  fun _ _ _ _ => rfl

section step

variable (w : GraphAgentInstance) (active : Set (Fin wfmProgram.agents))
  (adv : (graphAgentSystem w wfmProgram).Adv) (c : GraphAgentConf w wfmProgram)
  (i : Fin wfmProgram.agents)

/-- The (position, arrival port) of the agent `i`. -/
def pe (c : GraphAgentConf w wfmProgram) (i : Fin wfmProgram.agents) :
    Fin w.n × Option (Fin w.D) :=
  ((c i).1.1, (c i).1.2.mem.entry)

/-- A round keeps the label of every agent. -/
theorem step_label :
    (Common.step (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- The *Compute* of the agent with label `0`: stay. -/
theorem compute_wait (D : ℕ) (s : Fin wfmProgram.states)
    (snap : AgentSnap (Fin wfmProgram.agents) (wfmProgram.Mem D) (Fin D) ℕ ℕ)
    (h : snap.own.label = some 0) : (wfmProgram.compute D s snap).2.2 = .stay := by
  simp only [wfmProgram, h, ite_true]

/-- The *Compute* of the other agent: the step of CHOOSE-NEXT. -/
theorem compute_walk (D : ℕ) (s : Fin wfmProgram.states)
    (snap : AgentSnap (Fin wfmProgram.agents) (wfmProgram.Mem D) (Fin D) ℕ ℕ)
    (h : ¬ snap.own.label = some 0) :
    ((wfmProgram.compute D s snap).2.2, (wfmProgram.compute D s snap).2.1.mem.entry) =
      if h : cnPort snap.entry snap.degree < snap.degree ∧ cnPort snap.entry snap.degree < D then
        (.leave ⟨_, h.2⟩, some (snap.arrival ⟨_, h.2⟩))
      else (.stay, snap.own.mem.entry) := by
  simp only [wfmProgram, h, ite_false]
  split <;> rfl

/-- The agent with label `0` does not move. -/
theorem step_waiter (hl : (c i).1.2.label = some 0) :
    (Common.step (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w)
      active adv c i).1.1 = (c i).1.1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hl' : ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i).own.label
        = some 0 := hl
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
    have hc := compute_wait w.D (c i).2 _ hl'
    generalize wfmProgram.compute w.D (c i).2
      ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i) = out at hc ⊢
    obtain ⟨o1, o2, o3⟩ := out
    simp only at hc
    subst hc
    rfl
  · simp only [hi, ite_false]

/-- An active round of an agent whose label is not `0` applies `cnStep`. -/
theorem step_walker (hl : (c i).1.2.label ≠ some 0) (hi : i ∈ active) :
    pe w (Common.step (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w)
      active adv c) i = cnStep w.G (pe w c i) := by
  unfold pe Common.step cnStep
  simp only [hi, ite_true]
  have hl' : ¬ ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i).own.label
      = some 0 := hl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
  have hc : ((wfmProgram.compute w.D (c i).2
      ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i)).2.2,
      (wfmProgram.compute w.D (c i).2
      ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i)).2.1.mem.entry) =
      if h : cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.G.degree (c i).1.1 ∧
          cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.D then
        (.leave ⟨_, h.2⟩, some (w.G.rev (c i).1.1 ⟨_, h.2⟩))
      else (.stay, (c i).1.2.mem.entry) :=
    -- the engine masks the arrival port at ports `≥ degree`; here the port is below the degree
    (compute_walk w.D (c i).2 _ hl').trans
      (dite_congr rfl (fun h => Prod.ext rfl (congrArg some (ite_eq_left h.1))) (fun _ => rfl))
  generalize wfmProgram.compute w.D (c i).2
    ((graphAgentSystem w wfmProgram).look adv (fun j => (c j).1) i) = out at hc ⊢
  by_cases h : cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.G.degree (c i).1.1 ∧
      cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.D
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [dite_eq_left_of_eq_true (eq_true h)] at hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc
    rw [h1, h2]
    exact Prod.ext (ite_eq_left h.1) rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    rw [dite_eq_right_of_eq_false (eq_false h)] at hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc
    rw [h1, h2]
    rfl

end step

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
  (hfs : IsFSync e.sched) (hfol : ∀ t i, e.FollowsStep t i)
include hfs hfol

/-- In an FSYNC execution `e` in which every agent follows the step (`hfs`, `hfol`), the
configuration of round `t + 1` is obtained from that of round `t` by `Common.step` with every
agent active (`Set.univ`) and the adversary choice `e.adv t`.  Used by `label_const` and
`walker_iterate`. -/
theorem conf_succ (t : ℕ) (i : Fin wfmProgram.agents) :
    e.conf (t + 1) i = Common.step (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w)
      Set.univ (e.adv t) (e.conf t) i := by
  have h1 := hfol t i
  unfold RelaxedExecution.FollowsStep at h1
  rw [h1, hfs t]

/-- The label of the agent `i` is the same in every round `t` of `e` as in round `0`: the label is
never changed (by `conf_succ` and `step_label`).  Used by `waiter_still` and
`walker_iterate`. -/
theorem label_const (i : Fin wfmProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [conf_succ e hfs hfol, step_label, ih]

/-- If the label of the agent `i` is `some 0` in round `0`, its node is the same in every round `t`
as in round `0`: the waiter never moves (by `conf_succ`, `step_waiter` and `label_const`).
Used by `wfm_meets_at`. -/
theorem waiter_still (i : Fin wfmProgram.agents) (hl : (e.conf 0 i).1.2.label = some 0) :
    ∀ t, (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [conf_succ e hfs hfol, step_waiter, ih]
    rw [label_const e hfs hfol]; exact hl

/-- If the label of the agent `i` in round `0` is not `some 0`, then its (node, arrival port) pair
`pe w (e.conf t) i` after `t` rounds is the `t`-th iterate of `cnStep w.G` applied to the pair of
round `0`: the walker follows the CHOOSE-NEXT orbit.  Used by `wfm_meets_at`. -/
theorem walker_iterate (i : Fin wfmProgram.agents) (hl : (e.conf 0 i).1.2.label ≠ some 0) :
    ∀ t, pe w (e.conf t) i = (cnStep w.G)^[t] (pe w (e.conf 0) i) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have : pe w (e.conf (t + 1)) i = cnStep w.G (pe w (e.conf t) i) := by
      have h1 : e.conf (t + 1) = Common.step (graphAgentSystem w wfmProgram)
          (wfmProgram.toAlgorithm w) Set.univ (e.adv t) (e.conf t) :=
        funext (conf_succ e hfs hfol t)
      rw [h1]
      exact step_walker w Set.univ (e.adv t) (e.conf t) i
        (by rw [label_const e hfs hfol]; exact hl) (Set.mem_univ i)
    rw [this, ih, Function.iterate_succ_apply']

end run

/-- **The walker reaches every node of a finite tree.**  From the node `s` with no arrival
port, the iterates of `cnStep` pass through every node `v`. -/
theorem walker_reaches {w : GraphAgentInstance} (htree : w.H.IsTree) (s v : Fin w.n) :
    ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v := by
  by_cases hdeg : 0 < w.G.degree s
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hdeg (w.G.degree_le s)
    let d0 : Dart w.G := ⟨(s, ⟨0, hD⟩), hdeg⟩
    have hgood : Good w.G (s, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨k, hk⟩ := orbit_visits w.G w.H w.compat htree d0 v
    exact ⟨k, (iterate_good w.G _ d0 hgood k).1.trans hk⟩
  · refine ⟨0, ?_⟩
    obtain ⟨wk⟩ := htree.connected.preconnected s v
    cases wk with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
      omega

/-- The two labels of an admitted instance of the team of two are `0` and `1`: one of the
two agents carries the label `0`, and the other one does not. -/
theorem labels_split {w : GraphAgentInstance} (h : wfmProgram.agents = w.team)
    (hinj : Function.Injective w.labels) (hlt : ∀ i, w.labels i < w.team) :
    ∃ a b : Fin wfmProgram.agents, a ≠ b ∧ w.labels (Fin.cast h a) = 0 ∧
      w.labels (Fin.cast h b) ≠ 0 := by
  have h2 : w.team = 2 := h.symm
  let a0 : Fin wfmProgram.agents := ⟨0, by decide⟩
  let a1 : Fin wfmProgram.agents := ⟨1, by decide⟩
  have hne : a0 ≠ a1 := by decide
  have hne' : Fin.cast h a0 ≠ Fin.cast h a1 := fun he => hne (Fin.cast_injective h he)
  by_cases h0 : w.labels (Fin.cast h a0) = 0
  · exact ⟨a0, a1, hne, h0, fun h1 => hne' (hinj (h0.trans h1.symm))⟩
  · have h1 : w.labels (Fin.cast h a1) = 0 := by
      by_contra h1
      have e0 : w.labels (Fin.cast h a0) = 1 := by have := hlt (Fin.cast h a0); omega
      have e1 : w.labels (Fin.cast h a1) = 1 := by have := hlt (Fin.cast h a1); omega
      exact hne' (hinj (e0.trans e1.symm))
    exact ⟨a1, a0, hne.symm, h1, h0⟩

/-- **The walker stands on the waiter's node at the round the CHOOSE-NEXT orbit reaches
it**: the round `k` depends on the instance only, not on the run. -/
theorem wfm_meets_at {w : GraphAgentInstance} (h : wfmProgram.agents = w.team)
    (a b : Fin wfmProgram.agents) (ha : w.labels (Fin.cast h a) = 0)
    (hb : w.labels (Fin.cast h b) ≠ 0) (k : ℕ)
    (hk : ((cnStep w.G)^[k] (w.start (Fin.cast h b), none)).1 = w.start (Fin.cast h a))
    (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
    (hfs : IsFSync e.sched) (hfol : ∀ t i, e.FollowsStep t i)
    (h0 : e.conf 0 = (partsOf axes_labelled_trees familyGoal).initialConf w wfmProgram h) :
    (e.conf k b).1.1 = (e.conf k a).1.1 := by
  have hla : (e.conf 0 a).1.2.label = some 0 := by rw [h0]; exact congrArg some ha
  have hlb : (e.conf 0 b).1.2.label ≠ some 0 := by
    rw [h0]; exact fun he => hb (Option.some_injective _ he)
  have hwalk := congrArg Prod.fst (walker_iterate e hfs hfol b hlb k)
  have hpe0 : pe w (e.conf 0) b = (w.start (Fin.cast h b), none) := by rw [h0]; rfl
  rw [hpe0] at hwalk
  have hstill := waiter_still e hfs hfol a hla k
  have ha0 : (e.conf 0 a).1.1 = w.start (Fin.cast h a) := by rw [h0]; rfl
  exact hwalk.trans (hk.trans (ha0.symm.trans hstill.symm))

/-- **The two agents meet in every admitted run**, within the CHOOSE-NEXT orbit: in some
round the walker stands on the waiter's node. -/
theorem wfm_meets {w : GraphAgentInstance} (h : wfmProgram.agents = w.team)
    (hinst : (partsOf axes_labelled_trees familyGoal).instanceOk axes_labelled_trees w)
    (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
    (hfs : IsFSync e.sched) (hfol : ∀ t i, e.FollowsStep t i)
    (h0 : e.conf 0 = (partsOf axes_labelled_trees familyGoal).initialConf w wfmProgram h) :
    ∃ t a b, a ≠ b ∧ (e.conf t a).1.1 = (e.conf t b).1.1 := by
  have hlabels := Parts.instanceOk_labels_lt_team hinst rfl
  obtain ⟨-, hids, -, -, -, htopo, -, -, -, -⟩ := hinst
  have htree : w.H.IsTree := htopo
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hids hlabels
  obtain ⟨k, hk⟩ := walker_reaches htree (w.start (Fin.cast h b)) (w.start (Fin.cast h a))
  exact ⟨k, b, a, hab.symm, wfm_meets_at h a b ha hb k hk e hfs hfol h0⟩

/-- In the generated model, every agent of an admitted run follows the program: the fault
budget of the variant is `0`. -/
theorem follows_of_execOk {w : GraphAgentInstance} (h : wfmProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
    (hok : (partsOf axes_labelled_trees familyGoal).execOk axes_labelled_trees w h e) : ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults (axes := axes_labelled_trees) rfl hok

/-- **The algorithm of the model**: `wfmAlgorithm`, admissible for the axes. -/
def wfmAlgo : model_labelled_trees_bounded_labels.Algo := ⟨wfmAlgorithm, wfm_admissible axes_labelled_trees⟩

/-- **The algorithm solves every instance it admits** in `model_labelled_trees_bounded_labels`. -/
theorem wfm_solves (w : model_labelled_trees_bounded_labels.World) (hw : model_labelled_trees_bounded_labels.admits wfmAlgo w) :
    model_labelled_trees_bounded_labels.Solves wfmAlgo w := by
  obtain ⟨hteam, hinst⟩ := hw
  have hteam2 : w.team = 2 := hteam
  refine ⟨hteam.symm, ⟨wfm_admissible axes_labelled_trees,
    Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, fun h => absurd h (by decide), fun _ => hteam2, ?_⟩
  intro h e hT h0 hok
  exact wfm_meets h hinst e hT (follows_of_execOk h e hok) h0

/-- **A uniform time bound, when both agents are good**: on an admitted instance whose two
agents are both good (`goodCount = 2`), the meeting round is a uniform bound over the runs,
so the time measure of the model is a real bound there (`Model.timeBounded`).

The hypothesis `goodCount = 2` was needed when the generated axes defaulted to
`strongByzantine`.  The fault-free rendezvous axes now force it on every admitted
two-agent instance; the explicit hypothesis is retained for this lemma. -/
theorem wfm_timeBounded (w : model_labelled_trees_bounded_labels.World)
    (hw : model_labelled_trees_bounded_labels.admits wfmAlgo w) (hgood : w.goodCount = 2) :
    model_labelled_trees_bounded_labels.timeBounded wfmAlgo w := by
  obtain ⟨hteam, hinst⟩ := hw
  have h : wfmProgram.agents = w.team := hteam.symm
  refine ⟨h, ?_⟩
  have hlabels := Parts.instanceOk_labels_lt_team hinst rfl
  obtain ⟨-, hids, -, -, -, htopo, -, -, -, -⟩ := hinst
  have htree : w.H.IsTree := htopo
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hids hlabels
  obtain ⟨k, hk⟩ := walker_reaches htree (w.start (Fin.cast h b)) (w.start (Fin.cast h a))
  refine ⟨k, fun e hT h0 hok => ⟨k, Nat.le_add_left _ _, ?_⟩⟩
  have hmeet := wfm_meets_at h a b ha hb k hk e hT (follows_of_execOk h e hok) h0
  refine ⟨b, a, ?_, ?_, hab.symm, hmeet⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩

/-- The two-node path, as an instance of the variant `labelled-trees`. -/
theorem twoPath_tree : ComposeFacts.twoPathInstance.H.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ComposeFacts.twoPath_connected, ?_⟩
  simp [ComposeFacts.twoPathInstance, Nat.card_eq_fintype_card]
  decide

/-- The two-node path is well formed for the axes of `labelled-trees`. -/
theorem twoPathInstance_ok_trees : (partsOf axes_labelled_trees familyGoal).instanceOk axes_labelled_trees ComposeFacts.twoPathInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount 2 2
    simp [Graphs.AnyCount]
  · show Graphs.UniqueIds _
    simp [ComposeFacts.twoPathInstance, Graphs.UniqueIds]
    intro a b hab
    exact Fin.val_injective (by simpa using hab)
  · intro i
    exact i.isLt
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [ComposeFacts.twoPathInstance]
  · show Graphs.ArbitraryStart ComposeFacts.twoPathInstance.start
    simp [Graphs.ArbitraryStart]
  · exact twoPath_tree
  · intro _
    exact ComposeFacts.twoPath_connected
  · intro _ u v huv
    exact huv.symm
  · show 1 ≤ _
    simp [ComposeFacts.twoPathInstance]
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Not vacuous**: the algorithm is admitted on the two-node path, whose agents start at
the two different nodes, so the walker has to move to meet the waiter; and its time there
is a uniform bound. -/
theorem wfm_admits_twoPath :
    model_labelled_trees_bounded_labels.admits wfmAlgo ComposeFacts.twoPathInstance ∧
      model_labelled_trees_bounded_labels.Solves wfmAlgo ComposeFacts.twoPathInstance ∧
      model_labelled_trees_bounded_labels.timeBounded wfmAlgo ComposeFacts.twoPathInstance ∧
      ComposeFacts.twoPathInstance.start ⟨0, by decide⟩ ≠ ComposeFacts.twoPathInstance.start ⟨1, by decide⟩ := by
  have hadm : model_labelled_trees_bounded_labels.admits wfmAlgo ComposeFacts.twoPathInstance :=
    ⟨rfl, twoPathInstance_ok_trees⟩
  exact ⟨hadm, wfm_solves _ hadm, wfm_timeBounded _ hadm rfl, by decide⟩


/-- **The generated claim of `labelled-trees`**: some algorithm of the generated model meets
the goal in every instance it admits. -/
theorem labelled_trees_claim :
    Claim model_labelled_trees_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨wfmAlgo, trivial, trivial, trivial, trivial, ⟨_, wfm_admits_twoPath.1⟩, wfm_solves⟩

/-! **Not the survey's row any more (10 Nov 2026, fix queue).**  Since 10 Nov 2026 the row
`obligation_Dessmark2006Deterministic_labelled_trees_0` states the source's time bound
`O(n + log λ)` (`log λ` the length `⌊log₂ λ⌋ + 1` of the smaller label).  The theorem named
`…_finite_time` below is the **weaker** claim without a time bound, over the bounded-label
submodel (labels `{0, 1}`), which is all it proves; the time of `wfmProgram`, a CHOOSE-NEXT
orbit of `2(n - 1)` moves, is not formalised. -/

/-- **Row 5 of the tracker without its time bound**, over the generated bounded-label submodel
`model_labelled_trees_bounded_labels`. -/
theorem obligation_Dessmark2006Deterministic_labelled_trees_0_generated_finite_time :
    Claim model_labelled_trees_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  labelled_trees_claim

end MobilityMatters.Survey.Rendezvous.LabelledTrees
