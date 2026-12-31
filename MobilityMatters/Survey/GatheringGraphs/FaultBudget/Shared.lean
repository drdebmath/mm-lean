module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
public import MobilityMatters.Theorems.UniversalExploration
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Shared layer of the Byzantine gathering proofs (hub task #7071)

Lemmas that the proofs of the statements `dieudonne36StrictTime` (#7072), `bouchard33Strict` (#7073)
and `bouchard43Strict` (#7074) of `Survey/GatheringGraphs/FaultBudgetRows.lean` share, over the wake
runs of `FaultBudgetWakeModels.lean` and the fault budget of `FaultBudgetModels.lean`. No theorem of
the papers is proved here: the file proves steps that their proofs use.

Sources: D14 = [Dieudonne2014Mischief] (model p. 1:3; Sect. 3.1, pp. 1:7-1:10); B16 =
[Bouchard2016Byzantine] (model pp. 1-2; EXPLO and EST p. 5; algorithm pp. 7-9; Propositions 3.1, 3.2
and Lemma 3.1 p. 10; Sect. 4 pp. 18-24).

**Setting.** An algorithm is a rule `dec` (`GroupRule`): from its label, the degree, the arrival
ports, the multiset of (shown label, state) of the co-located agents and its own state it gives the
next state and the action. `groupProgram init dec stop` runs it with the state coded in the register;
an agent declares iff `stop` holds of its state. "Nonfaulty" means: outside the faulty set `F` of the
run (`ByzRun`); the good agents of the model are among the nonfaulty ones.

**What is equal in the views of two agents at one node** (`others_of_same_node`). Under strong and
under weak faults alike: the whole multiset of (shown label, state), Byzantine lights included, so no
agent can show two things to two agents in one round. Only under weak faults are the shown labels
true (`ByzRun.weak_labels`). Under strong faults the labels of nonfaulty agents are true
(`ByzRun.label_true`), and of `f + 1` agents that show a property one is nonfaulty
(`ByzRun.exists_nonfaulty`).

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| program of the later proofs | `groupProgram`, `GroupRule` | DEFINED |
| local communication (D14 p. 1:3, B16 pp. 1-2) | `groupProgram_admissible` | PROVED; the parts have local communication |
| declaration read off the state | `flag_eq` | PROVED |
| the view is the multiset of the node | `look_others`, `cons_others`, `card_others_lt` | PROVED |
| equal views (D14 Lemma 3.3; B16 Lemmas 3.4, 3.6) | `others_of_same_node` | PROVED; same node, any fault model |
| one round of an active agent | `step_awake` | PROVED; the agent follows and is active in the round |
| a dormant agent (B16 Prop. 3.1, p. 10) | `step_dormant`, `dormant_conf` | PROVED; the agent follows, is not active |
| labels do not change | `label_const` | PROVED; the agent follows before `t` |
| invariant of one agent | `follows_invariant` | PROVED; true at round 0, kept by every followed round |
| agents with one action stay together (D14 Lemma 3.3) | `together_step` | PROVED; both follow, wake-up by visit, same node, same action |
| rounds since the wake-up (B16 Lemmas 3.1, 4.1) | `age_succ`, `age_eq_sub` | PROVED; `age_eq_sub`: wake schedule, `r` the first active round |
| admitted wake runs | `strong_iff`, `weak_iff`, `execOkK` | PROVED (`execOkK` by `rfl`) |
| start and true labels | `ByzRun.start_facts`, `ByzRun.label_true` | PROVED; `label_true`: nonfaulty agent |
| labels at a node (D14 Def. 3.1, p. 1:8) | `ByzRun.weak_labels` | PROVED; weak faults, distinct labels |
| `f + 1` witnesses (B16 Lemmas 3.2, 4.2) | `ByzRun.exists_nonfaulty` | PROVED; at least `f + 1` agents of the node show the property |
| a visit wakes (B16 Prop. 3.1, 4.2) | `ByzRun.awake_of_visit` | PROVED; the visited agent is nonfaulty, the visitor another agent |
| EXPLO wakes all (B16 Prop. 3.1, 4.2; D14 Thm 3.6) | `ByzRun.all_awake` | PROVED; the walker is active from `s` on and visits every node |
| first wake-up of a good agent (D14 Thm 3.6) | `firstGoodWake_spec` | PROVED; wake run |
| a cut run is admitted again | `ByzRun.extend` | PROVED; the agent followed before `t` |
| bounded register (model, V2) | `regBounded_strong`, `regBounded_weak`, `regBounded_strongK`, `regBounded_weakK` | PROVED; `Capped`, state frozen after `K` active rounds, `K` the same for all runs of the instance |
| cap under weak faults | `capped_of_labels` | PROVED; the next state reads only the labels of the others |
| EXPLO(N) (B16 p. 5) | `exploSeq`, `exploSeq_isUXS`, `pos_walk`, `explo_visits` | PROVED; connected, at most `N` nodes, the agent follows, is active and plays the list |
| the way back (B16 Prop. 3.2, 4.1; EST p. 22) | `retrace_push`, `retrace_pop`, `pos_back` | PROVED; `pos_back`: the agent follows, is active and plays the stack |

**Points of the printed texts that the later proofs must settle.**
* G1. D14 p. 1:7, "whenever a group of agents changes, they interrupt": read literally, a blacklisted
  agent that keeps joining and leaving interrupts for ever. The rule must be: interrupt when the
  nonblacklisted part of the group changes. Lemma 3.4 of D14 (p. 1:9) is false for the blacklist of
  Definition 3.1 (finding on hub task #7072); nothing here rests on it.
* G2. B16 p. 5: EXPLO leaves by (entry port + `x_i`) mod `d`, but the members of a tower may have
  entered by different ports. `exploSeq` uses `x_i` mod `d`, which depends on the node only, so
  co-located agents leave by one port.
* G3. B16 p. 21 stores the label set of the red agents. Under strong faults forged labels are
  unbounded, so a rule that stores this set is not `Capped`; it must store the numbers it uses (the
  size of the set, the rank of its own label), and test a tower index before it stores it.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs (IsUXS)

/-! ## A. The program -/

/-- The rule of a program: label, degree bound `D`, degree, arrival ports, the (shown label, state) of
the other agents at the node and the own state give the next state and the action. -/
abbrev GroupRule (St : Type) : Type :=
  ℕ → (D : ℕ) → ℕ → (Fin D → Fin D) → Multiset (Option ℕ × St) → St → St × AgentAct (Fin D)

/-- What a light shows: its label and the state that its register codes. -/
def seen (St : Type) [Denumerable St] {m D : ℕ} (l : GraphAgentMem m D (RegType true)) :
    Option ℕ × St := (l.label, Denumerable.ofNat St (l.reg : ℕ))

section program
variable {St : Type} [Denumerable St] (init : St) (dec : GroupRule St) (stop : St → Bool)

/-- **The program of a rule**: the register codes the state; the agent declares iff `stop` holds of
its state. -/
def groupProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode init : ℕ)⟩
  compute := fun D _ v =>
    (0, { v.own with reg := (Encodable.encode (dec (v.own.label.getD 0) D v.degree v.arrival
          (v.others.map (seen St)) (seen St v.own).2).1 : ℕ) },
      (dec (v.own.label.getD 0) D v.degree v.arrival (v.others.map (seen St)) (seen St v.own).2).2)
  output := fun _ => ⟨fun _ v => ⟨none, none, some (stop (seen St v.own).2), none⟩⟩

/-- The program is admissible for every parts record with local communication. -/
theorem groupProgram_admissible {X : Parts}
    (hX : X.communication = Assumptions.Model.Communication.Local.meaning) :
    X.uniformAdmissible (groupProgram init dec stop) := by
  intro h
  rw [hX] at h
  exact (Assumptions.Model.Communication.Local.isNone_iff.1 h).elim

end program

/-! ## B. Reading a run -/

section run
variable {St : Type} [Denumerable St] {init : St} {dec : GroupRule St} {stop : St → Bool}
  {w : GraphAgentInstance} {k : ℕ}

/-- A run of the program of a rule by `k` agents on the instance `w`. -/
abbrev GroupRun (init : St) (dec : GroupRule St) (stop : St → Bool) (k : ℕ)
    (w : GraphAgentInstance) : Type :=
  GraphAgentExecution ((groupProgram init dec stop).runAlgorithm k) w

/-- The agents of the program of a rule, run by `k` agents. -/
abbrev Agent (init : St) (dec : GroupRule St) (stop : St → Bool) (k : ℕ) : Type :=
  Fin ((groupProgram init dec stop).runAlgorithm k).program.agents

variable (e : GroupRun init dec stop k w)

/-- what the light of an agent shows: its reported label and its decoded state -/
noncomputable def shown (t : ℕ) (i : Agent init dec stop k) : Option ℕ × St :=
  (reportedLabel e t i, Denumerable.ofNat St ((e.conf t i).1.2.reg : ℕ))

/-- all agents at a node -/
noncomputable def here (t : ℕ) (v : Fin w.n) : Multiset (Option ℕ × St) :=
  (Finset.univ.filter fun a => agentPosition e t a = v).val.map (shown e t)

/-- the other agents at the node of `i` -/
noncomputable def others (t : ℕ) (i : Agent init dec stop k) : Multiset (Option ℕ × St) :=
  (Finset.univ.filter fun a => a ≠ i ∧ agentPosition e t a = agentPosition e t i).val.map
    (shown e t)

/-- the decision of `i` in round `t` -/
noncomputable def decision (t : ℕ) (i : Agent init dec stop k) : St × AgentAct (Fin w.D) :=
  dec ((reportedLabel e t i).getD 0) w.D (w.G.degree (agentPosition e t i))
    ((PortGraph.mask w.G).rev (agentPosition e t i)) (others e t i) (shown e t i).2

/-- the number of rounds before `t` in which `i` was active -/
noncomputable def age (t : ℕ) (i : Agent init dec stop k) : ℕ := by
  classical exact ((Finset.range t).filter fun s => i ∈ e.sched s).card

/-- The own light together with the lights of the others is the multiset of the node. -/
theorem cons_others (t : ℕ) (i : Agent init dec stop k) :
    shown e t i ::ₘ others e t i = here e t (agentPosition e t i) := by
  classical
  unfold others here
  have h : (Finset.univ.filter fun a => agentPosition e t a = agentPosition e t i) =
      Finset.cons i (Finset.univ.filter fun a => a ≠ i ∧ agentPosition e t a = agentPosition e t i)
        (by simp) := by
    ext a
    by_cases ha : a = i <;> simp [ha]
  rw [h, Finset.cons_val, Multiset.map_cons]

/-- **Equal views**, for any fault model: two agents at one node see the same multiset, their own
light included. -/
theorem others_of_same_node {t : ℕ} {i j : Agent init dec stop k}
    (h : agentPosition e t i = agentPosition e t j) :
    shown e t i ::ₘ others e t i = shown e t j ::ₘ others e t j := by
  rw [cons_others, cons_others, h]

/-- An agent sees fewer others than there are agents. -/
theorem card_others_lt (t : ℕ) (i : Agent init dec stop k) :
    (others e t i).card < ((groupProgram init dec stop).runAlgorithm k).program.agents := by
  classical
  unfold others
  rw [Multiset.card_map]
  refine lt_of_lt_of_eq (Finset.card_lt_card (t := Finset.univ) ?_) (Finset.card_fin _)
  refine Finset.ssubset_univ_iff.2 fun h => ?_
  have := h ▸ Finset.mem_univ i
  simp at this

/-- reading the present entries of a family of optional values -/
theorem map_filterMap_id {ι M X : Type*} (o : ι → Option M) (g : M → X) (sh : ι → X) (P : ι → Prop)
    [DecidablePred P] (h0 : ∀ a, ¬ P a → o a = none) (h1 : ∀ a, P a → ∃ m, o a = some m ∧ g m = sh a)
    (s : Multiset ι) : ((s.map o).filterMap id).map g = (s.filter P).map sh := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    by_cases ha : P a
    · obtain ⟨m, hm, hg⟩ := h1 a ha
      rw [Multiset.map_cons, hm, Multiset.filterMap_cons_some id (some m) _ rfl, Multiset.map_cons, ih,
        Multiset.filter_cons_of_pos _ ha, Multiset.map_cons, hg]
    · rw [Multiset.map_cons, h0 a ha, Multiset.filterMap_cons_none (f := id) none _ rfl, ih,
        Multiset.filter_cons_of_neg _ ha]

/-- **The engine shows `others`**: the view of the co-located agents, decoded, is `others e t i`. -/
theorem look_others (t : ℕ) (i : Agent init dec stop k) :
    ((collapseView ((graphAgentSystem w ((groupProgram init dec stop).runAlgorithm k).program).look
      (e.adv t) (fun j => (e.conf t j).1) i)).others).map (seen St) = others e t i := by
  unfold others
  rw [Finset.filter_val]
  refine map_filterMap_id ((graphAgentSystem w
    ((groupProgram init dec stop).runAlgorithm k).program).look (e.adv t)
    (fun j => (e.conf t j).1) i).others (seen St) (shown e t)
    (fun a => a ≠ i ∧ agentPosition e t a = agentPosition e t i)
    (fun a ha => ?_) (fun a ha => ⟨(e.conf t a).1.2, ?_, rfl⟩) Finset.univ.val
  · by_cases h1 : a = i
    · exact ite_eq_left h1
    · exact (ite_eq_right h1).trans (ite_eq_right fun h2 => ha ⟨h1, h2⟩)
  · exact (ite_eq_right ha.1).trans (ite_eq_left ha.2)

variable {e}

/-- **One round of an active agent** that follows the program: it moves by the action of its decision,
takes the new state and keeps its label. -/
theorem step_awake {t : ℕ} {i : Agent init dec stop k} (hf : e.FollowsStep t i)
    (hi : i ∈ e.sched t) :
    agentPosition e (t + 1) i =
        RetraceWalk.actMove w.G (agentPosition e t i) (decision e t i).2 ∧
      shown e (t + 1) i = (reportedLabel e t i, (decision e t i).1) := by
  have hstep : e.conf (t + 1) i = _ := hf
  have hd : decision e t i = dec ((reportedLabel e t i).getD 0) w.D _ _ _ _ := rfl
  rw [← look_others] at hd
  constructor
  · unfold agentPosition
    rw [hstep, step_active_position _ _ _ _ _ hi, hd]
    generalize hA : (dec _ _ _ _ _ _).2 = A
    refine Eq.trans (b := (graphAgentSystem w _).move (e.adv t) (fun j => (e.conf t j).1) i A)
      ?_ (by cases A <;> rfl)
    rw [← hA]; rfl
  · unfold shown reportedLabel
    rw [hstep, step_active_light _ _ _ _ _ hi, hd]
    exact Prod.ext rfl (Denumerable.ofNat_encode _)

/-- A dormant agent that follows the program does not change in the round. -/
theorem step_dormant {t : ℕ} {i : Agent init dec stop k} (hf : e.FollowsStep t i)
    (hi : i ∉ e.sched t) : e.conf (t + 1) i = e.conf t i :=
  RelaxedExecution.inactive_unchanged hf hi

/-- The label of an agent that followed so far is its label at round `0`. -/
theorem label_const {i : Agent init dec stop k} {t : ℕ} (hf : ∀ s < t, e.FollowsStep s i) :
    reportedLabel e t i = reportedLabel e 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih fun s hs => hf s (by omega)]
    by_cases hi : i ∈ e.sched t
    · exact congrArg Prod.fst (step_awake (hf t (by omega)) hi).2
    · unfold reportedLabel; rw [step_dormant (hf t (by omega)) hi]

/-- An agent that was dormant so far is as at round `0` ([Bouchard2016Byzantine], Prop. 3.1, p. 10). -/
theorem dormant_conf {i : Agent init dec stop k} {t : ℕ} (hf : ∀ s < t, e.FollowsStep s i)
    (hd : ∀ s < t, i ∉ e.sched s) : e.conf t i = e.conf 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [step_dormant (hf t (by omega)) (hd t (by omega)),
      ih (fun s hs => hf s (by omega)) fun s hs => hd s (by omega)]

/-- **Two agents that take the same action stay together** ([Dieudonne2014Mischief], Lemma 3.3). -/
theorem together_step {t : ℕ} {i j : Agent init dec stop k} (hfi : e.FollowsStep t i)
    (hfj : e.FollowsStep t j) (hw : WokenByVisit e)
    (hp : agentPosition e t i = agentPosition e t j)
    (ha : (decision e t i).2 = (decision e t j).2) :
    agentPosition e (t + 1) i = agentPosition e (t + 1) j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [(step_awake hfi (hw t i j hij hp.symm)).1, (step_awake hfj (hw t j i hij.symm hp)).1, hp, ha]

/-- The age of an agent is the number of rounds since its wake-up round `r`. -/
theorem age_eq_sub (hs : IsWakeSchedule e.sched) {i : Agent init dec stop k} {r : ℕ}
    (hr : i ∈ e.sched r) (hlt : ∀ s < r, i ∉ e.sched s) (t : ℕ) : age e t i = t - r := by
  classical
  unfold age
  have : ((Finset.range t).filter fun s => i ∈ e.sched s) = Finset.Ico r t := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra h; exact hlt s (by omega) h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, hs.mono h1 hr⟩
  rw [this, Nat.card_Ico]

/-- The age grows by one in an active round and stays in a dormant one. -/
theorem age_succ (t : ℕ) (i : Agent init dec stop k) :
    (i ∈ e.sched t → age e (t + 1) i = age e t i + 1) ∧
      (i ∉ e.sched t → age e (t + 1) i = age e t i) := by
  classical
  unfold age
  rw [Finset.range_add_one, Finset.filter_insert]
  constructor
  · intro h
    rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
  · intro h
    rw [ite_eq_right h]

/-- **Invariant of one agent**, for any program: a property of its configuration that holds at round
`0` and is kept by every round in which the agent follows holds as long as the agent has followed,
whatever the others do. -/
theorem follows_invariant {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (i : Fin p.agents)
    (P : ((graphAgentSystem w p).Pos × (graphAgentSystem w p).Light) × p.stateType → Prop) (t : ℕ)
    (h0 : P (e.conf 0 i))
    (hs : ∀ s < t, P (e.conf s i) → e.FollowsStep s i → P (e.conf (s + 1) i))
    (hf : ∀ s < t, e.FollowsStep s i) : P (e.conf t i) := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact hs t (Nat.lt_succ_self t)
      (ih (fun s h => hs s (Nat.lt_succ_of_lt h)) fun s h => hf s (Nat.lt_succ_of_lt h))
      (hf t (Nat.lt_succ_self t))

/-! ## C. Byzantine runs -/

/-- the facts of an admitted wake run with faulty set `F`; `weak`: labels are true -/
structure ByzRun (weak : Prop) (f : ℕ) (h : ((groupProgram init dec stop).runAlgorithm k).program.agents
    = w.team) (e : GroupRun init dec stop k w) (F : Set (Agent init dec stop k)) : Prop where
  small : AtMostFaulty f F
  follows : ∀ t, ∀ i ∉ F, e.FollowsStep t i
  good : ∀ i ∈ F, i ∉ goodTeamOf (p := ((groupProgram init dec stop).runAlgorithm k).program) (w := w)
  walks : ∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
    w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)
  labels : weak → ∀ t i, reportedLabel e t i = some (w.labels (Fin.cast h i))
  wake : WakeRun e
  board : ∀ t v, (e.adv t).board v = 0
  start : e.conf 0 = parts_strongU.initialConf w _ h

/-- The admitted wake runs of the strong Byzantine model are the runs `ByzRun False`. -/
theorem strong_iff (f : ℕ) (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team) :
    (WakeRun e ∧ e.conf 0 = parts_strongU.initialConf w _ h ∧
      parts_strongU.execOk (axes_strongU f) w h e) ↔ ∃ F, ByzRun False f h e F := by
  constructor
  · rintro ⟨hw, h0, ⟨F, h1, h2, h3, h4⟩, hb, -, -⟩
    exact ⟨F, h1, h2, h3, h4, False.elim, hw, hb rfl, h0⟩
  · rintro ⟨F, h1, h2, h3, h4, -, hw, hb, h0⟩
    exact ⟨hw, h0, ⟨F, h1, h2, h3, h4⟩, fun _ => hb, (fun h => by cases h), (fun h => by cases h)⟩

/-- The admitted wake runs of the weak Byzantine model are the runs `ByzRun True`. -/
theorem weak_iff (f : ℕ) (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team) :
    (WakeRun e ∧ e.conf 0 = parts_weakU.initialConf w _ h ∧
      parts_weakU.execOk (axes_weakU f) w h e) ↔ ∃ F, ByzRun True f h e F := by
  constructor
  · rintro ⟨hw, h0, ⟨F, h1, h2, hl, h3, h4⟩, hb, -, -⟩
    exact ⟨F, h1, h2, h3, h4, fun _ => hl, hw, hb rfl, h0⟩
  · rintro ⟨F, h1, h2, h3, h4, hl, hw, hb, h0⟩
    exact ⟨hw, h0, ⟨F, h1, h2, hl trivial, h3, h4⟩, fun _ => hb, (fun h => by cases h),
      (fun h => by cases h)⟩

variable {weak : Prop} {f : ℕ}
  {h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent init dec stop k)}

/-- At round `0` every agent, faulty or not, is on its start node with its true label and `init`. -/
theorem ByzRun.start_facts (R : ByzRun weak f h e F) (i : Agent init dec stop k) :
    agentPosition e 0 i = w.start (Fin.cast h i) ∧
      shown e 0 i = (some (w.labels (Fin.cast h i)), init) := by
  unfold agentPosition shown reportedLabel
  rw [R.start]
  exact ⟨rfl, Prod.ext rfl (Denumerable.ofNat_encode _)⟩

/-- A nonfaulty agent always shows its true label. -/
theorem ByzRun.label_true (R : ByzRun weak f h e F) (t : ℕ) {i : Agent init dec stop k}
    (hi : i ∉ F) : reportedLabel e t i = some (w.labels (Fin.cast h i)) :=
  (label_const fun s _ => R.follows s i hi).trans (congrArg Prod.fst (R.start_facts i).2)

/-- weak: the labels seen at a node are the labels of the agents there, each once -/
theorem ByzRun.weak_labels (R : ByzRun True f h e F) (hinj : Function.Injective w.labels)
    (t : ℕ) (v : Fin w.n) : ((here e t v).map Prod.fst).Nodup ∧
      ∀ i, some (w.labels (Fin.cast h i)) ∈ (here e t v).map Prod.fst ↔ agentPosition e t i = v := by
  classical
  have hm : (here e t v).map Prod.fst = (Finset.univ.filter fun a => agentPosition e t a = v).val.map
      fun a => some (w.labels (Fin.cast h a)) := by
    unfold here
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => R.labels trivial t a
  have hi : Function.Injective fun a : Agent init dec stop k => some (w.labels (Fin.cast h a)) :=
    fun a b hab => Fin.cast_injective h (hinj (Option.some.inj hab))
  rw [hm]
  refine ⟨(Finset.nodup _).map hi, fun i => ?_⟩
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, hab⟩
    rw [← hi hab]
    exact (Finset.mem_filter.1 (Finset.mem_def.2 ha)).2
  · intro hv
    exact ⟨i, Finset.mem_def.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩), rfl⟩

/-- `f + 1` agents of a kind at a node: one is not faulty, and it shows its true label -/
theorem ByzRun.exists_nonfaulty (R : ByzRun weak f h e F) (t : ℕ) (v : Fin w.n)
    (P : Option ℕ × St → Prop) [DecidablePred P] (hc : f + 1 ≤ ((here e t v).filter P).card) :
    ∃ i ∉ F, agentPosition e t i = v ∧ P (some (w.labels (Fin.cast h i)), (shown e t i).2) := by
  classical
  by_contra hno
  push Not at hno
  unfold here at hc
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val] at hc
  have hsub : (((Finset.univ.filter fun a => agentPosition e t a = v).filter (P ∘ shown e t) :
      Finset (Agent init dec stop k)) : Set (Agent init dec stop k)) ⊆ F := by
    intro a ha
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at ha
    by_contra haF
    refine hno a haF ha.1 ?_
    rw [← R.label_true t haF]
    exact ha.2
  have := Set.ncard_le_ncard hsub R.small.1
  rw [Set.ncard_coe_finset] at this
  have := R.small.2
  omega

/-! ## D. Wake-up -/

/-- An agent on the start node of another, nonfaulty agent `j`: `j` is active in this round
([Bouchard2016Byzantine], Prop. 3.1, p. 10). -/
theorem ByzRun.awake_of_visit (R : ByzRun weak f h e F) {t : ℕ} {i j : Agent init dec stop k}
    (hij : i ≠ j) (hj : j ∉ F) (hp : agentPosition e t i = agentPosition e 0 j) :
    j ∈ e.sched t := by
  by_contra hn
  have hd : e.conf t j = e.conf 0 j := dormant_conf (fun s _ => R.follows s j hj)
    fun s hs hs' => hn (R.wake.1.mono hs.le hs')
  refine hn (R.wake.2.1 t j i hij.symm (hp.trans ?_))
  unfold agentPosition; rw [hd]

/-- a walk that visits every node wakes every nonfaulty agent -/
theorem ByzRun.all_awake (R : ByzRun weak f h e F) {i : Agent init dec stop k} {s L : ℕ}
    (hi : i ∈ e.sched s) (hv : ∀ v, ∃ j ≤ L, agentPosition e (s + j) i = v)
    {j : Agent init dec stop k} (hj : j ∉ F) : j ∈ e.sched (s + L) := by
  rcases eq_or_ne i j with rfl | hij
  · exact R.wake.1.mono (Nat.le_add_right _ _) hi
  · obtain ⟨m, hm, hp⟩ := hv (agentPosition e 0 j)
    exact R.wake.1.mono (by omega) (R.awake_of_visit hij hj hp)

/-- `firstGoodWake e` is the first round in which a good agent is active
(the start of the time of [Dieudonne2014Mischief], Theorem 3.6, p. 1:10). -/
theorem firstGoodWake_spec (hw : WakeRun e) :
    (∃ i ∈ goodTeamOf (p := ((groupProgram init dec stop).runAlgorithm k).program) (w := w),
      i ∈ e.sched (firstGoodWake e)) ∧
    ∀ t < firstGoodWake e, ∀ i ∈ goodTeamOf
      (p := ((groupProgram init dec stop).runAlgorithm k).program) (w := w), i ∉ e.sched t := by
  classical
  have hg := hw.2.2
  have hfg : firstGoodWake e = Nat.find hg := by
    unfold firstGoodWake; rw [dite_eq_left hg]
  rw [hfg]
  exact ⟨Nat.find_spec hg, fun t ht i hi his => Nat.find_min hg ht ⟨i, hi, his⟩⟩

/-! ## E. The register -/

/-- An action keeps the agent on its node or moves it along an edge. -/
theorem actMove_walk (u : Fin w.n) (a : AgentAct (Fin w.D)) :
    RetraceWalk.actMove w.G u a = u ∨ w.H.Adj u (RetraceWalk.actMove w.G u a) := by
  cases a with
  | stay => exact Or.inl rfl
  | terminate => exact Or.inl rfl
  | leave p =>
    by_cases hp : p.val < w.G.degree u
    · right
      rw [RetraceWalk.actMove, ite_eq_left hp]
      exact (w.compat _ _).2 ⟨p, hp, rfl⟩
    · left
      rw [RetraceWalk.actMove, ite_eq_right hp]

/-- the run `e` up to round `t`, then every agent awake and following the program -/
noncomputable def cutConf (e : GroupRun init dec stop k w) (t : ℕ) : ℕ → Configuration
    (graphAgentSystem w ((groupProgram init dec stop).runAlgorithm k).program)
    ((groupProgram init dec stop).runAlgorithm k).program.stateType
  | 0 => e.conf t
  | n + 1 => Common.step _ (((groupProgram init dec stop).runAlgorithm k).program.toAlgorithm w)
      Set.univ ⟨fun _ => 0, ()⟩ (cutConf e t n)

/-- The run `e` up to round `t`, continued by `cutConf`. -/
noncomputable def cutRun (e : GroupRun init dec stop k w) (t : ℕ) : GroupRun init dec stop k w where
  conf s := if s ≤ t then e.conf s else cutConf e t (s - t)
  sched s := if s < t then e.sched s else Set.univ
  adv s := if s < t then e.adv s else ⟨fun _ => 0, ()⟩

/-- Up to round `t` the cut run has the configurations of `e`. -/
theorem cutRun_conf {t s : ℕ} (hs : s ≤ t) : (cutRun e t).conf s = e.conf s := ite_eq_left hs

/-- Before round `t` the cut run has the schedule of `e`. -/
theorem cutRun_sched_lt {t s : ℕ} (hs : s < t) : (cutRun e t).sched s = e.sched s := ite_eq_left hs

/-- From round `t` on every agent is active in the cut run. -/
theorem cutRun_sched_ge {t s : ℕ} (hs : t ≤ s) : (cutRun e t).sched s = Set.univ :=
  ite_eq_right (by omega)

/-- Before round `t` an agent follows the program in the cut run if it does in `e`. -/
theorem cutRun_follows_lt {t s : ℕ} (hs : s < t) {i : Agent init dec stop k}
    (hf : e.FollowsStep s i) : (cutRun e t).FollowsStep s i := by
  unfold RelaxedExecution.FollowsStep
  rw [cutRun_conf (by omega), cutRun_conf (by omega), cutRun_sched_lt hs,
    show (cutRun e t).adv s = e.adv s from ite_eq_left hs]
  exact hf

/-- From round `t` on every agent follows the program in the cut run. -/
theorem cutRun_follows_ge {t s : ℕ} (hs : t ≤ s) (i : Agent init dec stop k) :
    (cutRun e t).FollowsStep s i := by
  have h2 : (cutRun e t).conf s = cutConf e t (s - t) := by
    rcases hs.eq_or_lt with rfl | hlt
    · rw [cutRun_conf le_rfl, Nat.sub_self]; rfl
    · exact ite_eq_right (by omega)
  have h1 : (cutRun e t).conf (s + 1) = cutConf e t (s - t + 1) := by
    rw [show s - t + 1 = s + 1 - t by omega]
    exact ite_eq_right (by omega)
  unfold RelaxedExecution.FollowsStep
  rw [h1, h2, cutRun_sched_ge hs,
    show (cutRun e t).adv s = ⟨fun _ => 0, ()⟩ from ite_eq_right (by omega)]
  rfl

/-- a run cut at round `t` continues with an agent that followed so far as a nonfaulty agent -/
theorem ByzRun.extend (R : ByzRun weak f h e F) {t : ℕ} {i : Agent init dec stop k}
    (hf : ∀ s < t, e.FollowsStep s i) :
    ∃ (e' : GroupRun init dec stop k w) (F' : Set (Agent init dec stop k)),
      ByzRun weak f h e' F' ∧ i ∉ F' ∧ F' ⊆ F ∧ ∀ s ≤ t, e'.conf s = e.conf s := by
  have hpos : ∀ s ≤ t, ∀ j, agentPosition (cutRun e t) s j = agentPosition e s j := fun s hs j => by
    unfold agentPosition; rw [cutRun_conf hs]
  refine ⟨cutRun e t, F \ {i}, ?_, fun hi => hi.2 rfl, Set.sdiff_subset, fun s hs => cutRun_conf hs⟩
  constructor
  · exact ⟨R.small.1.subset Set.sdiff_subset,
      (Set.ncard_le_ncard Set.sdiff_subset R.small.1).trans R.small.2⟩
  · intro s j hj
    rcases lt_or_ge s t with hs | hs
    · refine cutRun_follows_lt hs ?_
      by_cases hji : j = i
      · exact hji ▸ hf s hs
      · exact R.follows s j fun hjF => hj ⟨hjF, hji⟩
    · exact cutRun_follows_ge hs j
  · exact fun j hj => R.good j hj.1
  · intro s j hj
    rcases lt_or_ge s t with hs | hs
    · rw [hpos s hs.le, hpos (s + 1) hs]
      exact R.walks s j hj.1
    · rw [(step_awake (cutRun_follows_ge hs j) (by rw [cutRun_sched_ge hs]; trivial)).1]
      exact actMove_walk _ _
  · intro hw s j
    rcases le_or_gt s t with hs | hs
    · unfold reportedLabel
      rw [cutRun_conf hs]
      exact R.labels hw s j
    · induction s, hs using Nat.le_induction with
      | base =>
        refine (congrArg Prod.fst (step_awake (cutRun_follows_ge le_rfl j)
          (by rw [cutRun_sched_ge le_rfl]; trivial)).2).trans ?_
        show reportedLabel (cutRun e t) t j = _
        unfold reportedLabel
        rw [cutRun_conf le_rfl]
        exact R.labels hw t j
      | succ s hs ih =>
        have hs' : t ≤ s := by omega
        exact (congrArg Prod.fst (step_awake (cutRun_follows_ge hs' j)
          (by rw [cutRun_sched_ge hs']; trivial)).2).trans ih
  · refine ⟨fun s j hj => ?_, fun s j l hjl hp => ?_, ?_⟩
    · rcases lt_or_ge (s + 1) t with hs | hs
      · rw [cutRun_sched_lt hs]
        rw [cutRun_sched_lt (by omega)] at hj
        exact R.wake.1 s j hj
      · rw [cutRun_sched_ge hs]; trivial
    · rcases lt_or_ge s t with hs | hs
      · rw [cutRun_sched_lt hs]
        rw [hpos s hs.le, hpos s hs.le] at hp
        exact R.wake.2.1 s j l hjl hp
      · rw [cutRun_sched_ge hs]; trivial
    · obtain ⟨-, j, hj, -⟩ := R.wake.2.2
      exact ⟨t, j, hj, by rw [cutRun_sched_ge le_rfl]; trivial⟩
  · intro s v
    rcases lt_or_ge s t with hs | hs
    · rw [show (cutRun e t).adv s = e.adv s from ite_eq_left hs]
      exact R.board s v
    · rw [show (cutRun e t).adv s = ⟨fun _ => 0, ()⟩ from ite_eq_right (by omega)]
  · rw [cutRun_conf (Nat.zero_le _)]
    exact R.start

/-- the views an agent can have of the others: fewer than the team; true labels if `weak` -/
def Views (St : Type) (weak : Prop) (w : GraphAgentInstance) : Set (Multiset (Option ℕ × St)) :=
  {o | o.card < w.team ∧ (weak → ∀ x ∈ o, ∃ j, x.1 = some (w.labels j))}

/-- **the cap**: one decision has finitely many next states over all views -/
def Capped (dec : GroupRule St) (weak : Prop) (w : GraphAgentInstance) : Prop :=
  ∀ (j : Fin w.team) (d : ℕ) (arr : Fin w.D → Fin w.D) (s : St),
    ((fun o => (dec (w.labels j) w.D d arr o s).1) '' Views St weak w).Finite

/-- Every view of an admitted run is in `Views`. -/
theorem ByzRun.others_mem_views (R : ByzRun weak f h e F) (t : ℕ) (i : Agent init dec stop k) :
    others e t i ∈ Views St weak w := by
  refine ⟨h ▸ card_others_lt e t i, fun hw x hx => ?_⟩
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
  exact ⟨_, R.labels hw t a⟩

/-- the states of the first `K` active rounds, over all runs -/
theorem finite_states (init : St) (dec : GroupRule St) (stop : St → Bool) (weak : Prop)
    (w : GraphAgentInstance) (hc : Capped dec weak w) (K : ℕ) :
    ∃ A : Set St, A.Finite ∧ ∀ (k f : ℕ)
      (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init dec stop k w) (F : Set (Agent init dec stop k)), ByzRun weak f h e F →
      ∀ i ∉ F, ∀ t, age e t i ≤ K → (shown e t i).2 ∈ A := by
  induction K with
  | zero =>
    refine ⟨{init}, Set.finite_singleton _, fun k f h e F R i hi t => ?_⟩
    induction t with
    | zero => intro _; exact congrArg Prod.snd (R.start_facts i).2
    | succ t ih =>
      intro ha
      by_cases hs : i ∈ e.sched t
      · rw [(age_succ t i).1 hs] at ha; omega
      · rw [(age_succ t i).2 hs] at ha
        have := ih ha
        unfold shown at this ⊢
        rwa [step_dormant (R.follows t i hi) hs]
  | succ K ihK =>
    obtain ⟨A, hA, hK⟩ := ihK
    refine ⟨A ∪ ⋃ j : Fin w.team, ⋃ d ∈ Set.Iic w.D, ⋃ arr : Fin w.D → Fin w.D, ⋃ s ∈ A,
      (fun o => (dec (w.labels j) w.D d arr o s).1) '' Views St weak w, ?_, ?_⟩
    · exact hA.union (Set.finite_iUnion fun j => (Set.finite_Iic _).biUnion fun d _ =>
        Set.finite_iUnion fun arr => hA.biUnion fun s _ => hc j d arr s)
    · intro k f h e F R i hi t
      induction t with
      | zero => intro _; exact Or.inl (hK k f h e F R i hi 0 (by simp [age]))
      | succ t ih =>
        intro ha
        by_cases hs : i ∈ e.sched t
        · rw [(age_succ t i).1 hs] at ha
          right
          rw [(step_awake (R.follows t i hi) hs).2]
          simp only [Set.mem_iUnion]
          refine ⟨Fin.cast h i, w.G.degree (agentPosition e t i), w.G.degree_le _,
            (PortGraph.mask w.G).rev (agentPosition e t i), (shown e t i).2,
            hK k f h e F R i hi t (by omega), others e t i, R.others_mem_views t i, ?_⟩
          unfold decision
          rw [R.label_true t hi]
          rfl
        · rw [(age_succ t i).2 hs] at ha
          have := ih ha
          unfold shown at this ⊢
          rwa [step_dormant (R.follows t i hi) hs]

/-- The register bound, for a set `S` of registers held by agents that followed so far. -/
theorem regBounded_aux (init : St) (dec : GroupRule St) (stop : St → Bool)
    (w : GraphAgentInstance) (f k K : ℕ) (weak : Prop) (hc : Capped dec weak w)
    (hz : ∀ h (e : GroupRun init dec stop k w) F, ByzRun weak f h e F → ∀ i ∉ F, ∀ t,
      ∃ s ≤ t, age e s i ≤ K ∧ (shown e t i).2 = (shown e s i).2)
    (S : Set ((groupProgram init dec stop).runAlgorithm k).program.Reg)
    (hS : ∀ r ∈ S, ∃ h, ∃ (e : GroupRun init dec stop k w) (F : _) (t : ℕ) (i : _),
      ByzRun weak f h e F ∧ (∀ s < t, e.FollowsStep s i) ∧ (e.conf t i).1.2.reg = r) :
    BddAbove (((groupProgram init dec stop).runAlgorithm k).program.regBits '' S) := by
  obtain ⟨A, hA, hK⟩ := finite_states init dec stop weak w hc K
  refine ((hA.image fun s => Nat.size (Encodable.encode s)).subset ?_).bddAbove
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨h, e, F, t, i, R, hf, rfl⟩ := hS r hr
  obtain ⟨e', F', R', hi, -, hconf⟩ := R.extend hf
  obtain ⟨s, -, hs, heq⟩ := hz h e' F' R' i hi t
  refine ⟨(shown e t i).2, ?_, ?_⟩
  · have h1 : (shown e t i).2 = (shown e' t i).2 := by
      unfold shown; rw [hconf t le_rfl]
    rw [h1, heq]
    exact hK k f h e' F' R' i hi s hs
  · show Nat.size (Encodable.encode (Denumerable.ofNat St _)) = _
    exact congrArg Nat.size (Denumerable.encode_ofNat _)

/-- **The register is bounded under strong faults** (reading V2 of `FaultBudgetRows.lean`): decisions
are capped, and in every run the state of a nonfaulty agent at any time is one that it had at an age
of at most `K`; `K` is the same for all runs. -/
theorem regBounded_strong (init : St) (dec : GroupRule St) (stop : St → Bool)
    (w : GraphAgentInstance) (f k K : ℕ) (hc : Capped dec False w)
    (hz : ∀ h (e : GroupRun init dec stop k w) F, ByzRun False f h e F → ∀ i ∉ F, ∀ t,
      ∃ s ≤ t, age e s i ≤ K ∧ (shown e t i).2 = (shown e s i).2) :
    parts_strongU.RegBoundedOnW (axes_strongU f) w
      ((groupProgram init dec stop).runAlgorithm k).program := by
  refine regBounded_aux init dec stop w f k K False hc hz _ ?_
  rintro r ⟨h, e, t, i, hw, h0, hok, hf, -, hr⟩
  obtain ⟨F, R⟩ := (strong_iff f h).1 ⟨hw, h0, hok⟩
  exact ⟨h, e, F, t, i, R, hf, hr⟩

/-- **The register is bounded under weak faults**: as `regBounded_strong`, with a cap over the views
with true labels only. -/
theorem regBounded_weak (init : St) (dec : GroupRule St) (stop : St → Bool)
    (w : GraphAgentInstance) (f k K : ℕ) (hc : Capped dec True w)
    (hz : ∀ h (e : GroupRun init dec stop k w) F, ByzRun True f h e F → ∀ i ∉ F, ∀ t,
      ∃ s ≤ t, age e s i ≤ K ∧ (shown e t i).2 = (shown e s i).2) :
    parts_weakU.RegBoundedOnW (axes_weakU f) w
      ((groupProgram init dec stop).runAlgorithm k).program := by
  refine regBounded_aux init dec stop w f k K True hc hz _ ?_
  rintro r ⟨h, e, t, i, hw, h0, hok, hf, -, hr⟩
  obtain ⟨F, R⟩ := (weak_iff f h).1 ⟨hw, h0, hok⟩
  exact ⟨h, e, F, t, i, R, hf, hr⟩

end run

/-! ## F. EXPLO and the way back -/

/-- **EXPLO**: a universal exploration sequence for every size bound `N`, chosen from `exists_uxs`. -/
noncomputable def exploSeq : ℕ → List ℕ := Rows.KowalskiUXS.exists_uxs.choose

/-- The constant of the length `exploC * (N + 1) ^ 6` of `exploSeq N`. -/
noncomputable def exploC : ℕ := Rows.KowalskiUXS.exists_uxs.choose_spec.choose

/-- `exploSeq` is a universal exploration sequence of length `exploC * (N + 1) ^ 6`. -/
theorem exploSeq_isUXS : IsUXS exploSeq exploC :=
  Rows.KowalskiUXS.exists_uxs.choose_spec.choose_spec

/-- the action "leave by port `p mod d`" -/
def portAct (D d p : ℕ) : AgentAct (Fin D) :=
  if hp : p % d < d ∧ p % d < D then .leave ⟨p % d, hp.2⟩ else .stay

/-- what the agent stores when it acts: the way back, coded as in `RetraceWalk.retrace` -/
def pushOf {D : ℕ} (d : ℕ) (arr : Fin D → Fin D) : AgentAct (Fin D) → ℕ
  | .leave p => if p.val < d then (arr p).val + 1 else 0
  | _ => 0

/-- the action for one stored entry -/
def popAct (D : ℕ) : ℕ → AgentAct (Fin D)
  | 0 => .stay
  | r + 1 => if hr : r < D then .leave ⟨r, hr⟩ else .stay

section walk
variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The action `portAct` is one step of `RetraceWalk.follow`. -/
theorem actMove_portAct (u : V) (p : ℕ) :
    RetraceWalk.actMove G u (portAct D (G.degree u) p) = RetraceWalk.follow G u [p] := by
  unfold portAct
  rw [RetraceWalk.follow]
  by_cases hp : p % G.degree u < G.degree u ∧ p % G.degree u < D
  · rw [dite_eq_left hp, dite_eq_left hp, RetraceWalk.follow, RetraceWalk.actMove, ite_eq_left hp.1]
  · rw [dite_eq_right hp, dite_eq_right hp, RetraceWalk.follow, RetraceWalk.actMove]

/-- Storing the way back of an action keeps the node that the stack leads to. -/
theorem retrace_push (u : V) (a : AgentAct (Fin D)) (st : List ℕ) :
    RetraceWalk.retrace G (RetraceWalk.actMove G u a)
      (pushOf (G.degree u) ((PortGraph.mask G).rev u) a :: st) = RetraceWalk.retrace G u st := by
  cases a with
  | stay => rfl
  | terminate => rfl
  | leave p =>
    by_cases hp : p.val < G.degree u
    · have hr : (PortGraph.mask G).rev u p = G.rev u p := ite_eq_left hp
      simp only [RetraceWalk.actMove, pushOf, ite_eq_left hp, hr]
      rw [RetraceWalk.retrace, dite_eq_left ⟨Fin.isLt _, G.rev_valid u p hp⟩]
      exact congrArg (RetraceWalk.retrace G · st) (G.rev_spec u p hp)
    · simp only [RetraceWalk.actMove, pushOf, ite_eq_right hp]
      rfl

/-- Playing the top entry of the stack is one step of `RetraceWalk.retrace`. -/
theorem retrace_pop (u : V) (c : ℕ) (st : List ℕ) :
    RetraceWalk.retrace G (RetraceWalk.actMove G u (popAct D c)) st =
      RetraceWalk.retrace G u (c :: st) := by
  cases c with
  | zero => rfl
  | succ r =>
    rw [RetraceWalk.retrace, popAct]
    by_cases h1 : r < D
    · by_cases h2 : r < G.degree u
      · rw [dite_eq_left h1, dite_eq_left ⟨h1, h2⟩, RetraceWalk.actMove, ite_eq_left h2]
      · rw [dite_eq_left h1, dite_eq_right fun h => h2 h.2, RetraceWalk.actMove, ite_eq_right h2]
    · rw [dite_eq_right h1, dite_eq_right fun h => h1 h.1, RetraceWalk.actMove]

end walk

section explo
variable {St : Type} [Denumerable St] {init : St} {dec : GroupRule St} {stop : St → Bool}
  {w : GraphAgentInstance} {k : ℕ} {e : GroupRun init dec stop k w}

/-- An agent that plays the port list `u` from round `s` on is where `RetraceWalk.follow` leads. -/
theorem pos_walk {i : Agent init dec stop k} {s : ℕ} (u : List ℕ) (hf : ∀ t, e.FollowsStep t i)
    (hw : ∀ j < u.length, i ∈ e.sched (s + j)) (ha : ∀ j (hj : j < u.length),
      (decision e (s + j) i).2 = portAct w.D (w.G.degree (agentPosition e (s + j) i)) u[j]) :
    ∀ j ≤ u.length, agentPosition e (s + j) i =
      RetraceWalk.follow w.G (agentPosition e s i) (u.take j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [← Nat.add_assoc, (step_awake (hf _) (hw j hj)).1, ha j hj, actMove_portAct, ih (by omega),
      List.take_succ_eq_append_getElem hj, RetraceWalk.follow_append]

/-- **EXPLO(N) visits every node** of an instance with at most `N` nodes -/
theorem explo_visits {i : Agent init dec stop k} {s N : ℕ} (hc : w.H.Connected) (hN : w.n ≤ N)
    (hf : ∀ t, e.FollowsStep t i) (hw : ∀ j < (exploSeq N).length, i ∈ e.sched (s + j))
    (ha : ∀ j (hj : j < (exploSeq N).length), (decision e (s + j) i).2 =
      portAct w.D (w.G.degree (agentPosition e (s + j) i)) (exploSeq N)[j]) (v : Fin w.n) :
    ∃ j ≤ (exploSeq N).length, agentPosition e (s + j) i = v := by
  obtain ⟨j, hj, hv⟩ := exploSeq_isUXS.2.2 N w.G w.H w.compat hc (by simpa using hN)
    (agentPosition e s i) v
  exact ⟨j, hj, (pos_walk _ hf hw ha j hj).trans hv⟩

/-- **The way back** -/
theorem pos_back {i : Agent init dec stop k} (hf : ∀ t, e.FollowsStep t i) :
    ∀ (st : List ℕ) (s : ℕ), (∀ j < st.length, i ∈ e.sched (s + j)) →
      (∀ j (hj : j < st.length), (decision e (s + j) i).2 = popAct w.D st[j]) →
      agentPosition e (s + st.length) i = RetraceWalk.retrace w.G (agentPosition e s i) st
  | [], _, _, _ => rfl
  | c :: st, s, hw, ha => by
    have h0 := (step_awake (hf s) (hw 0 (by simp))).1
    have h1 : (decision e s i).2 = popAct w.D c := ha 0 (by simp)
    have ih := pos_back hf st (s + 1)
      (fun j hj => by
        have := hw (j + 1) (by simpa using hj)
        rwa [show s + 1 + j = s + (j + 1) by omega])
      (fun j hj => by
        have := ha (j + 1) (by simpa using hj)
        rw [show s + 1 + j = s + (j + 1) by omega]
        simpa using this)
    rw [h0, h1, retrace_pop] at ih
    rw [← ih, List.length_cons]
    congr 1
    omega

end explo

section extra
variable {St : Type} [Denumerable St] {init : St} {dec : GroupRule St} {stop : St → Bool}
  {w : GraphAgentInstance} {k : ℕ} {e : GroupRun init dec stop k w}

/-- An agent declares iff `stop` holds of its state. -/
theorem flag_eq (t : ℕ) (i : Agent init dec stop k) :
    flagOf (algorithmOutput e t i) = stop (shown e t i).2 := rfl

/-- The register condition does not depend on the knowledge of the size (strong faults). -/
theorem regBounded_strongK (f : ℕ) (p : GraphAgentProgram) :
    parts_strongK.RegBoundedOnW (axes_strongK f) w p =
      parts_strongU.RegBoundedOnW (axes_strongU f) w p := rfl

/-- The register condition does not depend on the knowledge of the size (weak faults). -/
theorem regBounded_weakK (f : ℕ) (p : GraphAgentProgram) :
    parts_weakK.RegBoundedOnW (axes_weakK f) w p =
      parts_weakU.RegBoundedOnW (axes_weakU f) w p := rfl

/-- The admitted runs do not depend on the knowledge of the size. -/
theorem execOkK (f : ℕ) (h) :
    (parts_strongK.execOk (axes_strongK f) w h e = parts_strongU.execOk (axes_strongU f) w h e) ∧
      (parts_weakK.execOk (axes_weakK f) w h e = parts_weakU.execOk (axes_weakU f) w h e) :=
  ⟨rfl, rfl⟩

example : parts_weakU.uniformAdmissible (groupProgram init dec stop) :=
  groupProgram_admissible _ _ _ rfl
example : parts_strongK.uniformAdmissible (groupProgram init dec stop) :=
  groupProgram_admissible _ _ _ rfl

omit [Denumerable St] in
/-- Under weak faults a rule whose next state reads only the labels of the others is capped. -/
theorem capped_of_labels (hd : ∀ l d arr o o' s, o.map Prod.fst = o'.map Prod.fst →
    (dec l w.D d arr o s).1 = (dec l w.D d arr o' s).1) : Capped dec True w := by
  classical
  intro j d arr s
  let L : Multiset (Option ℕ) := (Finset.univ.val.map fun j => some (w.labels j))
  have hfin : ((fun o => o.map Prod.fst) '' Views St True w).Finite := by
    refine ((w.team • L).powerset.toFinset.finite_toSet).subset ?_
    rintro _ ⟨o, ho, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ o.map Prod.fst
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨j, hj⟩ := ho.2 trivial y hy
      have h1 : 1 ≤ L.count y.1 := Multiset.one_le_count_iff_mem.2
        (Multiset.mem_map.2 ⟨j, Finset.mem_def.1 (Finset.mem_univ j), hj.symm⟩)
      have h2 := Multiset.count_le_card y.1 (o.map Prod.fst)
      rw [Multiset.card_map] at h2
      rw [Multiset.count_nsmul]
      have h3 : (o.map Prod.fst).count y.1 ≤ w.team * 1 := by have := ho.1; omega
      exact h3.trans (Nat.mul_le_mul_left _ h1)
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  let g : Multiset (Option ℕ) → St := fun m =>
    if hm : ∃ o : Multiset (Option ℕ × St), o.map Prod.fst = m
    then (dec (w.labels j) w.D d arr hm.choose s).1 else s
  refine (hfin.image g).subset ?_
  rintro _ ⟨o, ho, rfl⟩
  refine ⟨_, ⟨o, ho, rfl⟩, ?_⟩
  have hm : ∃ o' : Multiset (Option ℕ × St), o'.map Prod.fst = o.map Prod.fst := ⟨o, rfl⟩
  show (if hm : _ then _ else _) = _
  rw [dite_eq_left hm]
  exact hd _ _ _ _ _ _ hm.choose_spec

end extra

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
