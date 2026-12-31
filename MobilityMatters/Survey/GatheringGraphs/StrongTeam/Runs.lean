module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

@[expose] public section

/-!
# Facts on the runs of strong teams, the base for [Bouchard2022Polynomial], Theorem 4.1

Hub task #7145. The file proves for the runs `TeamRun` of `StrongTeamRows.lean` (agents may share a
start, `WokenByNonDormant`) what `FaultBudget/Shared.lean` proves for the runs `ByzRun` (wake-up
`WokenByVisit`). **Theorem 4.1 (p. 34) is not proved here**, and its proof in the paper has not been
checked. No survey row is proved here.

Source: B22 = [Bouchard2022Polynomial]: shared starts p. 2; wake-up and Byzantine agents p. 3; time
p. 4; Theorem 4.1 p. 34.

**Setting.** `StrongRun f h e F` lists the facts of an admitted run `e` of the program of a rule
(`Shared.groupProgram`) with the faulty set `F`. "Nonfaulty" means: outside `F`; the good agents of the
model are among the nonfaulty ones. "Dormant" in round `t` means: not in `e.sched t`.

**What shared starts change.** A visitor wakes an agent only if the visitor is not dormant itself. Two
dormant agents on one start see each other and sleep on (`dormant_visit_sleeps`). So
`ByzRun.awake_of_visit` is false here without a hypothesis on the visitor. In exchange, nonfaulty
agents with one start always wake in the same round (`StrongRun.sched_iff_of_same_start`).

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| admitted runs (B22 pp. 2-4) | `StrongRun`, `team_iff` | DEFINED; PROVED |
| link to the runs with distinct starts | `strongRun_of_byzRun`, `strongRun_iff_byzRun` | PROVED; the second: distinct starts |
| start and true labels | `StrongRun.start_facts`, `StrongRun.label_true` | PROVED; `label_true`: nonfaulty agent |
| `f + 1` witnesses | `StrongRun.exists_nonfaulty_mem`, `StrongRun.exists_nonfaulty` | PROVED; at least `f + 1` agents, resp. `f + 1` agents of the node that show the property |
| equal views at one node | `Shared.others_of_same_node` | reused: any run, same node |
| a dormant agent is as at the start | `StrongRun.dormant_facts` | PROVED; nonfaulty, dormant in round `t` |
| the company of a dormant agent (p. 3) | `dormant_company` | PROVED; wake run, the agent is dormant in round `t`, another agent on its node |
| agents of one node are all awake or all dormant (p. 3) | `sched_iff_of_same_node` | PROVED; wake run, same node |
| agents of one start wake together (p. 3) | `StrongRun.sched_iff_of_same_start`, `StrongRun.age_eq_of_same_start` | PROVED; both nonfaulty, same start |
| agents with one action stay together | `together_step` | PROVED; wake run, both follow in the round, same node, same action |
| agents with one state and one decision stay together | `together_step_state`, `together_run` | PROVED; wake run, both follow, same node, same state, and same decision (`together_run`: in every round of the interval in which they are still together with one state) |
| a non-dormant visitor wakes (p. 3) | `StrongRun.awake_of_nonDormant` | PROVED; nonfaulty agent `j`, another agent `i` on the start of `j`, and `i` has another start, or was active, or has moved by then |
| an awake visitor wakes (p. 3) | `StrongRun.awake_of_visit` | PROVED; nonfaulty `j`, another agent `i` on the start of `j` in round `t`, `i` active in some round `s ≤ t` |
| the hypothesis on the visitor is needed | `dormant_visit_sleeps` | PROVED; for every `f` and `N ≥ 4`, an admitted strong team |
| a walk through all nodes wakes all | `StrongRun.all_awake` | PROVED; the walker is active in round `s` and visits every node in rounds `s..s+L`; every nonfaulty agent wakes |
| EXPLO in a graph with at most `N` nodes wakes all | `StrongRun.explo_wakes` | PROVED; connected, `w.n ≤ N`, nonfaulty walker, active in round `s`, plays `exploSeq N` from `s` on |
| all awake one EXPLO after the first good wake-up | `StrongRun.all_awake_after_first` | PROVED; connected, `w.n ≤ N`, every nonfaulty agent plays `exploSeq N` from its wake-up on |
| first wake-up of a good agent (time, p. 4) | `first_good_wake` | PROVED; wake run |
| a cut run is admitted again | `StrongRun.extend` | PROVED; the agent followed before `t` |
| bounded register (deviation D3) | `StrongRun.others_mem_views`, `finite_states_team`, `regBounded_team` | PROVED; `Capped dec False w`, state frozen after `K` active rounds, `K` the same for all runs of the instance |
| from the runs to the statement of Theorem 4.1 | `solves_of_stop` | PROVED (CONDITIONAL: the cap, the frozen state, and a common stop within `T` rounds in every `StrongRun`) |

**Reused from `Shared.lean` as they are**, since they speak of the program or of any run of it and not of
the starts or the wake-up: `groupProgram`, `cons_others`, `others_of_same_node`, `card_others_lt`,
`look_others`, `step_awake`, `step_dormant`, `label_const`, `dormant_conf`, `follows_invariant`,
`age_succ`, `age_eq_sub`, `cutRun`, `Views`, `Capped`, `flag_eq`, `exploSeq`, `pos_walk`,
`explo_visits`, `retrace_push`, `retrace_pop`, `pos_back`. No lemma of `Shared.lean` has distinct
starts as a hypothesis; the starts enter only through `WokenByVisit`.

| Lemma of `Shared.lean` without a counterpart | Why |
| --- | --- |
| `weak_iff`, `ByzRun.weak_labels`, `regBounded_weak`, `capped_of_labels` | they need true labels of all agents (weak faults); the agents of B22 are strongly Byzantine (p. 3) |
| `regBounded_strongK`, `regBounded_weakK`, `execOkK` | they compare the models with known and with unknown size; there is one model of strong teams |
| `ByzRun.awake_of_visit` for any visitor | false with shared starts: `dormant_visit_sleeps`; replaced by `StrongRun.awake_of_nonDormant` |
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.Rendezvous

section run
variable {St : Type} [Denumerable St] {init : St} {dec : GroupRule St} {stop : St → Bool}
  {w : GraphAgentInstance} {k : ℕ}

/-! ## A. Admitted runs -/

/-- The facts of an admitted run of a strong team with faulty set `F`. -/
structure StrongRun (f : ℕ) (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team)
    (e : GroupRun init dec stop k w) (F : Set (Agent init dec stop k)) : Prop where
  small : AtMostFaulty f F
  follows : ∀ t, ∀ i ∉ F, e.FollowsStep t i
  good : ∀ i ∈ F, i ∉ goodTeamOf (p := ((groupProgram init dec stop).runAlgorithm k).program) (w := w)
  walks : ∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
    w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)
  wake : TeamWakeRun e
  board : ∀ t v, (e.adv t).board v = 0
  start : e.conf 0 = parts_team.initialConf w _ h

variable {e : GroupRun init dec stop k w} {f : ℕ}
  {h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent init dec stop k)}

/-- The admitted runs of `model_strongTeam` are the runs `StrongRun`. -/
theorem team_iff (f : ℕ) (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team) :
    TeamRun f h e ↔ ∃ F, StrongRun f h e F := by
  constructor
  · rintro ⟨hw, h0, ⟨F, h1, h2, h3, h4⟩, hb, -, -⟩
    exact ⟨F, h1, h2, h3, h4, hw, hb rfl, h0⟩
  · rintro ⟨F, h1, h2, h3, h4, hw, hb, h0⟩
    exact ⟨hw, h0, ⟨F, h1, h2, h3, h4⟩, fun _ => hb, (fun h => by cases h), (fun h => by cases h)⟩

/-- An admitted run of the accepted families is an admitted run here. -/
theorem strongRun_of_byzRun {weak : Prop} (R : ByzRun weak f h e F) : StrongRun f h e F :=
  ⟨R.small, R.follows, R.good, R.walks, teamWakeRun_of_wakeRun R.wake, R.board, R.start⟩

/-- With distinct starts the admitted runs are those of the accepted family. -/
theorem strongRun_iff_byzRun (hd : Function.Injective w.start) :
    StrongRun f h e F ↔ ByzRun False f h e F :=
  ⟨fun R => ⟨R.small, R.follows, R.good, R.walks, False.elim,
    (teamWakeRun_iff parts_team h e R.start hd).1 R.wake, R.board, R.start⟩, strongRun_of_byzRun⟩

/-- At round `0` every agent, faulty or not, is on its start node with its true label and `init`. -/
theorem StrongRun.start_facts (R : StrongRun f h e F) (i : Agent init dec stop k) :
    agentPosition e 0 i = w.start (Fin.cast h i) ∧
      shown e 0 i = (some (w.labels (Fin.cast h i)), init) := by
  unfold agentPosition shown reportedLabel
  rw [R.start]
  exact ⟨rfl, Prod.ext rfl (Denumerable.ofNat_encode _)⟩

/-- A nonfaulty agent always shows its true label. -/
theorem StrongRun.label_true (R : StrongRun f h e F) (t : ℕ) {i : Agent init dec stop k}
    (hi : i ∉ F) : reportedLabel e t i = some (w.labels (Fin.cast h i)) :=
  (label_const fun s _ => R.follows s i hi).trans (congrArg Prod.fst (R.start_facts i).2)

/-- A good agent is not faulty. -/
theorem StrongRun.notMem_of_good (R : StrongRun f h e F) {i : Agent init dec stop k}
    (hi : i ∈ goodTeamOf (p := ((groupProgram init dec stop).runAlgorithm k).program) (w := w)) :
    i ∉ F := fun hF => R.good i hF hi

/-- Among `f + 1` agents one is not faulty. -/
theorem StrongRun.exists_nonfaulty_mem (R : StrongRun f h e F) (A : Finset (Agent init dec stop k))
    (hA : f + 1 ≤ A.card) : ∃ i ∈ A, i ∉ F := by
  by_contra hno
  push Not at hno
  have h1 := Set.ncard_le_ncard (s := (A : Set (Agent init dec stop k))) (fun a ha => hno a ha) R.small.1
  rw [Set.ncard_coe_finset] at h1
  have := R.small.2
  omega

/-- Of `f + 1` agents at a node that show a property one is not faulty, and it shows its true label. -/
theorem StrongRun.exists_nonfaulty (R : StrongRun f h e F) (t : ℕ) (v : Fin w.n)
    (P : Option ℕ × St → Prop) [DecidablePred P] (hc : f + 1 ≤ ((here e t v).filter P).card) :
    ∃ i ∉ F, agentPosition e t i = v ∧ P (some (w.labels (Fin.cast h i)), (shown e t i).2) := by
  classical
  unfold here at hc
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val] at hc
  obtain ⟨i, hi, hF⟩ := R.exists_nonfaulty_mem _ hc
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  refine ⟨i, hF, (Finset.mem_filter.1 h1).2, ?_⟩
  rw [← R.label_true t hF]
  exact h2

/-! ## B. Dormant agents and wake-up -/

/-- The other agents on the node of a dormant agent have its start, never were active and never moved. -/
theorem dormant_company (hw : TeamWakeRun e) {t : ℕ} {i j : Agent init dec stop k} (hij : i ≠ j)
    (hj : j ∉ e.sched t) (hp : agentPosition e t i = agentPosition e t j) :
    agentPosition e 0 i = agentPosition e 0 j ∧
      ∀ s ≤ t, i ∉ e.sched s ∧ agentPosition e s i = agentPosition e 0 i := by
  have key := fun hd => hj (hw.2.1 t j i hij.symm hp hd)
  refine ⟨by_contra fun h0 => key (Or.inl h0), fun s hs => ⟨fun hi => ?_, by_contra fun hm => ?_⟩⟩
  · exact key (Or.inr ⟨s, hs, Or.inl hi⟩)
  · exact key (Or.inr ⟨s, hs, Or.inr hm⟩)

/-- The agents of one node are all active or all dormant. -/
theorem sched_iff_of_same_node (hw : TeamWakeRun e) {t : ℕ} {i j : Agent init dec stop k}
    (hp : agentPosition e t i = agentPosition e t j) : i ∈ e.sched t ↔ j ∈ e.sched t := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · exact ⟨fun hi => hw.2.1 t j i hij.symm hp (Or.inr ⟨t, le_rfl, Or.inl hi⟩),
      fun hj => hw.2.1 t i j hij hp.symm (Or.inr ⟨t, le_rfl, Or.inl hj⟩)⟩

/-- An active agent stays active. -/
theorem StrongRun.awake_mono (R : StrongRun f h e F) {i : Agent init dec stop k} {s t : ℕ}
    (hst : s ≤ t) (hi : i ∈ e.sched s) : i ∈ e.sched t := R.wake.1.mono hst hi

/-- A dormant nonfaulty agent is on its start node with its true label and the initial state. -/
theorem StrongRun.dormant_facts (R : StrongRun f h e F) {t : ℕ} {j : Agent init dec stop k}
    (hj : j ∉ F) (hd : j ∉ e.sched t) : agentPosition e t j = agentPosition e 0 j ∧
      shown e t j = (some (w.labels (Fin.cast h j)), init) := by
  have hc : e.conf t j = e.conf 0 j := dormant_conf (fun s _ => R.follows s j hj)
    fun s hs hs' => hd (R.awake_mono hs.le hs')
  refine ⟨?_, ?_⟩
  · unfold agentPosition; rw [hc]
  · rw [← (R.start_facts j).2]
    unfold shown reportedLabel; rw [hc]

/-- **A non-dormant visitor wakes** (p. 3): the agent `i` is on the start of the nonfaulty agent `j`, and
`i` has another start, or was active, or has moved. Then `j` is active in this round. -/
theorem StrongRun.awake_of_nonDormant (R : StrongRun f h e F) {t : ℕ} {i j : Agent init dec stop k}
    (hij : i ≠ j) (hj : j ∉ F) (hp : agentPosition e t i = agentPosition e 0 j)
    (hd : agentPosition e 0 i ≠ agentPosition e 0 j ∨
      ∃ s ≤ t, i ∈ e.sched s ∨ agentPosition e s i ≠ agentPosition e 0 i) : j ∈ e.sched t := by
  by_contra hn
  exact hn (R.wake.2.1 t j i hij.symm (hp.trans (R.dormant_facts hj hn).1.symm) hd)

/-- **An awake visitor wakes** (p. 3). -/
theorem StrongRun.awake_of_visit (R : StrongRun f h e F) {s t : ℕ} {i j : Agent init dec stop k}
    (hij : i ≠ j) (hj : j ∉ F) (hst : s ≤ t) (hi : i ∈ e.sched s)
    (hp : agentPosition e t i = agentPosition e 0 j) : j ∈ e.sched t :=
  R.awake_of_nonDormant hij hj hp (Or.inr ⟨s, hst, Or.inl hi⟩)

/-- **Nonfaulty agents with one start wake in the same round** (p. 3). -/
theorem StrongRun.sched_iff_of_same_start (R : StrongRun f h e F) {i j : Agent init dec stop k}
    (hi : i ∉ F) (hj : j ∉ F) (h0 : agentPosition e 0 i = agentPosition e 0 j) (t : ℕ) :
    i ∈ e.sched t ↔ j ∈ e.sched t := by
  classical
  have key : ∀ i j : Agent init dec stop k, i ∉ F → j ∉ F →
      agentPosition e 0 i = agentPosition e 0 j → i ∈ e.sched t → j ∈ e.sched t := by
    intro i j hi hj h0 hit
    rcases eq_or_ne i j with rfl | hij
    · exact hit
    have hex : ∃ r, i ∈ e.sched r := ⟨t, hit⟩
    have hp : agentPosition e (Nat.find hex) i = agentPosition e 0 i := by
      have hc : e.conf (Nat.find hex) i = e.conf 0 i :=
        dormant_conf (fun s _ => R.follows s i hi) fun s hs => Nat.find_min hex hs
      unfold agentPosition; rw [hc]
    exact R.awake_mono (Nat.find_min' hex hit)
      (R.awake_of_visit hij hj le_rfl (Nat.find_spec hex) (hp.trans h0))
  exact ⟨key i j hi hj h0, key j i hj hi h0.symm⟩

/-- Nonfaulty agents with one start always have the same age. -/
theorem StrongRun.age_eq_of_same_start (R : StrongRun f h e F) {i j : Agent init dec stop k}
    (hi : i ∉ F) (hj : j ∉ F) (h0 : agentPosition e 0 i = agentPosition e 0 j) (t : ℕ) :
    age e t i = age e t j := by
  classical
  unfold age
  exact congrArg Finset.card (Finset.filter_congr fun s _ => R.sched_iff_of_same_start hi hj h0 s)

/-- An active agent whose walk visits every node wakes every nonfaulty agent. -/
theorem StrongRun.all_awake (R : StrongRun f h e F) {i : Agent init dec stop k} {s L : ℕ}
    (hi : i ∈ e.sched s) (hv : ∀ v, ∃ j ≤ L, agentPosition e (s + j) i = v)
    {j : Agent init dec stop k} (hj : j ∉ F) : j ∈ e.sched (s + L) := by
  rcases eq_or_ne i j with rfl | hij
  · exact R.awake_mono (Nat.le_add_right _ _) hi
  · obtain ⟨m, hm, hp⟩ := hv (agentPosition e 0 j)
    exact R.awake_mono (by omega) (R.awake_of_visit hij hj (Nat.le_add_right s m) hi hp)

/-- **EXPLO wakes every nonfaulty agent** of a graph with at most `N` nodes. -/
theorem StrongRun.explo_wakes (R : StrongRun f h e F) {i : Agent init dec stop k} {s N : ℕ}
    (hc : w.H.Connected) (hN : w.n ≤ N) (hi : i ∉ F) (hs : i ∈ e.sched s)
    (ha : ∀ j (hj : j < (exploSeq N).length), (decision e (s + j) i).2 =
      portAct w.D (w.G.degree (agentPosition e (s + j) i)) (exploSeq N)[j])
    {j : Agent init dec stop k} (hj : j ∉ F) : j ∈ e.sched (s + (exploSeq N).length) :=
  R.all_awake hs (explo_visits hc hN (fun t => R.follows t i hi)
    (fun _ _ => R.awake_mono (Nat.le_add_right _ _) hs) ha) hj

/-- `firstGoodWake e` is the first round in which a good agent is active (the start of the time, p. 4). -/
theorem first_good_wake (hw : TeamWakeRun e) :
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

/-- If every nonfaulty agent plays EXPLO from its wake-up on, then all nonfaulty agents are awake one
EXPLO after the first wake-up of a good agent. -/
theorem StrongRun.all_awake_after_first (R : StrongRun f h e F) {N : ℕ} (hc : w.H.Connected)
    (hN : w.n ≤ N)
    (ha : ∀ i ∉ F, ∀ r, i ∈ e.sched r → (∀ s < r, i ∉ e.sched s) →
      ∀ j (hj : j < (exploSeq N).length), (decision e (r + j) i).2 =
        portAct w.D (w.G.degree (agentPosition e (r + j) i)) (exploSeq N)[j])
    {j : Agent init dec stop k} (hj : j ∉ F) :
    j ∈ e.sched (firstGoodWake e + (exploSeq N).length) := by
  obtain ⟨⟨i, hi, hs⟩, hmin⟩ := first_good_wake R.wake
  exact R.explo_wakes hc hN (R.notMem_of_good hi) hs
    (ha i (R.notMem_of_good hi) _ hs fun s hs' => hmin s hs' i hi) hj

/-! ## C. Agents that stay together -/

/-- Two agents on one node that take the same action stay together. -/
theorem together_step (hw : TeamWakeRun e) {t : ℕ} {i j : Agent init dec stop k}
    (hfi : e.FollowsStep t i) (hfj : e.FollowsStep t j)
    (hp : agentPosition e t i = agentPosition e t j)
    (ha : (decision e t i).2 = (decision e t j).2) :
    agentPosition e (t + 1) i = agentPosition e (t + 1) j := by
  by_cases hi : i ∈ e.sched t
  · rw [(step_awake hfi hi).1, (step_awake hfj ((sched_iff_of_same_node hw hp).1 hi)).1, hp, ha]
  · have hj := fun hj => hi ((sched_iff_of_same_node hw hp).2 hj)
    unfold agentPosition at hp ⊢
    rw [step_dormant hfi hi, step_dormant hfj hj, hp]

/-- Two agents on one node with one state and one decision stay together and keep a common state. -/
theorem together_step_state (hw : TeamWakeRun e) {t : ℕ} {i j : Agent init dec stop k}
    (hfi : e.FollowsStep t i) (hfj : e.FollowsStep t j)
    (hp : agentPosition e t i = agentPosition e t j) (hs : (shown e t i).2 = (shown e t j).2)
    (hd : decision e t i = decision e t j) :
    agentPosition e (t + 1) i = agentPosition e (t + 1) j ∧
      (shown e (t + 1) i).2 = (shown e (t + 1) j).2 := by
  refine ⟨together_step hw hfi hfj hp (congrArg Prod.snd hd), ?_⟩
  by_cases hi : i ∈ e.sched t
  · rw [(step_awake hfi hi).2, (step_awake hfj ((sched_iff_of_same_node hw hp).1 hi)).2, hd]
  · have hj := fun hj => hi ((sched_iff_of_same_node hw hp).2 hj)
    unfold shown at hs ⊢
    rw [step_dormant hfi hi, step_dormant hfj hj]
    exact hs

/-- Two agents on one node with one state stay together with one state for `L` rounds, if being so gives
them one decision in each of these rounds. -/
theorem together_run (hw : TeamWakeRun e) {t : ℕ} {i j : Agent init dec stop k}
    (hfi : ∀ s, e.FollowsStep s i) (hfj : ∀ s, e.FollowsStep s j)
    (hp : agentPosition e t i = agentPosition e t j) (hs : (shown e t i).2 = (shown e t j).2) (L : ℕ)
    (hd : ∀ s < L, agentPosition e (t + s) i = agentPosition e (t + s) j →
      (shown e (t + s) i).2 = (shown e (t + s) j).2 → decision e (t + s) i = decision e (t + s) j) :
    agentPosition e (t + L) i = agentPosition e (t + L) j ∧
      (shown e (t + L) i).2 = (shown e (t + L) j).2 := by
  induction L with
  | zero => exact ⟨hp, hs⟩
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => hd s (by omega)
    exact together_step_state hw (hfi _) (hfj _) h1 h2 (hd L (Nat.lt_succ_self L) h1 h2)

/-! ## D. Cut runs and the register -/

/-- A run cut at round `t` continues as an admitted run in which an agent that followed so far is
nonfaulty. -/
theorem StrongRun.extend (R : StrongRun f h e F) {t : ℕ} {i : Agent init dec stop k}
    (hf : ∀ s < t, e.FollowsStep s i) :
    ∃ (e' : GroupRun init dec stop k w) (F' : Set (Agent init dec stop k)),
      StrongRun f h e' F' ∧ i ∉ F' ∧ F' ⊆ F ∧ ∀ s ≤ t, e'.conf s = e.conf s := by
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
  · refine ⟨fun s j hj => ?_, fun s j l hjl hp hd => ?_, ?_⟩
    · rcases lt_or_ge (s + 1) t with hs | hs
      · rw [cutRun_sched_lt hs]
        rw [cutRun_sched_lt (by omega)] at hj
        exact R.wake.1 s j hj
      · rw [cutRun_sched_ge hs]; trivial
    · rcases lt_or_ge s t with hs | hs
      · rw [cutRun_sched_lt hs]
        rw [hpos s hs.le, hpos s hs.le] at hp
        refine R.wake.2.1 s j l hjl hp (hd.imp (fun h0 => ?_) ?_)
        · rwa [hpos 0 (Nat.zero_le _), hpos 0 (Nat.zero_le _)] at h0
        · rintro ⟨r, hr, hm⟩
          refine ⟨r, hr, hm.imp (fun h1 => ?_) fun h1 => ?_⟩
          · rwa [cutRun_sched_lt (by omega)] at h1
          · rwa [hpos r (by omega), hpos 0 (Nat.zero_le _)] at h1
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

/-- Every view of an admitted run is in `Views`. -/
theorem StrongRun.others_mem_views (_R : StrongRun f h e F) (t : ℕ) (i : Agent init dec stop k) :
    others e t i ∈ Views St False w :=
  ⟨h ▸ card_others_lt e t i, False.elim⟩

/-- The states of the first `K` active rounds, over all admitted runs, form a finite set. -/
theorem finite_states_team (init : St) (dec : GroupRule St) (stop : St → Bool)
    (w : GraphAgentInstance) (hc : Capped dec False w) (K : ℕ) :
    ∃ A : Set St, A.Finite ∧ ∀ (k f : ℕ)
      (h : ((groupProgram init dec stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init dec stop k w) (F : Set (Agent init dec stop k)), StrongRun f h e F →
      ∀ i ∉ F, ∀ t, age e t i ≤ K → (shown e t i).2 ∈ A := by
  induction K with
  | zero =>
    refine ⟨{init}, Set.finite_singleton _, fun k f h e F R i hi t ha => ?_⟩
    have hd : ∀ s < t, i ∉ e.sched s := by
      classical
      intro s hs his
      have h1 : 0 < age e t i := by
        unfold age
        exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, his⟩⟩
      omega
    have h2 := congrArg Prod.snd (R.start_facts i).2
    unfold shown at h2 ⊢
    rw [dormant_conf (fun s _ => R.follows s i hi) hd]
    exact h2
  | succ K ihK =>
    obtain ⟨A, hA, hK⟩ := ihK
    refine ⟨A ∪ ⋃ j : Fin w.team, ⋃ d ∈ Set.Iic w.D, ⋃ arr : Fin w.D → Fin w.D, ⋃ s ∈ A,
      (fun o => (dec (w.labels j) w.D d arr o s).1) '' Views St False w, ?_, ?_⟩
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

/-- **The register is bounded over all admitted runs** (deviation D3 of `StrongTeamRows.lean`): decisions
are capped, and in every run the state of a nonfaulty agent at any time is one that it had at an age of
at most `K`; `K` is the same for all runs. -/
theorem regBounded_team (init : St) (dec : GroupRule St) (stop : St → Bool)
    (w : GraphAgentInstance) (f k K : ℕ) (hc : Capped dec False w)
    (hz : ∀ h (e : GroupRun init dec stop k w) F, StrongRun f h e F → ∀ i ∉ F, ∀ t,
      ∃ s ≤ t, age e s i ≤ K ∧ (shown e t i).2 = (shown e s i).2) :
    BddAbove (((groupProgram init dec stop).runAlgorithm k).program.regBits ''
      teamRegs f w ((groupProgram init dec stop).runAlgorithm k).program) := by
  obtain ⟨A, hA, hK⟩ := finite_states_team init dec stop w hc K
  refine ((hA.image fun s => Nat.size (Encodable.encode s)).subset ?_).bddAbove
  rintro _ ⟨r, ⟨h, e, t, i, hT, hf, rfl⟩, rfl⟩
  obtain ⟨F, R⟩ := (team_iff f h).1 hT
  obtain ⟨e', F', R', hi, -, hconf⟩ := R.extend hf
  obtain ⟨s, -, hs, heq⟩ := hz h e' F' R' i hi t
  refine ⟨(shown e t i).2, ?_, ?_⟩
  · have h1 : (shown e t i).2 = (shown e' t i).2 := by
      unfold shown; rw [hconf t le_rfl]
    rw [h1, heq]
    exact hK k f h e' F' R' i hi s hs
  · show Nat.size (Encodable.encode (Denumerable.ofNat St _)) = _
    exact congrArg Nat.size (Denumerable.encode_ofNat _)

end run

/-! ## E. From the runs to the statement -/

section statement
variable {St : Type} [Denumerable St]

/-- The program of a rule as an algorithm of `model_strongTeam`. -/
noncomputable def teamProgram (init : St) (dec : GroupRule St) (stop : St → Bool) : TeamProgram :=
  ⟨groupProgram init dec stop, groupProgram_admissible _ _ _ rfl⟩

/-- **What a proof of `bouchard41Strict` has to show of the runs of one instance**: capped decisions, a
state that is frozen after `K` active rounds, and a common stop at most `T` rounds after the first wake-up
of a good agent. -/
theorem solves_of_stop (init : St) (dec : GroupRule St) (stop : St → Bool) (w : TeamInstance) (K T : ℕ)
    (hc : Capped dec False w.1)
    (hz : ∀ h (e : GroupRun init dec stop w.1.team w.1) F, StrongRun w.2.2 h e F → ∀ i ∉ F, ∀ t,
      ∃ s ≤ t, age e s i ≤ K ∧ (shown e t i).2 = (shown e s i).2)
    (hs : ∀ h (e : GroupRun init dec stop w.1.team w.1) F, StrongRun w.2.2 h e F →
      ∃ S ≤ firstGoodWake e + T, SimultaneousStopAt e S) :
    model_strongTeam.Solves (teamProgram init dec stop) w ∧
      TeamStopWithin (teamProgram init dec stop) w T := by
  have hst : TeamStopWithin (teamProgram init dec stop) w T := fun h e hT =>
    let ⟨F, R⟩ := (team_iff w.2.2 h).1 hT
    hs h e F R
  refine ⟨⟨Nat.max_eq_right w.1.hteam, regBounded_team init dec stop w.1 w.2.2 w.1.team K hc hz,
    fun h e hT => ?_⟩, hst⟩
  obtain ⟨S, -, ⟨v, hv⟩, hd, -⟩ := hst h e hT
  exact ⟨S, v, hv, fun i hi => (hd i hi).2⟩

end statement

/-! ## F. A dormant visitor does not wake -/

/-- The rule that stays for ever. -/
def idleRule : GroupRule ℕ := fun _ _ _ _ _ _ => (0, .stay)

/-- The configurations of the idle rule when exactly the agents of `A` are active in every round. -/
noncomputable def idleConf (w : GraphAgentInstance) (k : ℕ)
    (h : ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.agents = w.team)
    (A : Set (Agent 0 idleRule (fun _ => false) k)) : ℕ → Configuration
      (graphAgentSystem w ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program)
      ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.stateType
  | 0 => parts_team.initialConf w _ h
  | n + 1 => Common.step _
      (((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.toAlgorithm w)
      A ⟨fun _ => 0, ()⟩ (idleConf w k h A n)

/-- The run of the idle rule in which exactly the agents of `A` are active in every round. -/
noncomputable def idleRun (w : GraphAgentInstance) (k : ℕ)
    (h : ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.agents = w.team)
    (A : Set (Agent 0 idleRule (fun _ => false) k)) : GroupRun 0 idleRule (fun _ => false) k w where
  conf := idleConf w k h A
  sched _ := A
  adv _ := ⟨fun _ => 0, ()⟩

/-- In the idle run nobody moves. -/
theorem idleRun_position (w : GraphAgentInstance) (k : ℕ)
    (h : ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.agents = w.team)
    (A : Set (Agent 0 idleRule (fun _ => false) k)) (t : ℕ) (i : Agent 0 idleRule (fun _ => false) k) :
    agentPosition (idleRun w k h A) t i = w.start (Fin.cast h i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf : (idleRun w k h A).FollowsStep t i := rfl
    by_cases hi : i ∈ (idleRun w k h A).sched t
    · exact (step_awake hf hi).1.trans ih
    · rw [← ih]
      unfold agentPosition; rw [step_dormant hf hi]

/-- The idle run in which the agents that start on `v` sleep for ever is admitted, if a good agent
starts on another node. -/
theorem idleRun_strongRun (w : GraphAgentInstance) (k f : ℕ)
    (h : ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program.agents = w.team)
    (v : Fin w.n) (g : Agent 0 idleRule (fun _ => false) k)
    (hg : g ∈ goodTeamOf (p := ((groupProgram 0 idleRule fun _ => false).runAlgorithm k).program)
      (w := w)) (hgv : w.start (Fin.cast h g) ≠ v) :
    StrongRun f h (idleRun w k h {i | w.start (Fin.cast h i) ≠ v}) ∅ where
  small := ⟨Set.finite_empty, by simp⟩
  follows _ _ _ := rfl
  good _ hi := hi.elim
  walks _ _ hi := hi.elim
  wake := by
    refine ⟨fun _ _ hi => hi, fun t i j _ hp hd => ?_, ⟨0, g, hg, hgv⟩⟩
    simp only [idleRun_position] at hp hd
    rcases hd with hd | ⟨s, -, hj | hm⟩
    · exact (hd hp).elim
    · exact fun hi => hj (hp.trans hi)
    · exact (hm rfl).elim
  board _ _ := rfl
  start := rfl

/-- `ringCrowd` with agent `0` on node `0` and all other agents on node `1`. -/
def ringSplit (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { ringCrowd k hk with
    start := fun i => if i.val = 0 then (⟨0, by decide⟩ : Fin (1 + 3))
      else (⟨1, by decide⟩ : Fin (1 + 3)) }

/-- **A dormant visitor does not wake**: for every budget `f` and every bound `N ≥ 4` there is an
admitted strong team with an admitted run without faulty agents in which two agents are on one start in
every round and one of them is never active. So `ByzRun.awake_of_visit` fails for strong teams. -/
theorem dormant_visit_sleeps (f N : ℕ) (hN : 4 ≤ N) :
    ∃ w : TeamInstance, w.2 = (N, f) ∧
      model_strongTeam.admits (teamProgram 0 idleRule fun _ => false) w ∧ StrongTeam w ∧
      ∃ (h : _) (e : GroupRun 0 idleRule (fun _ => false) w.1.team w.1), StrongRun f h e ∅ ∧
        ∃ i j, i ≠ j ∧ ∀ t, agentPosition e t i = agentPosition e 0 j ∧ j ∉ e.sched t := by
  have hk : 1 ≤ strongSize f + 3 := by omega
  have hag : ((groupProgram 0 idleRule fun _ => false).runAlgorithm
      (strongSize f + 3)).program.agents = strongSize f + 3 := Nat.max_eq_right hk
  have hpos := idleRun_position (ringSplit (strongSize f + 3) hk) (strongSize f + 3) hag
    {i | (ringSplit (strongSize f + 3) hk).start (Fin.cast hag i) ≠ (⟨1, by decide⟩ : Fin (1 + 3))}
  refine ⟨(ringSplit (strongSize f + 3) hk, N, f), rfl,
    admits_crowd (teamProgram 0 idleRule fun _ => false) f _ N hk hN,
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩, hag,
    idleRun (ringSplit (strongSize f + 3) hk) (strongSize f + 3) hag
      {i | (ringSplit (strongSize f + 3) hk).start (Fin.cast hag i) ≠ (⟨1, by decide⟩ : Fin (1 + 3))},
    idleRun_strongRun _ _ f hag _ ⟨0, by rw [hag]; omega⟩ ?_ ?_,
    ⟨1, lt_of_lt_of_eq (show 1 < strongSize f + 3 by omega) hag.symm⟩,
    ⟨2, lt_of_lt_of_eq (show 2 < strongSize f + 3 by omega) hag.symm⟩, ?_, fun t => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show 0 < strongSize f + 3 by omega⟩
  · exact fun h01 => absurd (congrArg Fin.val h01) Nat.zero_ne_one
  · exact fun h12 => absurd (congrArg Fin.val h12) (show ¬ (1 : ℕ) = 2 by decide)
  · exact (hpos t _).trans
      (hpos 0 ⟨2, lt_of_lt_of_eq (show 2 < strongSize f + 3 by omega) hag.symm⟩).symm
  · exact fun hj => hj rfl

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs
