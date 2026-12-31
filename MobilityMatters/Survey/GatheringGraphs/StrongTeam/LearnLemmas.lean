module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Lemmas 4.3, 4.4 and 4.5 of [Bouchard2022Polynomial] for our repaired version of Algorithm GATHER

Hub task #7156 (T6). The file proves the Props `Lemma43`, `Lemma44` and `Lemma45` of `StrongTeam/Design.lean`,
exactly as they stand there, for all `N`, `k`, `f`, all graphs and all runs `Team`: dormant agents, shared
starts, Byzantine agents that show any label and any state. **Each theorem is conditional**: the other fields
of `Obligations` that it uses are explicit hypotheses, and this file proves none of them. The algorithm is
*our repaired version of GATHER*, not the printed one. **Theorem 4.1 (p. 34) is not proved here**, and no row
of the survey is proved or booked.

Source: B22 = [Bouchard2022Polynomial], Section 4: LEARN and CHECK-GATHERING p. 28, Proposition 4.2 p. 29,
Corollary 4.1 and Lemma 4.2 p. 30, Lemma 4.3 pp. 30-31, Lemma 4.4 pp. 31-33, Lemma 4.5 pp. 33-34.

## Status

Short names of the hypotheses: H41 = `Lemma41`, HC = `HalfClock`, HR = `Registers`, H35 = `Lemma35`,
H36 = `Lemma36`, H32 = `Theorem32`, HL = `LearnRule`, HK = `CheckRule`. All of them are Props of
`Design.lean`, STATED ONLY there.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Lemma 4.3, p. 30 | `learnLemmas_lemma43 : Lemma43` | PROVED (CONDITIONAL: H41, HC, HR, H35, H36, H32, HL) |
| Lemma 4.4, p. 31 | `learnLemmas_lemma44 : Lemma44` | PROVED (CONDITIONAL: H41, HC, HR, H35, H36, H32, HL) |
| Lemma 4.5, p. 33 | `learnLemmas_lemma45 : Lemma45` | PROVED (CONDITIONAL: H41, HC, HR, H35, H36, H32, HL, HK) |
| Corollary 4.1, p. 30 | `learnLemmas_corollary41` | PROVED (CONDITIONAL: H41, HC, H35, H36, H32) |
| Lemma 4.2, p. 30, for any `ρ` | `learnLemmas_lemma42` | PROVED (CONDITIONAL: H41, HC, H36, H32) |
| Proposition 4.2, p. 29, for LEARN | `learnLemmas_mate` | PROVED (CONDITIONAL: H41, HC, HL) |
| the count of p. 31 | `learnLemmas_arith`, `learnLemmas_cnt_le` | PROVED |
| at most `f + 1` nodes, p. 32 | `learnLemmas_few_nodes` | PROVED (CONDITIONAL: H41, HC, HL, `Lemma43`) |
| one round of the rule | `learnLemmas_act` | PROVED, for every observation |
| age, block and node of one agent | `learnLemmas_age`, `learnLemmas_blk`, `learnLemmas_next_node` | PROVED; `Team`, active nonfaulty agent; the last one: good agent, `Starts` for both blocks |
| a declaration follows CHECK-GATHERING | `learnLemmas_declared` | PROVED (CONDITIONAL: HC, HL, HK) |
| `Lemma41`, `HalfClock`, `Registers`, `LearnRule`, `CheckRule` | none | STATED ONLY here, explicit hypotheses |
| `Lemma35`, `Lemma36`, `Theorem32` | none | STATED ONLY here, explicit hypotheses |

`corollary41` and `lemma42` of `Design.lean` take the whole structure `Obligations`, which contains the goals
of this file. So Section E repeats their proofs from the fields that they use.

## The proofs, and forged states

Every step of pp. 30-34 goes through when at most `f` agents show forged states. Where they enter:

* **Lemma 4.3.** Two optimists on two nodes would see more than `g + 2f` agents in state Learning, `g` the
  number of good agents. A good agent is counted at most once, also when the two agents learn in different
  rounds (`learnLemmas_mate`, `learnLemmas_unique`); a Byzantine agent may be counted twice, hence `2f`.
* **Lemma 4.4.** If LEARN returned `0` to all good agents, there is one round in the middle in which each
  pessimist is with an agent that shows Optimist. This is a good optimist, who is on the node of Lemma 4.3,
  or one of at most `f` others. So the good agents are on at most `f + 1` nodes, and `5f + 2` are on one.
* **Lemma 4.5.** The vote counts more than `f` agents that show `ω = 3`, so one of them is good.

Not printed, but needed: a good agent does not move between LEARN and the next block, and it can declare only
right after CHECK-GATHERING, in the third block of a triple. Both follow from the rule (`learnLemmas_act`).
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule (lab cnt cnt_eq)
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
open MobilityMatters.Survey.Rendezvous

/-! ## A. One round of the rule -/

section rule
variable {N D d l : ℕ} {arr : Fin D → Fin D} {ob : Obs}

theorem learnLemmas_tour_ph (r : ℕ) (s : St) : (tour N D d arr r s).1.ph = s.ph := by
  unfold tour; split_ifs <;> rfl

theorem learnLemmas_followStep_ph (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.ph = s.ph := by
  unfold followStep; split_ifs <;> rfl

theorem learnLemmas_searchStep_ph (σ c : ℕ) (s : St) :
    (searchStep N D d arr ob σ c s).1.ph = s.ph := by
  unfold searchStep; split_ifs <;> first | rfl | exact learnLemmas_tour_ph _ _

theorem learnLemmas_mergeMove_ph (s : St) : (mergeMove N D d arr ob s).1.ph = s.ph := by
  unfold mergeMove; dsimp only
  split_ifs <;> first | rfl | exact learnLemmas_tour_ph _ _

/-- GROUP goes on, with a positive clock, or goes to Build-up -/
theorem learnLemmas_groupStep (s : St) (hs : s.ph = .group) :
    ((groupStep N D d arr ob s).1.ph = .group ∧ (groupStep N D d arr ob s).1.clk ≠ 0) ∨
      (groupStep N D d arr ob s).1.ph = .build := by
  unfold groupStep; dsimp only
  by_cases h1 : s.clk + 1 = groupLen N
  · rw [ite_eq_left h1]; exact Or.inr rfl
  · rw [ite_eq_right h1]
    refine Or.inl ⟨?_, Nat.succ_ne_zero _⟩
    dsimp only
    split_ifs <;> simp only [learnLemmas_searchStep_ph, learnLemmas_followStep_ph, hs]

/-- Build-up goes on or goes to MERGE -/
theorem learnLemmas_buildStep (s : St) (hs : s.ph = .build) :
    (buildStep N D d arr s).1.ph = .build ∨ (buildStep N D d arr s).1.ph = .merge := by
  unfold buildStep; dsimp only
  split_ifs <;> first | exact Or.inr rfl | exact Or.inl hs

/-- MERGE goes on, goes to the wait, or goes to LEARN -/
theorem learnLemmas_mergeStep (s : St) (hs : s.ph = .merge) :
    (mergeStep N D d arr ob s).1.ph = .merge ∨ (mergeStep N D d arr ob s).1.ph = .idle ∨
      (mergeStep N D d arr ob s).1.ph = .learn := by
  unfold mergeStep; dsimp only
  by_cases h1 : mergeEnds N ob s
  · rw [ite_eq_left h1]; dsimp only; split_ifs <;> simp
  · rw [ite_eq_right h1]; exact Or.inl ((learnLemmas_mergeMove_ph s).trans hs)

/-- **One round, whatever the others show**: only CHECK-GATHERING declares; it follows the states Optimist
and Pessimist, and only in the third block of a triple; these follow state Learning; an agent does not
move in the round before a half begins. -/
theorem learnLemmas_act (s : St) :
    ((act N l D d arr ob s).1.ph = .done → s.ph = .done ∨ s.ph = .check) ∧
    ((act N l D d arr ob s).1.ph = .check → (s.ph = .opt ∨ s.ph = .pess) ∧ blk N s % 3 = 2) ∧
    ((act N l D d arr ob s).1.ph = .opt ∨ (act N l D d arr ob s).1.ph = .pess →
      s.ph = .learn ∨ s.ph = .opt ∨ s.ph = .pess) ∧
    ((act N l D d arr ob s).1.ph = .group → (act N l D d arr ob s).1.clk = 0 →
      (act N l D d arr ob s).2 = .stay) := by
  unfold act
  by_cases hf : s.final
  · rw [ite_eq_left hf]
    rcases hf with hf | hf <;> simp [hf]
  rw [ite_eq_right hf]
  by_cases hl : lastAge N l ≤ s.age
  · rw [ite_eq_left hl]; simp
  rw [ite_eq_right hl]
  dsimp only
  cases hp : s.ph with
  | wake =>
    simp only [step, hp]
    by_cases h1 : s.clk < walkLen N
    · rw [ite_eq_left h1]; simp
    · rw [ite_eq_right h1]; simp [startBlock, startGroup]
  | group =>
    simp only [step, hp]
    rcases learnLemmas_groupStep (N := N) (D := D) (d := d) (arr := arr) (ob := ob) s hp with
      ⟨h1, h2⟩ | h1 <;> simp [h1]
    exact fun h3 => absurd h3 h2
  | build =>
    simp only [step, hp]
    rcases learnLemmas_buildStep (N := N) (D := D) (d := d) (arr := arr) s hp with h1 | h1 <;> simp [h1]
  | merge =>
    simp only [step, hp]
    rcases learnLemmas_mergeStep (N := N) (D := D) (d := d) (arr := arr) (ob := ob) s hp with
      h1 | h1 | h1 <;> simp [h1]
  | idle =>
    simp only [step, hp]
    have h1 : (idleStep N l s).ph = .group ∨ (idleStep N l s).ph = .idle := by
      unfold idleStep; split_ifs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hp
    rcases h1 with h1 | h1 <;> simp [h1]
  | learn =>
    simp only [step, hp]
    have h1 : (learnStep N l ob s).ph = .opt ∨ (learnStep N l ob s).ph = .pess := by
      unfold learnStep; dsimp only; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> simp [h1]
  | opt =>
    simp only [step, hp]
    have h1 : (waitStep N ob s).ph = .opt ∨ (waitStep N ob s).ph = .idle ∨
        ((waitStep N ob s).ph = .check ∧ blk N s % 3 = 2) := by
      unfold waitStep; dsimp only; split_ifs <;> simp_all
    rcases h1 with h1 | h1 | ⟨h1, h2⟩ <;> simp [h1]
    exact h2
  | pess =>
    simp only [step, hp]
    have h1 : (waitStep N ob s).ph = .pess ∨ (waitStep N ob s).ph = .idle ∨
        ((waitStep N ob s).ph = .check ∧ blk N s % 3 = 2) := by
      unfold waitStep; dsimp only; split_ifs <;> simp_all
    rcases h1 with h1 | h1 | ⟨h1, h2⟩ <;> simp [h1]
    exact h2
  | check =>
    simp only [step, hp]
    have h1 : (checkStep ob s).ph = .done ∨ (checkStep ob s).ph = .idle := by
      unfold checkStep; dsimp only; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> simp [h1]
  | done => exact absurd (Or.inl hp) hf
  | halt => exact absurd (Or.inr hp) hf

end rule

/-! ## B. The rounds of one good agent -/

section runs
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

theorem learnLemmas_numbers (N : ℕ) : tX N = walkLen N + 1 ∧ learnWin N = tX N + halfLen N ∧
    blockLen N = 2 * halfLen N + 3 * learnWin N + 3 := ⟨rfl, rfl, rfl⟩

/-- a round of an active nonfaulty agent is a round of the rule -/
theorem learnLemmas_step (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ} (ha : i ∈ e.sched t) :
    ∃ l d arr ob, S e (t + 1) i = (act N l w.D d arr ob (S e t i)).1 ∧
      ((act N l w.D d arr ob (S e t i)).2 = .stay →
        agentPosition e (t + 1) i = agentPosition e t i) := by
  have h1 := step_awake (T.run.follows t i hi) ha
  refine ⟨(reportedLabel e t i).getD 0, w.G.degree (agentPosition e t i),
    (PortGraph.mask w.G).rev (agentPosition e t i),
    obs N ((reportedLabel e t i).getD 0) (others e t i) (S e t i), congrArg Prod.snd h1.2, fun h2 => ?_⟩
  have h3 : (decision e t i).2 = .stay := h2
  have h4 := h1.1
  rw [h3] at h4
  exact h4

/-- a nonfaulty agent that is not in phase `wake` is active -/
theorem learnLemmas_awake (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ}
    (hp : (S e t i).ph ≠ .wake) : i ∈ e.sched t := by
  by_contra hn
  exact hp (congrArg (fun x : Option ℕ × St => x.2.ph) (T.run.dormant_facts hi hn).2)

/-- a good agent is active from the start of a block on -/
theorem learnLemmas_awake_block (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k}
    (hi : Good w i) {t : ℕ} (ht : blockStart e i b ≤ t) : i ∈ e.sched t :=
  T.run.awake_mono ht (learnLemmas_awake T (T.notMem hi) (by rw [(hS i hi).2.1]; decide))

theorem learnLemmas_wakeAt_le {i : Ag N k} {t : ℕ} (ha : i ∈ e.sched t) : wakeAt e i ≤ t :=
  Nat.sInf_le ha

/-- the age counts the rounds since the wake-up -/
theorem learnLemmas_age (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ} (ha : i ∈ e.sched t)
    (hf : ¬ (S e t i).final) : (S e t i).age = t - wakeAt e i := by
  have hw : i ∈ e.sched (wakeAt e i) := Nat.sInf_mem (s := {t | i ∈ e.sched t}) ⟨t, ha⟩
  have key : ∀ t, wakeAt e i ≤ t → ¬ (S e t i).final → (S e t i).age = t - wakeAt e i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have hc : e.conf (wakeAt e i) i = e.conf 0 i :=
        dormant_conf (fun s _ => T.run.follows s i hi) fun s hs => Nat.notMem_of_lt_sInf hs
      have h0 : S e 0 i = St.init := congrArg Prod.snd (T.run.start_facts i).2
      have h1 : S e (wakeAt e i) i = S e 0 i := by unfold S shown; rw [hc]
      rw [h1, h0, Nat.sub_self]; rfl
    | succ t ht ih =>
      intro hn
      have hn' : ¬ (S e t i).final := fun h1 => hn (by
        rw [(final_stays T hi h1 (t + 1) (Nat.le_succ t)).1]; exact h1)
      obtain ⟨l, d, arr, ob, h1, -⟩ := learnLemmas_step T hi (T.run.awake_mono ht hw)
      have h2 := act_age (N := N) (l := l) (d := d) (arr := arr) (ob := ob) hn'
      rw [← h1] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hn
      · rw [h2.1, ih hn']; omega
  exact key t (learnLemmas_wakeAt_le ha) hf

/-- the number of the block, from the round -/
theorem learnLemmas_blk (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {b t : ℕ} (ha : i ∈ e.sched t)
    (h1 : blockStart e i b ≤ t) (h2 : t ≤ blockEnd e i b) (hf : ¬ (S e t i).final) :
    blk N (S e t i) = b := by
  have hn := learnLemmas_numbers N
  have h3 : (b + 1) * blockLen N = b * blockLen N + blockLen N := Nat.succ_mul _ _
  unfold blk
  rw [learnLemmas_age T hi ha hf]
  unfold blockEnd blockStart at h2
  unfold blockStart at h1
  refine Nat.div_eq_of_lt_le ?_ ?_
  · omega
  · rw [h3]; omega

/-- earlier blocks started too -/
theorem learnLemmas_starts (H41 : Lemma41) (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) :
    ∀ b' ≤ b, Starts e h b' := by
  intro b'
  induction b' with
  | zero => intro _; exact (H41 T).2.1
  | succ b' ih =>
    intro hb
    refine (H41 T).2.2 b' (ih (by omega)) (fun i hi => lt_of_le_of_lt hb (hS i hi).1) fun i hi hd => ?_
    have h1 : blockEnd e i b' ≤ blockStart e i b := by
      have hn := learnLemmas_numbers N
      have h2 : (b' + 1) * blockLen N ≤ b * blockLen N := Nat.mul_le_mul_right _ hb
      rw [Nat.succ_mul] at h2
      unfold blockEnd blockStart; omega
    have h3 := (hS i hi).2.1
    rw [(final_stays T (T.notMem hi) (Or.inl hd) _ h1).1, hd] at h3
    exact absurd h3 (by decide)

theorem learnLemmas_blockStart_succ (i : Ag N k) (b : ℕ) :
    blockStart e i (b + 1) = blockEnd e i b + 1 := by
  have hn := learnLemmas_numbers N
  have h2 : (b + 1) * blockLen N = b * blockLen N + blockLen N := Nat.succ_mul _ _
  unfold blockEnd blockStart; omega

/-- the agent starts a block where it ended the block before -/
theorem learnLemmas_next_node (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) (hS' : Starts e h (b + 1))
    {i : Ag N k} (hi : Good w i) :
    agentPosition e (blockStart e i (b + 1)) i = agentPosition e (blockEnd e i b) i := by
  obtain ⟨-, h1, h2, -⟩ := hS' i hi
  rw [learnLemmas_blockStart_succ] at h1 h2 ⊢
  obtain ⟨l, d, arr, ob, h3, h4⟩ := learnLemmas_step T (T.notMem hi) (learnLemmas_awake_block T hS hi
    (t := blockEnd e i b) (Nat.le_add_right _ _))
  rw [h3] at h1 h2
  exact h4 ((learnLemmas_act _).2.2.2 h1 h2)

/-! ## C. State Learning -/

/-- LEARN in one of its two forms -/
theorem learnLemmas_phase (HL : LearnRule) (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k}
    (hi : Good w i) {t : ℕ} (ht : Learns e b t i) :
    (Zero e b i ∧ ∀ r < 3 * learnWin N, (S e (t + 1 + r) i).ph = .opt) ∨
    ((∀ r < 3 * learnWin N, (S e (t + 1 + r) i).ph = .pess) ∧
      (Zero e b i ↔ ∃ a ≤ learnWin N, ∀ r < 2 * learnWin N, ∃ j,
        agentPosition e (t + 1 + a + r) j = agentPosition e t i ∧ (S e (t + 1 + a + r) j).ph = .opt)) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := HL T b hS i hi t ht _ _ rfl rfl
  exact (Classical.em _).imp h1 h2

theorem learnLemmas_phase' (HL : LearnRule) (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k}
    (hi : Good w i) {t : ℕ} (ht : Learns e b t i) {u : ℕ} (h1 : t < u) (h2 : u ≤ t + 3 * learnWin N) :
    (S e u i).ph = .opt ∨ (S e u i).ph = .pess := by
  obtain ⟨r, rfl⟩ : ∃ r, u = t + 1 + r := ⟨u - (t + 1), by omega⟩
  rcases learnLemmas_phase HL T hS hi ht with h3 | h3
  · exact Or.inl (h3.2 r (by omega))
  · exact Or.inr (h3.1 r (by omega))

/-- the rounds of a block in which an agent can be in state Learning -/
theorem learnLemmas_window (HC : HalfClock) (HL : LearnRule) (T : Team N f h e F) {b : ℕ}
    (hS : Starts e h b) {i : Ag N k} (hi : Good w i) {t : ℕ} (ht : Learns e b t i) :
    blockStart e i b + halfLen N + tX N ≤ t ∧ t ≤ blockStart e i b + 2 * halfLen N := by
  have hn := learnLemmas_numbers N
  have h1 := (HL T b hS i hi t ht _ _ rfl rfl).1
  refine ⟨?_, by unfold blockEnd at h1; omega⟩
  have hg : ∀ r < tX N, (S e (blockStart e i b + halfLen N + r) i).ph = .group := fun r hr =>
    ((HC T b hS i hi).1 true r hr).2.1
  have hg0 := (hS i hi).2.1
  have ha : i ∈ e.sched t := learnLemmas_awake T (T.notMem hi) (by rw [ht.1]; decide)
  have hnf : ¬ (S e t i).final := by unfold St.final; rw [ht.1]; decide
  by_contra hlt
  -- in no round after `t`, within the wait, the agent is in phase Process
  have hno : ∀ u, t ≤ u → u ≤ t + 3 * learnWin N → (S e u i).ph ≠ .group := by
    intro u h2 h3 h4
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · rw [ht.1] at h4; exact absurd h4 (by decide)
    · rcases learnLemmas_phase' HL T hS hi ht h2 h3 with h5 | h5 <;> rw [h5] at h4 <;>
        exact absurd h4 (by decide)
  by_cases h2 : blockStart e i b + halfLen N ≤ t
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h2
    exact hno _ le_rfl (Nat.le_add_right _ _) (hg r (by omega))
  by_cases h3 : blockStart e i b ≤ t
  · exact hno (blockStart e i b + halfLen N + 0) (by omega) (by omega) (hg 0 (by omega))
  · have h4 := ht.2
    unfold blk at h4
    rw [learnLemmas_age T (T.notMem hi) ha hnf] at h4
    have h5 := learnLemmas_wakeAt_le ha
    have h6 := Nat.div_mul_le_self (t - wakeAt e i - tX N) (blockLen N)
    rw [h4] at h6
    refine hno (blockStart e i b) (by omega) ?_ hg0
    unfold blockStart at h3 ⊢
    omega

/-- Proposition 4.2 (p. 29) for LEARN: a good agent in state Learning in the same round is in the same
block -/
theorem learnLemmas_mate (H41 : Lemma41) (HC : HalfClock) (HL : LearnRule) (T : Team N f h e F) {b : ℕ}
    (hS : Starts e h b) {i j : Ag N k} (hi : Good w i) (hj : Good w j) {t : ℕ} (ht : Learns e b t i)
    (hp : (S e t j).ph = .learn) : Learns e b t j := by
  have hn := learnLemmas_numbers N
  have h1 := learnLemmas_window HC HL T hS hi ht
  have h2 := (H41 T).1 i hi
  have h3 := (H41 T).1 j hj
  refine ⟨hp, learnLemmas_blk T (T.notMem hj)
    (learnLemmas_awake T (T.notMem hj) (by rw [hp]; decide)) ?_ ?_
    (by unfold St.final; rw [hp]; decide)⟩
  · unfold blockStart at *; omega
  · unfold blockEnd blockStart at *; omega

/-- an agent is in state Learning in one round of a block -/
theorem learnLemmas_unique (HC : HalfClock) (HL : LearnRule) (T : Team N f h e F) {b : ℕ}
    (hS : Starts e h b) {i : Ag N k} (hi : Good w i) {t t' : ℕ} (ht : Learns e b t i)
    (ht' : Learns e b t' i) : t = t' := by
  have hn := learnLemmas_numbers N
  have h1 := learnLemmas_window HC HL T hS hi ht
  have h2 := learnLemmas_window HC HL T hS hi ht'
  have key : ∀ {t t'}, Learns e b t i → Learns e b t' i → t < t' → t' ≤ t + 3 * learnWin N → False := by
    intro t t' h3 h4 h5 h6
    have h7 := h4.1
    rcases learnLemmas_phase' HL T hS hi h3 h5 h6 with h8 | h8 <;> rw [h8] at h7 <;>
      exact absurd h7 (by decide)
  rcases Nat.lt_trichotomy t t' with h3 | h3 | h3
  · exact (key ht ht' h3 (by omega)).elim
  · exact h3
  · exact (key ht' ht h3 (by omega)).elim

/-- the registers `ω` and `ρ` from one block of a triple to the next -/
theorem learnLemmas_registers (HC : HalfClock) (HR : Registers) (HL : LearnRule) (T : Team N f h e F)
    {b : ℕ} (hS : Starts e h b) (hS' : Starts e h (b + 1)) (h3 : (b + 1) % 3 ≠ 0) {i : Ag N k}
    (hi : Good w i) :
    (S e (blockStart e i (b + 1)) i).om = (S e (blockStart e i b) i).om +
      (if (S e (blockEnd e i b) i).rho = true then 0 else 1) ∧
    (S e (blockStart e i (b + 1)) i).rho = (S e (blockEnd e i b) i).rho := by
  obtain ⟨t, ht⟩ := (HC T b hS i hi).2.2.2
  have h1 := (HL T b hS i hi t ht _ _ rfl rfl).2.2.2.2.1
  have h2 := ((HR T _ hS' i hi).2.2 b rfl).2 h3
  exact ⟨h2.1.trans h1, h2.2⟩

/-- `γ` only grows, and it counts the good agents after a gathering in LEARN -/
theorem learnLemmas_gam (H41 : Lemma41) (HC : HalfClock) (HR : Registers) (HL : LearnRule)
    (T : Team N f h e F) {b b1 t1 : ℕ} {v1 : Fin w.n} (hS : Starts e h b) (hb : b1 < b)
    (M : Merged e b1 true t1 v1) {i : Ag N k} (hi : Good w i) :
    w.goodCount ≤ (S e (blockStart e i b) i).gam := by
  have key : ∀ b', b1 < b' → b' ≤ b → w.goodCount ≤ (S e (blockStart e i b') i).gam := by
    intro b'
    induction b' with
    | zero => intro h1; omega
    | succ b' ih =>
      intro h1 h2
      have hS1 := learnLemmas_starts H41 T hS b' (by omega)
      rw [((HR T _ (learnLemmas_starts H41 T hS _ h2) i hi).2.2 b' rfl).1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · obtain ⟨t, ht⟩ := (HC T b' hS1 i hi).2.2.2
        rw [(HL T b' hS1 i hi t ht _ _ rfl rfl).2.2.2.1]
        exact (ih h3 (by omega)).trans (le_max_left _ _)
      · subst h3
        rw [(HL T b1 hS1 i hi t1 (learns_of_merged M hi) _ _ rfl rfl).2.2.2.1, (M i hi).1]
        exact (goodCount_le_cnt h _ fun j hj => ⟨(M j hj).1, (M j hj).2.1⟩).trans (le_max_right _ _)
  exact key b hb le_rfl

/-! ## D. Counting -/

/-- the set of the good agents -/
noncomputable abbrev learnLemmasGood (N k : ℕ) (w : GraphAgentInstance) : Finset (Ag N k) :=
  goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)

/-- at most `f` agents are not good -/
theorem learnLemmas_bad_card (T : Team N f h e F) : (learnLemmasGood N k w)ᶜ.card ≤ f := by
  have h1 := Finset.card_compl (learnLemmasGood N k w)
  rw [Fintype.card_fin, good_card h] at h1
  have h2 := T.few
  omega

/-- a count at a node is at most the number of good agents counted, plus `f` -/
theorem learnLemmas_cnt_le (T : Team N f h e F) (t : ℕ) (v : Fin w.n) (P : Option ℕ × St → Prop)
    [DecidablePred P] (A : Finset (Ag N k))
    (hA : ∀ i, Good w i → agentPosition e t i = v → P (shown e t i) → i ∈ A) : cnt e t v P ≤ A.card + f := by
  classical
  rw [cnt_eq]
  refine (Finset.card_le_card (t := A ∪ (learnLemmasGood N k w)ᶜ) fun i hi => ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (learnLemmas_bad_card T) _))
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
  by_cases hg : Good w i
  · exact Finset.mem_union_left _ (hA i hg h1 h2)
  · exact Finset.mem_union_right _ (Finset.mem_compl.2 hg)

/-- the arithmetic of p. 31 -/
theorem learnLemmas_arith {g f x y z z' : ℕ} (hg : (5 * f + 1) * (f + 1) + 1 ≤ g) (hz : g ≤ z)
    (hz' : g ≤ z') (hx : z ≤ x + guessFaults z) (hy : z' ≤ y + guessFaults z') : g + 2 * f < x + y := by
  have key : ∀ z, g ≤ z → f ≤ guessFaults z ∧ 5 * guessFaults z + 2 ≤ z := by
    intro z hz
    have h1 := guessFaults_fits (p := z) (by nlinarith [Nat.zero_le (f * f)])
    exact ⟨le_guessFaults (hg.trans hz),
      by nlinarith [Nat.zero_le (guessFaults z * guessFaults z)]⟩
  have h1 := key z hz
  have h2 := key z' hz'
  omega

/-! ## E. Corollary 4.1 and Lemma 4.2 from the fields that they use

`corollary41` and `lemma42` of `Design.lean` take `Obligations` as a whole, which contains Lemmas 4.3 to 4.5.
Here are the same proofs from the five fields that they use. -/

/-- `5f + 2` good agents that start block `b` on one node: then all good agents leave MERGE of the second
half together (Lemma 4.2, p. 30, for any `ρ`) -/
theorem learnLemmas_lemma42 (H41 : Lemma41) (HC : HalfClock) (H36 : Lemma36) (H32 : Theorem32)
    (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) :
    (∀ (v : Fin w.n) (A : Finset (Ag N k)), 5 * f + 2 ≤ A.card →
      (∀ i ∈ A, Good w i ∧ agentPosition e (blockStart e i b) i = v) → ∃ t v, Merged e b true t v) ∧
    ∀ hf, Meets e f b hf → ∃ t v, Merged e b true t v := by
  classical
  have hsame : ∀ (hf : Bool) (v : Fin w.n) (A : Finset (Ag N k)), 5 * f + 2 ≤ A.card →
      (∀ i ∈ A, Good w i ∧ agentPosition e (halfStart e i b hf) i = v) → Meets e f b hf := by
    intro hf v A hA hv
    refine ⟨firstGoodWake e + walkLen N + tX N + b * blockLen N + (if hf = true then halfLen N else 0), v,
      hA.trans (Finset.card_le_card fun i hi => ?_)⟩
    obtain ⟨hg, hp⟩ := hv i hi
    obtain ⟨h1, h2⟩ := (H41 T).1 i hg
    have h3 : firstGoodWake e + walkLen N + tX N + b * blockLen N + (if hf = true then halfLen N else 0) =
        halfStart e i b hf + (firstGoodWake e + walkLen N - wakeAt e i) := by
      unfold halfStart blockStart; omega
    obtain ⟨h4, h5⟩ := (HC T b hS i hg).1 hf (firstGoodWake e + walkLen N - wakeAt e i)
      (by unfold tX; omega)
    rw [h3]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, h4.trans hp, h5⟩
  have htrue : Meets e f b true → ∃ t v, Merged e b true t v := by
    intro H
    obtain ⟨t, s, ht⟩ := H36 T b true hS H
    exact H32 T b true t s hS ht
  have hall : ∀ hf, Meets e f b hf → ∃ t v, Merged e b true t v := by
    intro hf H
    cases hf with
    | true => exact htrue H
    | false =>
      obtain ⟨t, s, ht⟩ := H36 T b false hS H
      obtain ⟨t', v, hm⟩ := H32 T b false t s hS ht
      refine htrue (hsame true v (learnLemmasGood N k w) ?_ fun i hi => ⟨hi, ?_⟩)
      · rw [good_card h]; exact five_le T.many
      · exact ((HC T b hS i hi).2.2.1 t' (hm i hi).2).trans (hm i hi).1
  exact ⟨fun v A hA hv => hall false (hsame false v A hA hv), hall⟩

/-- Corollary 4.1 (p. 30) -/
theorem learnLemmas_corollary41 (H41 : Lemma41) (HC : HalfClock) (H35 : Lemma35) (H36 : Lemma36)
    (H32 : Theorem32) (T : Team N f h e F) {b : ℕ} (hS : Starts e h b)
    (hd : ∃ i j : Ag N k, Good w i ∧ Good w j ∧
      (S e (blockStart e i b) i).rho ≠ (S e (blockStart e j b) j).rho) :
    ∃ t v, Merged e b true t v := by
  obtain ⟨c, hc, hm⟩ := exists_min T
  obtain ⟨d, hdg, hne⟩ : ∃ d : Ag N k, Good w d ∧
      (S e (blockStart e d b) d).rho ≠ (S e (blockStart e c b) c).rho := by
    obtain ⟨i, j, hi, hj, hij⟩ := hd
    by_cases h1 : (S e (blockStart e i b) i).rho = (S e (blockStart e c b) c).rho
    · exact ⟨j, hj, fun h2 => hij (h1.trans h2.symm)⟩
    · exact ⟨i, hi, h1⟩
  -- the half in which the agent with the smallest label is a follower
  set hf := (S e (blockStart e c b) c).rho with hr
  have hh : ∀ i : Ag N k, Good w i →
      (S e (halfStart e i b hf) i).searcher = xor (S e (blockStart e i b) i).rho hf := by
    intro i hi
    have h1 := ((HC T b hS i hi).1 hf 0 (Nat.succ_pos _)).2.2.2
    have h2 : (S e (halfStart e i b hf) i).rho = (S e (blockStart e i b) i).rho := by
      cases hf with
      | false => rfl
      | true => exact (HC T b hS i hi).2.1
    unfold St.searcher
    rw [h2]
    exact congrArg _ h1
  refine (learnLemmas_lemma42 H41 HC H36 H32 T hS).2 hf (H35 T b hf hS ⟨c, hc, hm, ?_⟩ ⟨d, hdg, ?_⟩)
  · rw [hh c hc, ← hr, Bool.xor_self]
  · rw [hh d hdg]
    revert hne
    cases (S e (blockStart e d b) d).rho <;> cases hf <;> simp

end runs

/-! ## F. Lemma 4.3 -/

/-- **Lemma 4.3 (p. 30)** -/
theorem learnLemmas_lemma43 (H41 : Lemma41) (HC : HalfClock) (HR : Registers) (H35 : Lemma35)
    (H36 : Lemma36) (H32 : Theorem32) (HL : LearnRule) : Lemma43 := by
  intro N k f w h e F T b hS hno
  classical
  by_cases hex : ∃ i, Good w i ∧ ∃ t, Learns e b t i ∧ (S e (t + 1) i).ph = .opt
  swap
  · obtain ⟨c, -⟩ := exists_min T
    exact ⟨agentPosition e 0 c, fun i hi t hl ho => absurd ⟨i, hi, t, hl, ho⟩ hex⟩
  obtain ⟨i', hi', t', hl', ho'⟩ := hex
  refine ⟨agentPosition e t' i', fun i hi t hl ho => ?_⟩
  by_contra hne
  have hn := learnLemmas_numbers N
  -- `ω` is still `0`
  have hom : ∀ b' ≤ b, b' / 3 = b / 3 → ∀ i : Ag N k, Good w i → (S e (blockStart e i b') i).om = 0 := by
    intro b'
    induction b' with
    | zero => intro h1 _ i hi; exact ((HR T 0 (learnLemmas_starts H41 T hS 0 h1) i hi).1 rfl).1
    | succ b' ih =>
      intro h1 h2 i hi
      have hS1 := learnLemmas_starts H41 T hS _ h1
      by_cases h3 : (b' + 1) % 3 = 0
      · exact ((HR T _ hS1 i hi).1 h3).1
      · have h4 : b' / 3 = b / 3 := by omega
        have h5 := (learnLemmas_registers HC HR HL T (learnLemmas_starts H41 T hS b' (by omega)) hS1 h3
          hi).1
        have h6 : (S e (blockEnd e i b') i).rho = true :=
          Bool.eq_true_of_not_eq_false (hno b' (by omega) h4 i hi)
        rw [h5, ih (by omega) h4 i hi, ite_eq_left h6]
  -- so an optimist has a short label and sees many agents
  have hdoubt : ∀ (i : Ag N k) (t : ℕ), Good w i → Learns e b t i → (S e (t + 1) i).ph = .opt →
      3 * codeLen (lab h i) < 2 * (b + 1) ∧
      max (S e (blockStart e i b) i).gam (cnt e t (agentPosition e t i) fun y => y.2.ph = .learn) ≤
        cnt e t (agentPosition e t i) (fun y => y.2.ph = .learn) +
        guessFaults (max (S e (blockStart e i b) i).gam
          (cnt e t (agentPosition e t i) fun y => y.2.ph = .learn)) := by
    intro i t hi hl ho
    by_contra hD
    have h1 := ((HL T b hS i hi t hl _ _ rfl rfl).2.2.2.2.2.2 (fun h2 => h2.elim
      (fun h3 => h3 (hom b le_rfl rfl i hi)) hD)).1 0 (by omega)
    rw [Nat.add_zero, ho] at h1
    exact absurd h1 (by decide)
  obtain ⟨a1, a2⟩ := hdoubt i t hi hl ho
  obtain ⟨b1, b2⟩ := hdoubt i' t' hi' hl' ho'
  have hend : ∀ (i : Ag N k) (t : ℕ), Good w i → Learns e b t i →
      agentPosition e (blockEnd e i b) i = agentPosition e t i := fun i t hi hl =>
    (HL T b hS i hi t hl _ _ rfl rfl).2.2.1
  -- the labels differ, so the good agents have gathered in an earlier LEARN
  have hlab : lab h i ≠ lab h i' := fun he => hne (by
    have h1 : i = i' := Fin.cast_injective h (T.inj he)
    subst h1
    rw [← hend i t hi hl, hend i t' hi hl'])
  obtain ⟨p, -, hp, -, -, ⟨hp1, x, y, hx, hy, hxy⟩, -⟩ := transformedLabel_differ_of_ne hlab
  have hp' : 3 * (p - 1) < b := by
    rw [length_labelCode] at hp
    have h1 := codeLen_eq (min (lab h i) (lab h i'))
    have h2 : 3 * codeLen (min (lab h i) (lab h i')) < 2 * (b + 1) := by
      rcases min_choice (lab h i) (lab h i') with h3 | h3 <;> rw [h3] <;> assumption
    omega
  have hSp := learnLemmas_starts H41 T hS _ hp'.le
  obtain ⟨t1, v1, M⟩ := learnLemmas_corollary41 H41 HC H35 H36 H32 T hSp ⟨i, i', hi, hi', by
    have h5 := ((HR T _ hSp i hi).1 (by omega)).2
    have h6 := ((HR T _ hSp i' hi').1 (by omega)).2
    rw [show 3 * (p - 1) / 3 = p - 1 by omega] at h5 h6
    rw [h5, h6, hx, hy]
    exact hxy⟩
  have hsum := learnLemmas_arith (strong_le T.many)
    ((learnLemmas_gam H41 HC HR HL T hS hp' M hi).trans (le_max_left _ _))
    ((learnLemmas_gam H41 HC HR HL T hS hp' M hi').trans (le_max_left _ _)) a2 b2
  -- but no good agent is counted twice
  have hle : ∀ (i : Ag N k) (t : ℕ), Good w i → Learns e b t i →
      cnt e t (agentPosition e t i) (fun y => y.2.ph = .learn) ≤
        ((learnLemmasGood N k w).filter fun j =>
          agentPosition e (blockEnd e j b) j = agentPosition e t i).card + f := fun i t hi hl =>
    learnLemmas_cnt_le T t _ _ _ fun j hj h1 h2 => Finset.mem_filter.2 ⟨hj, by
      rw [hend j t hj (learnLemmas_mate H41 HC HL T hS hi hj hl h2), h1]⟩
  have h1 := hle i t hi hl
  have h2 := hle i' t' hi' hl'
  have h3 := Finset.card_union_of_disjoint (Finset.disjoint_filter (s := learnLemmasGood N k w)
    (p := fun j : Ag N k => agentPosition e (blockEnd e j b) j = agentPosition e t i)
    (q := fun j : Ag N k => agentPosition e (blockEnd e j b) j = agentPosition e t' i')
    |>.2 fun _ _ h5 h6 => hne (h5.symm.trans h6))
  have h4 := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun j : Ag N k => agentPosition e (blockEnd e j b) j = agentPosition e t i)
      (learnLemmasGood N k w))
    (Finset.filter_subset (fun j : Ag N k => agentPosition e (blockEnd e j b) j = agentPosition e t' i')
      (learnLemmasGood N k w)))
  rw [h3, good_card h] at h4
  omega

/-! ## G. Lemma 4.4 -/

section next
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- one good agent with `ω ≠ 0` and all good agents together: LEARN returns `0` to all -/
theorem learnLemmas_all_zero (HL : LearnRule) (T : Team N f h e F) {b t : ℕ} {v : Fin w.n}
    (hS : Starts e h b) (M : Merged e b true t v) {a : Ag N k} (ha : Good w a)
    (hom : (S e (blockStart e a b) a).om ≠ 0) : ∀ i : Ag N k, Good w i → Zero e b i := by
  have hA := HL T b hS a ha t (learns_of_merged M ha) _ _ rfl rfl
  obtain ⟨-, hoA⟩ := hA.2.2.2.2.2.1 (Or.inl hom)
  intro i hi
  rcases learnLemmas_phase HL T hS hi (learns_of_merged M hi) with h1 | h1
  · exact h1.1
  · refine h1.2.2 ⟨0, Nat.zero_le _, fun r hr => ⟨a, ?_, ?_⟩⟩
    · rw [show t + 1 + 0 + r = t + (1 + r) by omega, hA.2.1 _ (by omega), (M a ha).1, (M i hi).1]
    · rw [show t + 1 + 0 + r = t + 1 + r by omega]; exact hoA r (by omega)

/-- **From one block of a triple to the next.** LEARN returned `0` to a good agent; and if it returned `0`
to all of them, then `5f + 2` of them ended the block on one node. -/
theorem learnLemmas_next (H41 : Lemma41) (HC : HalfClock) (HR : Registers) (H35 : Lemma35)
    (H36 : Lemma36) (H32 : Theorem32) (HL : LearnRule) (T : Team N f h e F) {b : ℕ} (hS : Starts e h b)
    (hS' : Starts e h (b + 1)) (h3 : (b + 1) % 3 ≠ 0) (hz : ∃ a : Ag N k, Good w a ∧ Zero e b a)
    (hc : (∀ i : Ag N k, Good w i → Zero e b i) → ∃ (v : Fin w.n) (A : Finset (Ag N k)),
      5 * f + 2 ≤ A.card ∧ ∀ i ∈ A, Good w i ∧ agentPosition e (blockEnd e i b) i = v) :
    (∃ t v, Merged e (b + 1) true t v) ∧ ∀ i : Ag N k, Good w i → Zero e (b + 1) i := by
  obtain ⟨a, ha, hza⟩ := hz
  have hreg := fun (i : Ag N k) (hi : Good w i) => learnLemmas_registers HC HR HL T hS hS' h3 hi
  have hM : ∃ t v, Merged e (b + 1) true t v := by
    by_cases hall : ∀ i : Ag N k, Good w i → Zero e b i
    · obtain ⟨v, A, hA, hv⟩ := hc hall
      exact (learnLemmas_lemma42 H41 HC H36 H32 T hS').1 v A hA fun i hi =>
        ⟨(hv i hi).1, (learnLemmas_next_node T hS hS' (hv i hi).1).trans (hv i hi).2⟩
    · push Not at hall
      obtain ⟨c, hcg, hzc⟩ := hall
      refine learnLemmas_corollary41 H41 HC H35 H36 H32 T hS' ⟨a, c, ha, hcg, fun he => hzc ?_⟩
      rw [(hreg a ha).2, (hreg c hcg).2] at he
      exact he.symm.trans hza
  refine ⟨hM, ?_⟩
  obtain ⟨t, v, M⟩ := hM
  refine learnLemmas_all_zero HL T hS' M ha ?_
  have h4 : (S e (blockEnd e a b) a).rho = false := hza
  rw [(hreg a ha).1, h4]
  exact Nat.succ_ne_zero _

/-- the first case of the proof of Lemma 4.4 (p. 32): LEARN returned `0` to all good agents in the first
block of the triple in which it returned `0` at all; then they are on at most `f + 1` nodes -/
theorem learnLemmas_few_nodes (H41 : Lemma41) (HC : HalfClock) (HL : LearnRule) (H43 : Lemma43)
    (T : Team N f h e F) {b : ℕ} (hS : Starts e h b)
    (hno : ∀ b' < b, b' / 3 = b / 3 → ∀ i : Ag N k, Good w i → ¬ Zero e b' i)
    (hall : ∀ i : Ag N k, Good w i → Zero e b i) : ∃ (v : Fin w.n) (A : Finset (Ag N k)),
      5 * f + 2 ≤ A.card ∧ ∀ i ∈ A, Good w i ∧ agentPosition e (blockEnd e i b) i = v := by
  classical
  have hn := learnLemmas_numbers N
  obtain ⟨v, hv⟩ := H43 T b hS hno
  -- a round of all the periods of `2 T_N` rounds
  set R := firstGoodWake e + tX N + b * blockLen N + halfLen N + tX N + 2 * learnWin N with hR
  have htime : ∀ (i : Ag N k) (t : ℕ), Good w i → Learns e b t i →
      t + 2 * learnWin N < R + learnWin N ∧ R ≤ t + 2 * learnWin N := by
    intro i t hi hl
    have h1 := learnLemmas_window HC HL T hS hi hl
    have h2 := (H41 T).1 i hi
    unfold blockStart at h1
    omega
  have hnode : ∀ i ∈ learnLemmasGood N k w, agentPosition e (blockEnd e i b) i ∈
      insert v ((learnLemmasGood N k w)ᶜ.image fun j => agentPosition e R j) := by
    intro i hi
    obtain ⟨t, ht⟩ := (HC T b hS i hi).2.2.2
    rw [(HL T b hS i hi t ht _ _ rfl rfl).2.2.1]
    have h1 := htime i t hi ht
    rcases learnLemmas_phase HL T hS hi ht with h2 | h2
    · exact Finset.mem_insert.2 (Or.inl (hv i hi t ht (h2.2 0 (by omega))))
    · obtain ⟨a, ha, h3⟩ := h2.2.1 (hall i hi)
      obtain ⟨j, h4, h5⟩ := h3 (R - (t + 1 + a)) (by omega)
      rw [show t + 1 + a + (R - (t + 1 + a)) = R by omega] at h4 h5
      by_cases hj : Good w j
      · refine Finset.mem_insert.2 (Or.inl ?_)
        obtain ⟨s, hs⟩ := (HC T b hS j hj).2.2.2
        have h6 := htime j s hj hs
        have h7 := (HL T b hS j hj s hs _ _ rfl rfl).2.1 (R - s) (by omega)
        rw [show s + (R - s) = R by omega, h4] at h7
        rw [h7]
        refine hv j hj s hs ?_
        rcases learnLemmas_phase HL T hS hj hs with h8 | h8
        · exact h8.2 0 (by omega)
        · have h9 := h8.1 (R - (s + 1)) (by omega)
          rw [show s + 1 + (R - (s + 1)) = R by omega, h5] at h9
          exact absurd h9 (by decide)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_compl.2 hj, h4⟩))
  have hcard : (insert v ((learnLemmasGood N k w)ᶜ.image fun j => agentPosition e R j)).card ≤ f + 1 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (learnLemmas_bad_card T)))
  obtain ⟨u, -, hu⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 5 * f + 1) hnode (by
    rw [good_card h]
    have h1 := strong_le T.many
    have h2 := Nat.mul_le_mul_right (5 * f + 1) hcard
    rw [Nat.mul_comm (f + 1)] at h2
    omega)
  exact ⟨u, _, hu, fun i hi => Finset.mem_filter.1 hi⟩

end next

/-- **Lemma 4.4 (p. 31)** -/
theorem learnLemmas_lemma44 (H41 : Lemma41) (HC : HalfClock) (HR : Registers) (H35 : Lemma35)
    (H36 : Lemma36) (H32 : Theorem32) (HL : LearnRule) : Lemma44 := by
  intro N k f w h e F T m j j' hjj hj' _ hz hS'
  classical
  have hst := learnLemmas_starts H41 T hS'
  -- the first block of the triple with a `0`
  have hex : ∃ n, ∃ i : Ag N k, Good w i ∧ Zero e (3 * m + n) i := ⟨j, hz⟩
  set n := Nat.find hex with hn
  have hz0 : ∃ i : Ag N k, Good w i ∧ Zero e (3 * m + n) i := Nat.find_spec hex
  have hnj : n ≤ j := Nat.find_min' hex hz
  have hno : ∀ b' < 3 * m + n, b' / 3 = (3 * m + n) / 3 → ∀ i : Ag N k, Good w i → ¬ Zero e b' i := by
    intro b' h1 h2 i hi h3
    refine Nat.find_min hex (m := b' - 3 * m) (by omega) ⟨i, hi, ?_⟩
    rw [show 3 * m + (b' - 3 * m) = b' by omega]; exact h3
  have key : ∀ q, n + q + 1 ≤ j' → (∃ t v, Merged e (3 * m + (n + q + 1)) true t v) ∧
      ∀ i : Ag N k, Good w i → Zero e (3 * m + (n + q + 1)) i := by
    intro q
    induction q with
    | zero =>
      intro hq
      exact learnLemmas_next H41 HC HR H35 H36 H32 HL T (b := 3 * m + n) (hst _ (by omega))
        (hst _ (by omega)) (by omega) hz0 (learnLemmas_few_nodes H41 HC HL
          (learnLemmas_lemma43 H41 HC HR H35 H36 H32 HL) T (hst _ (by omega)) hno)
    | succ q ih =>
      intro hq
      obtain ⟨⟨t, v, M⟩, hz1⟩ := ih (by omega)
      have hS1 := hst (3 * m + (n + q + 1)) (by omega)
      obtain ⟨i, hi, -⟩ := hz0
      refine learnLemmas_next H41 HC HR H35 H36 H32 HL T (b := 3 * m + (n + q + 1)) hS1
        (hst _ (by omega)) (by omega) ⟨i, hi, hz1 i hi⟩ fun _ => ⟨v, learnLemmasGood N k w, ?_, ?_⟩
      · rw [good_card h]; exact five_le T.many
      · intro i hi
        exact ⟨hi, (HL T _ hS1 i hi t (learns_of_merged M hi) _ _ rfl rfl).2.2.1.trans (M i hi).1⟩
  have h1 := key (j' - (n + 1)) (by omega)
  rwa [show n + (j' - (n + 1)) + 1 = j' by omega] at h1

/-! ## H. Lemma 4.5 -/

section declare
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- the states Optimist and Pessimist come from state Learning -/
theorem learnLemmas_trace (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {s : ℕ} (hs : blockStart e i b ≤ s) (hp : (S e s i).ph = .opt ∨ (S e s i).ph = .pess) :
    ∃ t, blockStart e i b ≤ t ∧ t < s ∧ (S e t i).ph = .learn ∧
      ∀ u, t < u → u ≤ s → (S e u i).ph = .opt ∨ (S e u i).ph = .pess := by
  induction s, hs using Nat.le_induction with
  | base => rw [(hS i hi).2.1] at hp; rcases hp with hp | hp <;> exact absurd hp (by decide)
  | succ s hs ih =>
    obtain ⟨l, d, arr, ob, h1, -⟩ := learnLemmas_step T (T.notMem hi) (learnLemmas_awake_block T hS hi hs)
    have hp' := hp
    rw [h1] at hp'
    rcases (learnLemmas_act _).2.2.1 hp' with h2 | h2
    · refine ⟨s, hs, Nat.lt_succ_self s, h2, fun u h3 h4 => ?_⟩
      rw [show u = s + 1 by omega]; exact hp
    · obtain ⟨t, h3, h4, h5, h6⟩ := ih h2
      refine ⟨t, h3, by omega, h5, fun u h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h8) with h9 | h9
      · exact h6 u h7 (by omega)
      · rw [h9]; exact hp

/-- a good agent that has declared at the end of a block did so right after CHECK-GATHERING, in the third
block of a triple -/
theorem learnLemmas_declared (HC : HalfClock) (HL : LearnRule) (HK : CheckRule) (T : Team N f h e F)
    {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i) (hd : (S e (blockEnd e i b) i).ph = .done)
    {t : ℕ} (ht : Learns e b t i) : b % 3 = 2 ∧ (S e (t + 1 + 3 * learnWin N + 1) i).ph = .done ∧
      ∀ s < t + 1 + 3 * learnWin N + 1, (S e s i).ph ≠ .done := by
  classical
  have hF := T.notMem hi
  have hex : ∃ s, (S e s i).ph = .done := ⟨_, hd⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = Nat.find hex := ⟨_, rfl⟩
  have h1 : (S e d i).ph = .done := hdd ▸ Nat.find_spec hex
  have h2 : ∀ s < d, (S e s i).ph ≠ .done := fun s hs => Nat.find_min hex (hdd ▸ hs)
  have h3 : d ≤ blockEnd e i b := hdd ▸ Nat.find_min' hex hd
  have hg := (hS i hi).2.1
  have h4 : blockStart e i b < d := by
    by_contra hn
    rw [(final_stays T hF (Or.inl h1) _ (Nat.le_of_not_lt hn)).1, h1] at hg
    exact absurd hg (by decide)
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have h5 : (S e c i).ph = .check := by
    obtain ⟨l, d, arr, ob, h6, -⟩ := learnLemmas_step T hF
      (learnLemmas_awake_block T hS hi (t := c) (by omega))
    rw [h6] at h1
    exact ((learnLemmas_act _).1 h1).resolve_left (h2 c (Nat.lt_succ_self c))
  have h6 : blockStart e i b ≠ c := by
    rintro rfl; rw [h5] at hg; exact absurd hg (by decide)
  obtain ⟨p, rfl⟩ : ∃ p, c = p + 1 := ⟨c - 1, by omega⟩
  have hap := learnLemmas_awake_block T hS hi (t := p) (by omega)
  obtain ⟨h7, h8⟩ : ((S e p i).ph = .opt ∨ (S e p i).ph = .pess) ∧ blk N (S e p i) % 3 = 2 := by
    obtain ⟨l, d, arr, ob, h6, -⟩ := learnLemmas_step T hF hap
    rw [h6] at h5
    exact (learnLemmas_act _).2.1 h5
  have h9 : b % 3 = 2 := by
    rwa [learnLemmas_blk (b := b) T hF hap (by omega) (by omega)
      (by unfold St.final; rcases h7 with h7 | h7 <;> rw [h7] <;> decide)] at h8
  obtain ⟨t', q1, q2, q3, q4⟩ := learnLemmas_trace T hS hi (s := p) (by omega) h7
  have q5 : Learns e b t' i := ⟨q3, learnLemmas_blk T hF
    (learnLemmas_awake_block T hS hi q1) q1 (by omega) (by unfold St.final; rw [q3]; decide)⟩
  obtain rfl := learnLemmas_unique HC HL T hS hi ht q5
  have q6 := (HK T b hS h9 i hi t ht _ rfl).1
  have q7 : p + 1 = t + 1 + 3 * learnWin N := by
    rcases Nat.lt_trichotomy (p + 1) (t + 1 + 3 * learnWin N) with r | r | r
    · rcases learnLemmas_phase' HL T hS hi ht (u := p + 1) (by omega) (by omega) with r1 | r1 <;>
        rw [r1] at h5 <;> exact absurd h5 (by decide)
    · exact r
    · rcases q4 (t + 1 + 3 * learnWin N) (by omega) (by omega) with r1 | r1 <;>
        rw [r1] at q6 <;> exact absurd q6 (by decide)
  rw [← q7]
  exact ⟨h9, h1, h2⟩

/-- `ω` at the end of a triple counts the blocks in which LEARN returned `0` -/
theorem learnLemmas_om (HC : HalfClock) (HR : Registers) (HL : LearnRule) (T : Team N f h e F) {m : ℕ}
    (hS0 : Starts e h (3 * m)) (hS1 : Starts e h (3 * m + 1)) (hS2 : Starts e h (3 * m + 2)) {i : Ag N k}
    (hi : Good w i) : (S e (blockEnd e i (3 * m + 2)) i).om =
      (if (S e (blockEnd e i (3 * m)) i).rho = true then 0 else 1) +
      (if (S e (blockEnd e i (3 * m + 1)) i).rho = true then 0 else 1) +
      (if (S e (blockEnd e i (3 * m + 2)) i).rho = true then 0 else 1) := by
  obtain ⟨t, ht⟩ := (HC T _ hS2 i hi).2.2.2
  rw [(HL T _ hS2 i hi t ht _ _ rfl rfl).2.2.2.2.1,
    (learnLemmas_registers HC HR HL T hS1 hS2 (by omega) hi).1,
    (learnLemmas_registers HC HR HL T hS0 hS1 (by omega) hi).1,
    ((HR T _ hS0 i hi).1 (by omega)).1, Nat.zero_add]

end declare

/-- **Lemma 4.5 (p. 33)** -/
theorem learnLemmas_lemma45 (H41 : Lemma41) (HC : HalfClock) (HR : Registers) (H35 : Lemma35)
    (H36 : Lemma36) (H32 : Theorem32) (HL : LearnRule) (HK : CheckRule) : Lemma45 := by
  intro N k f w h e F T b hS hz
  classical
  obtain ⟨a, ha, hda⟩ := hz
  have H44 : Lemma44 := learnLemmas_lemma44 H41 HC HR H35 H36 H32 HL
  obtain ⟨t0, ht0⟩ := (HC T b hS a ha).2.2.2
  obtain ⟨hb, hca, -⟩ := learnLemmas_declared HC HL HK T hS ha hda ht0
  obtain ⟨m, rfl⟩ : ∃ m, b = 3 * m + 2 := ⟨b / 3, by omega⟩
  have hS0 : Starts e h (3 * m) := learnLemmas_starts H41 T hS _ (by omega)
  have hS1 : Starts e h (3 * m + 1) := learnLemmas_starts H41 T hS _ (by omega)
  have hom := fun (i : Ag N k) (hi : Good w i) => learnLemmas_om HC HR HL T hS0 hS1 hS hi
  -- all good agents are together in the last LEARN
  obtain ⟨⟨t, v, M⟩, hz2⟩ : (∃ t v, Merged e (3 * m + 2) true t v) ∧
      ∀ i : Ag N k, Good w i → Zero e (3 * m + 2) i := by
    have h1 := HK T _ hS hb a ha t0 ht0 _ rfl
    have h2 := (h1.2.2.1 hca).1
    rw [h1.2.1, hom a ha] at h2
    by_cases h3 : (S e (blockEnd e a (3 * m)) a).rho = true
    · by_cases h4 : (S e (blockEnd e a (3 * m + 1)) a).rho = true
      · rw [ite_eq_left h3, ite_eq_left h4] at h2
        split_ifs at h2 <;> omega
      · exact H44 T m 1 2 (by omega) le_rfl hS1 ⟨a, ha, Bool.eq_false_of_not_eq_true h4⟩ hS
    · exact H44 T m 0 2 (by omega) le_rfl hS0 ⟨a, ha, Bool.eq_false_of_not_eq_true h3⟩ hS
  have hck := fun (i : Ag N k) (hi : Good w i) => HK T _ hS hb i hi t (learns_of_merged M hi) _ rfl
  have hpos : ∀ i : Ag N k, Good w i → agentPosition e (t + 1 + 3 * learnWin N) i = v := by
    intro i hi
    rw [show t + 1 + 3 * learnWin N = t + (3 * learnWin N + 1) by omega,
      (HL T _ hS i hi t (learns_of_merged M hi) _ _ rfl rfl).2.1 _ le_rfl, (M i hi).1]
  obtain rfl := learnLemmas_unique HC HL T hS ha (learns_of_merged M ha) ht0
  -- the vote that the first agent saw has a good voter
  have hvote := ((hck a ha).2.2.1 hca).2
  rw [hpos a ha] at hvote
  have hguess : f ≤ guessFaults (here e (t + 1 + 3 * learnWin N) v).card := by
    rw [here_card]
    exact le_guessFaults ((strong_le T.many).trans
      (goodCount_le_cnt h (fun _ => True) fun j hj => ⟨hpos j hj, trivial⟩))
  obtain ⟨c, hc, hc3⟩ : ∃ c : Ag N k, Good w c ∧ (S e (t + 1 + 3 * learnWin N) c).om = 3 := by
    by_contra hn
    push Not at hn
    have h1 := learnLemmas_cnt_le T (t + 1 + 3 * learnWin N) v (fun y => y.2.ph = .check ∧ y.2.om = 3) ∅
      fun i hi _ h2 => absurd h2.2 (hn i hi)
    rw [Finset.card_empty] at h1
    omega
  -- so LEARN returned `0` to it in the whole triple, and to all good agents in the last two blocks
  have hz1 : ∀ i : Ag N k, Good w i → Zero e (3 * m + 1) i := by
    refine (H44 T m 0 1 (by omega) (by omega) hS0 ⟨c, hc, ?_⟩ hS1).2
    refine Bool.eq_false_of_not_eq_true fun h1 => ?_
    rw [(hck c hc).2.1, hom c hc] at hc3
    change (S e (blockEnd e c (3 * m)) c).rho = true at h1
    rw [ite_eq_left h1] at hc3
    split_ifs at hc3 <;> omega
  have hdone : ∀ i : Ag N k, Good w i → (S e (t + 1 + 3 * learnWin N + 1) i).ph = .done := by
    intro i hi
    refine (hck i hi).2.2.2 ⟨?_, by rw [hpos i hi]; exact hvote⟩
    have h1 : (S e (blockEnd e i (3 * m + 1)) i).rho = false := hz1 i hi
    have h2 : (S e (blockEnd e i (3 * m + 2)) i).rho = false := hz2 i hi
    rw [(hck i hi).2.1, hom i hi, h1, h2]
    split_ifs <;> simp_all
  have hstay : ∀ i : Ag N k, Good w i → t + 1 + 3 * learnWin N + 1 ≤ blockEnd e i (3 * m + 2) ∧
      S e (blockEnd e i (3 * m + 2)) i = S e (t + 1 + 3 * learnWin N + 1) i ∧
      agentPosition e (t + 1 + 3 * learnWin N + 1) i = v := by
    intro i hi
    have h1 := HL T _ hS i hi t (learns_of_merged M hi) _ _ rfl rfl
    have h2 : t + 1 + 3 * learnWin N + 1 ≤ blockEnd e i (3 * m + 2) := by have := h1.1; omega
    have h3 := final_stays T (T.notMem hi) (Or.inl (hdone i hi)) _ h2
    exact ⟨h2, h3.1, by rw [← h3.2, h1.2.2.1, (M i hi).1]⟩
  refine ⟨t + 1 + 3 * learnWin N + 1, v, fun i hi => ⟨(hstay i hi).1, hdone i hi, (hstay i hi).2.2⟩,
    fun s hs i hi => ?_⟩
  exact (learnLemmas_declared HC HL HK T hS hi (by rw [(hstay i hi).2.1]; exact hdone i hi)
    (learns_of_merged M hi)).2.2 s hs

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
