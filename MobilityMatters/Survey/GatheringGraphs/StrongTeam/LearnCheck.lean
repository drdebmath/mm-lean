module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

@[expose] public section

/-!
# LEARN and CHECK-GATHERING of our repaired GATHER: `LearnRule` and `CheckRule` (hub task #7155)

Source: [Bouchard2022Polynomial], LEARN and CHECK-GATHERING, p. 28; lines 12-27 of Algorithm 3, p. 27.
The rule is our repaired version of GATHER, `StrongTeam/Design.lean` (#7144), never the printed
algorithm; LEARN and CHECK-GATHERING are as printed there. No survey row is proved or booked here.

Both obligations are proved **for all `N`, `k`, `f`, graphs and runs of `Team`** (dormant agents, shared
starts, Byzantine agents that show any label and any state), with **no hypothesis**: no other field of
`Obligations` is used. In particular `LearnRule` does not assume the timeline of the block (#7154): the
place of state Learning inside the block is proved here from the rule of the agent alone.

## How

* `J` (before state Learning) and `L` (after it) describe one agent of block `b` round by round:
  GROUP, Build-up and MERGE of the second half last at most `groupLen`, `groupLen` and
  `syncAt + shift + 1` rounds (`J_step`, `L_step`), so state Learning comes in round
  `bclock ≤ 2 * halfLen - 1` of the block, and `γ`, `ω` are still those of the block start
  (`before_learn`, `at_learn`). This leaves one round of slack in `t + 2 + 3 * learnWin ≤ blockEnd`.
* The age of a good agent counts the rounds since its wake-up (`age_run`), so `blk` and `bclock` are the
  block and the round of the block (`clock`); a good agent never halts inside a started block
  (`b < 3 * codeLen`).
* States Optimist and Pessimist (`wait_phase`, `learn_end`): `run` is the length of the last run of
  rounds with an optimist (`runSeq_spec`), and `hit` is set iff `2 * learnWin` such rounds in a row lie in
  the `3 * learnWin` rounds (`hitSeq_spec`), the last round counted before the decision.
* Counting: the agent counts itself in state Learning (`learners_eq`) and in the vote of
  CHECK-GATHERING (`sure_eq`); an optimist of the node is another agent, since the agent is a
  pessimist (`opt_iff`). Byzantine agents count with the state they show, as in the statements.

## Edge checks (done before the proofs)

`f = 0`, two good agents, agents on one node, a Byzantine agent that changes the state it shows between
rounds, and the last block (`b + 1 = 3 * codeLen`, the halt test uses the age at the start of the round)
were traced against the rule; no counterexample. The proofs above cover all of them.

## Status

| Source | Lean name | Status |
| --- | --- | --- |
| LEARN at one node, p. 28 | `learnRule : LearnRule` | PROVED, no hypothesis |
| CHECK-GATHERING at one node, p. 28 | `checkRule : CheckRule` | PROVED, no hypothesis |
| place of state Learning in the block | `at_learn` | PROVED (agent's own rule; `Team`, `Starts`) |
| the clock of a block, the age | `clock`, `age_run` | PROVED (`Team`, `Starts`) |
| the counter `run`/`hit` of p. 28 | `runSeq_spec`, `hitSeq_spec` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.LearnCheck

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
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
open MobilityMatters.Survey.Rendezvous

/-! ## A. The rule, field by field -/

/-- the fields that the moves of GROUP and MERGE do not touch -/
def Keep (s r : St) : Prop :=
  r.ph = s.ph ∧ r.clk = s.clk ∧ r.h2 = s.h2 ∧ r.gam = s.gam ∧ r.om = s.om ∧ r.bclk = s.bclk ∧
    r.rho = s.rho

theorem Keep.trans {s r q : St} (h1 : Keep s r) (h2 : Keep r q) : Keep s q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

section rule
variable {N D d : ℕ} {arr : Fin D → Fin D}

theorem keep_adv (s : St) : Keep s (adv N D d arr s).1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keep_back (s : St) : Keep s (back D s).1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keep_tour (r : ℕ) (s : St) : Keep s (tour N D d arr r s).1 := by
  unfold tour
  split_ifs
  · exact keep_adv s
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact keep_back s

theorem keep_follow (ob : Obs) (c : ℕ) (s : St) : Keep s (followStep N D d arr ob c s).1 := by
  unfold followStep
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact keep_adv s
  · exact keep_back s

theorem keep_search (ob : Obs) (σ c : ℕ) (s : St) : Keep s (searchStep N D d arr ob σ c s).1 := by
  unfold searchStep
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Keep.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (keep_tour _ _)
  · exact keep_tour _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact keep_adv s
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact keep_back s
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact keep_back s

/-- MERGE before the end keeps the fields -/
theorem keep_mergeMove (ob : Obs) (s : St) : Keep s (mergeMove N D d arr ob s).1 := by
  unfold mergeMove
  dsimp only
  split_ifs <;> first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact keep_adv s
    | exact keep_tour _ _

theorem tour_won (r : ℕ) (s : St) : (tour N D d arr r s).1.won = s.won := by
  unfold tour; split_ifs <;> rfl

/-- `won` changes only in round `verdictAt` -/
theorem won_mergeMove (ob : Obs) (s : St) (hv : s.clk ≠ verdictAt N) :
    (mergeMove N D d arr ob s).1.won = s.won := by
  unfold mergeMove
  dsimp only
  split_ifs <;> first | rfl | exact tour_won _ _

@[simp] theorem ss_ph (ob : Obs) (σ c : ℕ) (s : St) : (searchStep N D d arr ob σ c s).1.ph = s.ph :=
  (keep_search ob σ c s).1
@[simp] theorem ss_clk (ob : Obs) (σ c : ℕ) (s : St) : (searchStep N D d arr ob σ c s).1.clk = s.clk :=
  (keep_search ob σ c s).2.1
@[simp] theorem ss_h2 (ob : Obs) (σ c : ℕ) (s : St) : (searchStep N D d arr ob σ c s).1.h2 = s.h2 :=
  (keep_search ob σ c s).2.2.1
@[simp] theorem ss_gam (ob : Obs) (σ c : ℕ) (s : St) : (searchStep N D d arr ob σ c s).1.gam = s.gam :=
  (keep_search ob σ c s).2.2.2.1
@[simp] theorem ss_om (ob : Obs) (σ c : ℕ) (s : St) : (searchStep N D d arr ob σ c s).1.om = s.om :=
  (keep_search ob σ c s).2.2.2.2.1
@[simp] theorem ss_bclk (ob : Obs) (σ c : ℕ) (s : St) :
    (searchStep N D d arr ob σ c s).1.bclk = s.bclk := (keep_search ob σ c s).2.2.2.2.2.1
@[simp] theorem fs_ph (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.ph = s.ph :=
  (keep_follow ob c s).1
@[simp] theorem fs_clk (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.clk = s.clk :=
  (keep_follow ob c s).2.1
@[simp] theorem fs_h2 (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.h2 = s.h2 :=
  (keep_follow ob c s).2.2.1
@[simp] theorem fs_gam (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.gam = s.gam :=
  (keep_follow ob c s).2.2.2.1
@[simp] theorem fs_om (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.om = s.om :=
  (keep_follow ob c s).2.2.2.2.1
@[simp] theorem fs_bclk (ob : Obs) (c : ℕ) (s : St) : (followStep N D d arr ob c s).1.bclk = s.bclk :=
  (keep_follow ob c s).2.2.2.2.2.1
@[simp] theorem mm_ph (ob : Obs) (s : St) : (mergeMove N D d arr ob s).1.ph = s.ph :=
  (keep_mergeMove ob s).1
@[simp] theorem mm_clk (ob : Obs) (s : St) : (mergeMove N D d arr ob s).1.clk = s.clk :=
  (keep_mergeMove ob s).2.1
@[simp] theorem mm_h2 (ob : Obs) (s : St) : (mergeMove N D d arr ob s).1.h2 = s.h2 :=
  (keep_mergeMove ob s).2.2.1
@[simp] theorem mm_gam (ob : Obs) (s : St) : (mergeMove N D d arr ob s).1.gam = s.gam :=
  (keep_mergeMove ob s).2.2.2.1
@[simp] theorem mm_om (ob : Obs) (s : St) : (mergeMove N D d arr ob s).1.om = s.om :=
  (keep_mergeMove ob s).2.2.2.2.1

/-- GROUP keeps `h2`, `γ`, `ω`, and `bclk` becomes the old one or the present round -/
theorem gs_keep (ob : Obs) (s : St) : (groupStep N D d arr ob s).1.h2 = s.h2 ∧
    (groupStep N D d arr ob s).1.gam = s.gam ∧ (groupStep N D d arr ob s).1.om = s.om ∧
    ((groupStep N D d arr ob s).1.bclk = s.bclk ∨ (groupStep N D d arr ob s).1.bclk = s.clk) := by
  unfold groupStep
  dsimp only
  split_ifs <;> simp

theorem gs_end (ob : Obs) (s : St) (h : s.clk + 1 = groupLen N) :
    (groupStep N D d arr ob s).1.ph = .build ∧ (groupStep N D d arr ob s).1.clk = 0 := by
  unfold groupStep
  dsimp only
  split_ifs <;> simp_all

theorem gs_mid (ob : Obs) (s : St) (h : s.clk + 1 ≠ groupLen N) :
    (groupStep N D d arr ob s).1.ph = s.ph ∧ (groupStep N D d arr ob s).1.clk = s.clk + 1 := by
  unfold groupStep
  dsimp only
  split_ifs <;> simp_all

theorem bs_keep (s : St) : (buildStep N D d arr s).1.h2 = s.h2 ∧ (buildStep N D d arr s).1.gam = s.gam ∧
    (buildStep N D d arr s).1.om = s.om ∧ (buildStep N D d arr s).1.bclk = s.bclk := by
  unfold buildStep adv
  dsimp only
  split_ifs <;> simp

theorem bs_end (s : St) (h : s.clk = s.bclk) : (buildStep N D d arr s).1.ph = .merge ∧
    (buildStep N D d arr s).1.clk = 0 ∧ (buildStep N D d arr s).1.won = false := by
  unfold buildStep adv
  dsimp only
  split_ifs <;> simp_all

theorem bs_mid (s : St) (h : s.clk ≠ s.bclk) : (buildStep N D d arr s).1.ph = s.ph ∧
    (buildStep N D d arr s).1.clk = s.clk + 1 := by
  unfold buildStep adv
  dsimp only
  split_ifs <;> simp_all

theorem ms_keep (ob : Obs) (s : St) : (mergeStep N D d arr ob s).1.h2 = s.h2 ∧
    (mergeStep N D d arr ob s).1.gam = s.gam ∧ (mergeStep N D d arr ob s).1.om = s.om := by
  unfold mergeStep
  dsimp only
  split_ifs <;> simp

theorem ms_end (ob : Obs) (s : St) (h : mergeEnds N ob s) :
    (mergeStep N D d arr ob s).1.ph = (if s.h2 = true then .learn else .idle) := by
  unfold mergeStep
  dsimp only
  rw [ite_eq_left h]

theorem ms_mid (ob : Obs) (s : St) (h : ¬ mergeEnds N ob s) :
    (mergeStep N D d arr ob s).1.ph = s.ph ∧ (mergeStep N D d arr ob s).1.clk = s.clk + 1 ∧
    (mergeStep N D d arr ob s).1.won = (mergeMove N D d arr ob s).1.won := by
  unfold mergeStep
  dsimp only
  rw [ite_eq_right h]
  exact ⟨mm_ph ob s, rfl, rfl⟩

theorem ws_keep (ob : Obs) (s : St) : (waitStep N ob s).h2 = s.h2 ∧
    ((waitStep N ob s).ph = s.ph ∨ (waitStep N ob s).ph = .check ∨ (waitStep N ob s).ph = .idle) := by
  unfold waitStep
  split_ifs <;> simp

theorem cs_keep (ob : Obs) (s : St) : (checkStep ob s).h2 = s.h2 ∧
    ((checkStep ob s).ph = .done ∨ (checkStep ob s).ph = .idle) := by
  unfold checkStep
  split_ifs <;> simp

end rule

/-! ## B. The clock of a block up to LEARN -/

section numbers
variable (N : ℕ)

theorem groupLen_pos : 0 < groupLen N := by
  unfold groupLen
  refine Nat.mul_pos ?_ ?_
  · unfold steps; omega
  · unfold stepLen tX; omega

theorem verdict_lt_sync : verdictAt N < syncAt N := by
  unfold syncAt goAt finalAt; omega

theorem go_le_sync : goAt N + tX N ≤ syncAt N + shift N := by
  unfold syncAt; omega

theorem halfLen_eq : halfLen N = 2 * groupLen N + syncAt N + shift N + 2 := by
  unfold halfLen mergeLen; omega

theorem blockLen_eq : blockLen N = 2 * halfLen N + 3 * learnWin N + 3 := rfl

theorem learnWin_pos : 0 < learnWin N := by
  unfold learnWin tX; omega

end numbers

/-- what an agent of a block can be up to its state Learning: `γ = g`, `ω = o`, and `c` rounds of the
block are over -/
def J (N g o c : ℕ) (s : St) : Prop := s.gam = g ∧ s.om = o ∧
  ((s.h2 = false ∧ (s.ph = .group ∨ s.ph = .build ∨ s.ph = .merge ∨ s.ph = .idle)) ∨
   (s.h2 = true ∧ s.ph = .group ∧ s.clk < groupLen N ∧ s.bclk < groupLen N ∧ c = halfLen N + s.clk) ∨
   (s.h2 = true ∧ s.ph = .build ∧ s.clk ≤ s.bclk ∧ s.bclk < groupLen N ∧
      c = halfLen N + groupLen N + s.clk) ∨
   (s.h2 = true ∧ s.ph = .merge ∧ s.clk ≤ syncAt N + shift N ∧ (s.won = true → s.clk ≤ syncAt N) ∧
      c ≤ halfLen N + 2 * groupLen N + s.clk) ∨
   (s.h2 = true ∧ s.ph = .learn ∧ c + 1 ≤ 2 * halfLen N))

/-- what an agent of a block can be after its state Learning -/
def L (s : St) : Prop := s.ph = .halt ∨
  (s.h2 = true ∧ (s.ph = .opt ∨ s.ph = .pess ∨ s.ph = .check ∨ s.ph = .idle ∨ s.ph = .done))

section steps
variable {N D d l : ℕ} {arr : Fin D → Fin D} {ob : Obs} {s : St}

theorem act_eq (hf : ¬ s.final) (ha : s.age < lastAge N l) : act N l D d arr ob s =
    ({ (Design.step N D d arr l ob s).1 with age := s.age + 1 }, (Design.step N D d arr l ob s).2) := by
  unfold act; rw [ite_eq_right hf, ite_eq_right (by omega)]

theorem act_halt (hf : ¬ s.final) (ha : lastAge N l ≤ s.age) : (act N l D d arr ob s).1.ph = .halt := by
  unfold act; rw [ite_eq_right hf, ite_eq_left ha]

theorem step_group (h : s.ph = .group) : Design.step N D d arr l ob s = groupStep N D d arr ob s := by
  unfold Design.step; rw [h]
theorem step_build (h : s.ph = .build) : Design.step N D d arr l ob s = buildStep N D d arr s := by
  unfold Design.step; rw [h]
theorem step_merge (h : s.ph = .merge) : Design.step N D d arr l ob s = mergeStep N D d arr ob s := by
  unfold Design.step; rw [h]
theorem step_idle (h : s.ph = .idle) : Design.step N D d arr l ob s = (idleStep N l s, .stay) := by
  unfold Design.step; rw [h]
theorem step_learn (h : s.ph = .learn) : Design.step N D d arr l ob s = (learnStep N l ob s, .stay) := by
  unfold Design.step; rw [h]
theorem step_opt (h : s.ph = .opt) : Design.step N D d arr l ob s = (waitStep N ob s, .stay) := by
  unfold Design.step; rw [h]
theorem step_pess (h : s.ph = .pess) : Design.step N D d arr l ob s = (waitStep N ob s, .stay) := by
  unfold Design.step; rw [h]
theorem step_check (h : s.ph = .check) : Design.step N D d arr l ob s = (checkStep ob s, .stay) := by
  unfold Design.step; rw [h]

theorem J_notFinal {g o c : ℕ} (hJ : J N g o c s) : ¬ s.final := by
  obtain ⟨-, -, h⟩ := hJ
  unfold St.final
  rcases h with ⟨-, h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide

theorem idle_mid (hb : bclock N s = c) (hc : c + 1 < blockLen N)
    (hh : ¬ (s.h2 = false ∧ c + 1 = halfLen N)) : idleStep N l s = { s with clk := s.clk + 1 } := by
  unfold idleStep
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; exact hh ⟨h1, by omega⟩), ite_eq_right (by omega)]

/-- **One round before LEARN ends**: `J` goes on, or the agent is past state Learning -/
theorem J_step {g o c : ℕ} (hJ : J N g o c s) (hb : bclock N s = c) (hc : c + 1 < blockLen N) :
    J N g o (c + 1) (act N l D d arr ob s).1 ∨ L (act N l D d arr ob s).1 := by
  have hf := J_notFinal hJ
  by_cases ha : lastAge N l ≤ s.age
  · exact Or.inr (Or.inl (act_halt hf ha))
  rw [act_eq hf (by omega)]
  suffices H : J N g o (c + 1) (Design.step N D d arr l ob s).1 ∨ L (Design.step N D d arr l ob s).1 from H
  have e1 := halfLen_eq N
  have e2 := groupLen_pos N
  have e3 := verdict_lt_sync N
  have e4 := go_le_sync N
  obtain ⟨hg, ho, h⟩ := hJ
  rcases h with ⟨h2, hp | hp | hp | hp⟩ | ⟨h2, hp, h3, h4, h5⟩ | ⟨h2, hp, h3, h4, h5⟩ |
    ⟨h2, hp, h3, h4, h5⟩ | ⟨h2, hp, h3⟩
  · -- first half, GROUP
    rw [step_group hp]
    obtain ⟨k1, k2, k3, -⟩ := @gs_keep N D d arr ob s
    by_cases hce : s.clk + 1 = groupLen N
    · exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inl ⟨k1.trans h2, Or.inr (Or.inl (@gs_end N D d arr ob s hce).1)⟩⟩
    · exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inl ⟨k1.trans h2, Or.inl ((@gs_mid N D d arr ob s hce).1.trans hp)⟩⟩
  · -- first half, Build-up
    rw [step_build hp]
    obtain ⟨k1, k2, k3, -⟩ := @bs_keep N D d arr s
    by_cases hce : s.clk = s.bclk
    · exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inl ⟨k1.trans h2, Or.inr (Or.inr (Or.inl (@bs_end N D d arr s hce).1))⟩⟩
    · exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inl ⟨k1.trans h2, Or.inr (Or.inl ((@bs_mid N D d arr s hce).1.trans hp))⟩⟩
  · -- first half, MERGE
    rw [step_merge hp]
    obtain ⟨k1, k2, k3⟩ := @ms_keep N D d arr ob s
    by_cases hme : mergeEnds N ob s
    · have p := @ms_end N D d arr ob s hme
      rw [h2] at p
      simp only [Bool.false_eq_true, ↓reduceIte] at p
      exact Or.inl ⟨k2.trans hg, k3.trans ho, Or.inl ⟨k1.trans h2, Or.inr (Or.inr (Or.inr p))⟩⟩
    · exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inl ⟨k1.trans h2, Or.inr (Or.inr (Or.inl ((@ms_mid N D d arr ob s hme).1.trans hp)))⟩⟩
  · -- first half, the wait
    rw [step_idle hp]
    by_cases hh : c + 1 = halfLen N
    · have hi : idleStep N l s = startGroup true s := by
        unfold idleStep; rw [ite_eq_left ⟨h2, by omega⟩]
      rw [hi]
      exact Or.inl ⟨hg, ho, Or.inr (Or.inl ⟨rfl, rfl, e2, e2, by show c + 1 = halfLen N + 0; omega⟩)⟩
    · rw [idle_mid hb hc (fun h => hh h.2)]
      exact Or.inl ⟨hg, ho, Or.inl ⟨h2, Or.inr (Or.inr (Or.inr hp))⟩⟩
  · -- second half, GROUP
    rw [step_group hp]
    obtain ⟨k1, k2, k3, k4⟩ := @gs_keep N D d arr ob s
    have k5 : (groupStep N D d arr ob s).1.bclk < groupLen N := by rcases k4 with k4 | k4 <;> omega
    by_cases hce : s.clk + 1 = groupLen N
    · obtain ⟨p1, p2⟩ := @gs_end N D d arr ob s hce
      exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inr (Or.inr (Or.inl ⟨k1.trans h2, p1, by omega, k5, by omega⟩))⟩
    · obtain ⟨p1, p2⟩ := @gs_mid N D d arr ob s hce
      exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inr (Or.inl ⟨k1.trans h2, p1.trans hp, by omega, k5, by omega⟩)⟩
  · -- second half, Build-up
    rw [step_build hp]
    obtain ⟨k1, k2, k3, k4⟩ := @bs_keep N D d arr s
    by_cases hce : s.clk = s.bclk
    · obtain ⟨p1, p2, p3⟩ := @bs_end N D d arr s hce
      exact Or.inl ⟨k2.trans hg, k3.trans ho, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k1.trans h2, p1, by omega, fun hw => by rw [p3] at hw; exact absurd hw (by decide), by omega⟩)))⟩
    · obtain ⟨p1, p2⟩ := @bs_mid N D d arr s hce
      exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inr (Or.inr (Or.inl ⟨k1.trans h2, p1.trans hp, by omega, by omega, by omega⟩))⟩
  · -- second half, MERGE
    rw [step_merge hp]
    obtain ⟨k1, k2, k3⟩ := @ms_keep N D d arr ob s
    by_cases hme : mergeEnds N ob s
    · have p := @ms_end N D d arr ob s hme
      rw [h2] at p
      simp only [↓reduceIte] at p
      exact Or.inl ⟨k2.trans hg, k3.trans ho,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨k1.trans h2, p, by omega⟩)))⟩
    · obtain ⟨p1, p2, p3⟩ := @ms_mid N D d arr ob s hme
      have hlt : s.clk + 1 ≤ syncAt N + shift N ∧
          ((mergeStep N D d arr ob s).1.won = true → s.clk + 1 ≤ syncAt N) := by
        by_cases hw : s.won = true
        · have hne : s.clk ≠ syncAt N := fun h => hme (by unfold mergeEnds; rw [ite_eq_left hw]; exact h)
          have := h4 hw
          exact ⟨by omega, fun _ => by omega⟩
        · have hne : s.clk ≠ syncAt N + shift N := fun h => hme (by
            unfold mergeEnds; rw [ite_eq_right hw]; exact ⟨by omega, Or.inr h⟩)
          refine ⟨by omega, fun hw' => ?_⟩
          by_cases hv : s.clk = verdictAt N
          · omega
          · rw [p3, @won_mergeMove N D d arr ob s hv] at hw'
            exact absurd hw' hw
      exact Or.inl ⟨k2.trans hg, k3.trans ho, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k1.trans h2, p1.trans hp, by omega, fun hw => by have := hlt.2 hw; omega, by omega⟩)))⟩
  · -- second half, state Learning
    rw [step_learn hp]
    refine Or.inr (Or.inr ⟨h2, ?_⟩)
    dsimp only [learnStep]
    split_ifs <;> simp

/-- **After state Learning** the agent stays past it until the end of the block -/
theorem L_step {c : ℕ} (hL : L s) (hb : ¬ s.final → bclock N s = c) (hc : c + 1 < blockLen N) :
    L (act N l D d arr ob s).1 := by
  by_cases hf : s.final
  · rw [act_final hf]; exact hL
  by_cases ha : lastAge N l ≤ s.age
  · exact Or.inl (act_halt hf ha)
  rw [act_eq hf (by omega)]
  suffices H : L (Design.step N D d arr l ob s).1 from H
  have hb := hb hf
  rcases hL with hp | ⟨h2, hp | hp | hp | hp | hp⟩
  · exact absurd (Or.inr hp) hf
  · rw [step_opt hp]
    obtain ⟨k1, k2⟩ := @ws_keep N ob s
    rw [hp] at k2
    exact Or.inr ⟨k1.trans h2, by rcases k2 with k | k | k <;> simp [k]⟩
  · rw [step_pess hp]
    obtain ⟨k1, k2⟩ := @ws_keep N ob s
    rw [hp] at k2
    exact Or.inr ⟨k1.trans h2, by rcases k2 with k | k | k <;> simp [k]⟩
  · rw [step_check hp]
    obtain ⟨k1, k2⟩ := cs_keep ob s
    exact Or.inr ⟨k1.trans h2, by rcases k2 with k | k <;> simp [k]⟩
  · rw [step_idle hp, idle_mid hb hc (fun h => by rw [h2] at h; exact absurd h.1 (by decide))]
    exact Or.inr ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl hp)))⟩
  · exact absurd (Or.inl hp) hf

theorem age_step (hf : ¬ s.final) (hf' : ¬ (act N l D d arr ob s).1.final) :
    (act N l D d arr ob s).1.age = s.age + 1 := by
  rcases act_age hf with h1 | ⟨h1, -⟩
  · exact absurd h1 hf'
  · exact h1

theorem step_wake (h : s.ph = .wake) (hc : s.clk < walkLen N) :
    (Design.step N D d arr l ob s).1 = { s with clk := s.clk + 1 } := by
  unfold Design.step; rw [h]; dsimp only; rw [ite_eq_left hc]

theorem J_learn {g o c : ℕ} (hJ : J N g o c s) (hp : s.ph = .learn) :
    s.gam = g ∧ s.om = o ∧ s.h2 = true ∧ c + 1 ≤ 2 * halfLen N := by
  obtain ⟨hg, ho, h⟩ := hJ
  rcases h with ⟨-, h | h | h | h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h2, -, h3⟩ <;>
    first | exact ⟨hg, ho, h2, h3⟩ | (rw [hp] at h; cases h)

theorem L_not_learn (hL : L s) : s.ph ≠ .learn := by
  rcases hL with h | ⟨-, h | h | h | h | h⟩ <;> rw [h] <;> decide

end steps

theorem lastAge_gt (N l : ℕ) : walkLen N < lastAge N l := by unfold lastAge tX; omega

/-! ## C. One good agent in a run -/

section run
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- **One active round of a good agent**: its new state and node are given by the rule -/
theorem next (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {u : ℕ} (hu : i ∈ e.sched u) :
    S e (u + 1) i = (Design.act N (lab h i) w.D (w.G.degree (agentPosition e u i))
      ((PortGraph.mask w.G).rev (agentPosition e u i))
      (Design.obs N (lab h i) (others e u i) (S e u i)) (S e u i)).1 ∧
    agentPosition e (u + 1) i = RetraceWalk.actMove w.G (agentPosition e u i)
      (Design.act N (lab h i) w.D (w.G.degree (agentPosition e u i))
      ((PortGraph.mask w.G).rev (agentPosition e u i))
      (Design.obs N (lab h i) (others e u i) (S e u i)) (S e u i)).2 := by
  have hF := T.notMem hi
  obtain ⟨p1, p2⟩ := step_awake (T.run.follows u i hF) hu
  have hl := T.run.label_true u hF
  have hd : decision e u i = Design.act N (lab h i) w.D (w.G.degree (agentPosition e u i))
      ((PortGraph.mask w.G).rev (agentPosition e u i))
      (Design.obs N (lab h i) (others e u i) (S e u i)) (S e u i) := by
    unfold decision; rw [hl]; rfl
  refine ⟨?_, ?_⟩
  · show (shown e (u + 1) i).2 = _
    rw [p2, ← hd]
  · rw [p1, hd]

/-- an agent that is not in phase `wake` is active -/
theorem awake_of_ph (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {u : ℕ}
    (hS : (S e u i).ph ≠ .wake) : i ∈ e.sched u := by
  by_contra hd
  apply hS
  have := (T.run.dormant_facts (T.notMem hi) hd).2
  show (shown e u i).2.ph = _
  rw [this]; rfl

theorem wake_facts {i : Ag N k} {u : ℕ} (hu : i ∈ e.sched u) :
    i ∈ e.sched (wakeAt e i) ∧ wakeAt e i ≤ u ∧ ∀ s < wakeAt e i, i ∉ e.sched s := by
  have hne : ({t | i ∈ e.sched t} : Set ℕ).Nonempty := ⟨u, hu⟩
  refine ⟨by unfold wakeAt; exact Nat.sInf_mem hne, by unfold wakeAt; exact Nat.sInf_le hu,
    fun s hs hsi => ?_⟩
  have := Nat.sInf_le (show s ∈ {t | i ∈ e.sched t} from hsi)
  unfold wakeAt at hs; omega

theorem S_wake (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i)
    (hd : ∀ s < wakeAt e i, i ∉ e.sched s) : S e (wakeAt e i) i = St.init := by
  have hc : e.conf (wakeAt e i) i = e.conf 0 i :=
    dormant_conf (fun s _ => T.run.follows s i (T.notMem hi)) hd
  have h0 := (T.run.start_facts i).2
  have : shown e (wakeAt e i) i = shown e 0 i := by unfold shown reportedLabel; rw [hc]
  show (shown e (wakeAt e i) i).2 = _
  rw [this, h0]

/-- **The age counts the rounds since the wake-up**, and the first `X_N` rounds are phase `wake` -/
theorem age_run (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {u0 : ℕ} (hu : i ∈ e.sched u0) :
    ∀ d, ¬ (S e (wakeAt e i + d) i).final → (S e (wakeAt e i + d) i).age = d ∧
      (d < tX N → (S e (wakeAt e i + d) i).ph = .wake ∧ (S e (wakeAt e i + d) i).clk = d) := by
  obtain ⟨hw, -, hd⟩ := wake_facts hu
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero, S_wake T hi hd]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    intro hfin
    have hs : i ∈ e.sched (wakeAt e i + d) := T.run.awake_mono (Nat.le_add_right _ _) hw
    rw [← Nat.add_assoc, (next T hi hs).1] at hfin ⊢
    by_cases hf0 : (S e (wakeAt e i + d) i).final
    · rw [act_final hf0] at hfin; exact absurd hf0 hfin
    · obtain ⟨ha, hw'⟩ := ih hf0
      refine ⟨by rw [age_step hf0 hfin, ha], fun hlt => ?_⟩
      have htx : tX N = walkLen N + 1 := rfl
      obtain ⟨hp, hc⟩ := hw' (by omega)
      have hlast := lastAge_gt N (lab h i)
      rw [act_eq hf0 (by omega), step_wake hp (by omega)]
      exact ⟨hp, congrArg (· + 1) hc⟩

theorem blockLen_pos (N : ℕ) : 0 < blockLen N := by rw [blockLen_eq]; omega

/-- **The clock of a block**: inside block `b` the agent counts the rounds of the block -/
theorem clock (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b) {u : ℕ}
    (h1 : blockStart e i b ≤ u) (h2 : u ≤ blockEnd e i b) (hf : ¬ (S e u i).final) :
    bclock N (S e u i) = u - blockStart e i b ∧ blk N (S e u i) = b ∧
      (S e u i).age < lastAge N (lab h i) := by
  obtain ⟨hb3, hg, -, -⟩ := hst i hi
  have hs0 := awake_of_ph T hi (u := blockStart e i b) (by rw [hg]; decide)
  obtain ⟨-, hle, -⟩ := wake_facts hs0
  have hx : wakeAt e i + (u - wakeAt e i) = u := Nat.add_sub_of_le (hle.trans h1)
  have hA := age_run T hi hs0 (u - wakeAt e i)
  rw [hx] at hA
  have ha := (hA hf).1
  have hBL := blockLen_pos N
  have hc : u - blockStart e i b < blockLen N := by unfold blockEnd at h2; omega
  have hq : (S e u i).age - tX N = (u - blockStart e i b) + b * blockLen N := by
    rw [ha]; unfold blockStart at h1 ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold bclock; rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · unfold blk; rw [hq, Nat.add_mul_div_right _ _ hBL, Nat.div_eq_of_lt hc, Nat.zero_add]
  · have hm := Nat.mul_le_mul_right (blockLen N) (show b + 1 ≤ 3 * codeLen (lab h i) by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    unfold lastAge
    rw [ha]; unfold blockEnd blockStart at h2; omega

/-- **Up to state Learning** the agent satisfies `J`, and after it `L` -/
theorem before_learn (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b) :
    ∀ d, blockStart e i b + d ≤ blockEnd e i b →
    J N (S e (blockStart e i b) i).gam (S e (blockStart e i b) i).om d (S e (blockStart e i b + d) i) ∨
      L (S e (blockStart e i b + d) i) := by
  obtain ⟨-, hg, -, hh⟩ := hst i hi
  have hs0 := awake_of_ph T hi (u := blockStart e i b) (by rw [hg]; decide)
  intro d
  induction d with
  | zero => intro _; exact Or.inl ⟨rfl, rfl, Or.inl ⟨hh, Or.inl hg⟩⟩
  | succ d ih =>
    intro hd
    have hs : i ∈ e.sched (blockStart e i b + d) := T.run.awake_mono (Nat.le_add_right _ _) hs0
    have hBL : d + 1 < blockLen N := by unfold blockEnd at hd; omega
    rw [← Nat.add_assoc, (next T hi hs).1]
    have hcl := fun hf => (clock T hi hst (Nat.le_add_right _ d) (by omega) hf).1.trans
      (Nat.add_sub_cancel_left _ _)
    rcases ih (by omega) with hJ | hL
    · exact J_step hJ (hcl (J_notFinal hJ)) hBL
    · exact Or.inr (L_step hL hcl hBL)

/-- **State Learning**: where it lies in the block, and the registers it reads -/
theorem at_learn (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {t : ℕ} (hL : Learns e b t i) :
    blockStart e i b ≤ t ∧ t + 2 + 3 * learnWin N ≤ blockEnd e i b ∧
      (S e t i).gam = (S e (blockStart e i b) i).gam ∧ (S e t i).om = (S e (blockStart e i b) i).om ∧
      (S e t i).h2 = true := by
  obtain ⟨-, hg, -, -⟩ := hst i hi
  have hs0 := awake_of_ph T hi (u := blockStart e i b) (by rw [hg]; decide)
  obtain ⟨-, hle, hd⟩ := wake_facts hs0
  have ht : wakeAt e i ≤ t := by
    by_contra hlt
    exact hd t (by omega) (awake_of_ph T hi (by rw [hL.1]; decide))
  have hfin : ¬ (S e t i).final := by unfold St.final; rw [hL.1]; decide
  have hA := age_run T hi hs0 (t - wakeAt e i)
  rw [Nat.add_sub_of_le ht] at hA
  obtain ⟨ha, hwk⟩ := hA hfin
  have htx : tX N ≤ t - wakeAt e i := by
    by_contra hlt
    have := (hwk (by omega)).1
    rw [hL.1] at this; cases this
  have hb := hL.2
  unfold blk at hb
  rw [ha] at hb
  have hdm := Nat.div_add_mod (t - wakeAt e i - tX N) (blockLen N)
  have hml := Nat.mod_lt (t - wakeAt e i - tX N) (blockLen_pos N)
  rw [hb, Nat.mul_comm] at hdm
  have h1 : blockStart e i b ≤ t := by unfold blockStart; omega
  have h2 : t ≤ blockEnd e i b := by unfold blockEnd blockStart; omega
  have hx : blockStart e i b + (t - blockStart e i b) = t := Nat.add_sub_of_le h1
  have hJL := before_learn T hi hst (t - blockStart e i b) (by omega)
  rw [hx] at hJL
  rcases hJL with hJ | hL'
  · obtain ⟨j1, j2, j3, j4⟩ := J_learn hJ hL.1
    have e1 := blockLen_eq N
    refine ⟨h1, ?_, j1, j2, j3⟩
    unfold blockEnd; omega
  · exact absurd hL.1 (L_not_learn hL')

end run

/-! ## D. States Optimist and Pessimist -/

/-- the length of the last run of `true` before round `r` -/
def runSeq (O : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if O r = true then runSeq O r + 1 else 0

/-- `hitSeq M O r`: the counter `run` reached `M` before round `r` -/
def hitSeq (M : ℕ) (O : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | r + 1 => hitSeq M O r || decide (M ≤ runSeq O (r + 1))

theorem runSeq_spec (O : ℕ → Bool) : ∀ r m, m ≤ runSeq O r ↔
    m ≤ r ∧ ∀ j, r - m ≤ j → j < r → O j = true := by
  intro r
  induction r with
  | zero => intro m; exact ⟨fun h => ⟨h, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩
  | succ r ih =>
    intro m
    unfold runSeq
    by_cases ho : O r = true
    · rw [ite_eq_left ho]
      rcases m with _ | m
      · exact ⟨fun _ => ⟨Nat.zero_le _, fun j h1 h2 => by omega⟩, fun _ => Nat.zero_le _⟩
      · rw [Nat.succ_le_succ_iff, ih m]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_or_ge j r with hj | hj
          · exact h2 j (by omega) hj
          · rwa [show j = r by omega]
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, fun j hj1 hj2 => h2 j (by omega) (by omega)⟩
    · rw [ite_eq_right ho]
      constructor
      · intro hm; exact ⟨by omega, fun j h1 h2 => by omega⟩
      · rintro ⟨h1, h2⟩
        by_contra hm
        exact ho (h2 r (by omega) (by omega))

/-- **A run of `M` rounds** is counted iff `M` rounds in a row have `true` -/
theorem hitSeq_spec (M : ℕ) (hM : 0 < M) (O : ℕ → Bool) : ∀ r, hitSeq M O r = true ↔
    ∃ a, a + M ≤ r ∧ ∀ q < M, O (a + q) = true := by
  intro r
  induction r with
  | zero => exact ⟨fun h => by simp [hitSeq] at h, fun ⟨a, ha, _⟩ => by omega⟩
  | succ r ih =>
    simp only [hitSeq, Bool.or_eq_true, decide_eq_true_eq, runSeq_spec O (r + 1) M, ih]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨h1, h2⟩)
      · exact ⟨a, by omega, h⟩
      · exact ⟨r + 1 - M, by omega, fun q hq => h2 _ (by omega) (by omega)⟩
    · rintro ⟨a, ha, h⟩
      by_cases hr : a + M ≤ r
      · exact Or.inl ⟨a, hr, h⟩
      · refine Or.inr ⟨by omega, fun j hj1 hj2 => ?_⟩
        have := h (j - a) (by omega)
        rwa [show a + (j - a) = j by omega] at this

section waits
variable {N l D d : ℕ} {arr : Fin D → Fin D} {ob : Obs} {s : St}

theorem wait_mid (hc : s.clk + 1 ≠ 3 * learnWin N) :
    waitStep N ob s =
      { s with
        run := (if ob.optimist = true then s.run + 1 else 0)
        hit := (decide (s.ph = .opt) || s.hit ||
          decide (2 * learnWin N ≤ (if ob.optimist = true then s.run + 1 else 0)))
        clk := s.clk + 1 } := by
  unfold waitStep; dsimp only; rw [ite_eq_right hc]

theorem wait_end (hc : s.clk + 1 = 3 * learnWin N) : ∃ H : Bool, ∃ R : ℕ,
    R = (if ob.optimist = true then s.run + 1 else 0) ∧
    (H = true ↔ (s.ph = .opt ∨ s.hit = true) ∨ 2 * learnWin N ≤ R) ∧
    (waitStep N ob s).rho = !H ∧ (waitStep N ob s).om = (if H = true then s.om + 1 else s.om) ∧
    (waitStep N ob s).ph = (if blk N s % 3 = 2 then .check else .idle) ∧
    (waitStep N ob s).gam = s.gam ∧ (waitStep N ob s).h2 = s.h2 := by
  refine ⟨decide (s.ph = .opt) || s.hit ||
      decide (2 * learnWin N ≤ (if ob.optimist = true then s.run + 1 else 0)),
    (if ob.optimist = true then s.run + 1 else 0), rfl,
    by simp only [Bool.or_eq_true, decide_eq_true_eq], ?_⟩
  unfold waitStep; dsimp only; rw [ite_eq_left hc]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem step_wait (h : s.ph = .opt ∨ s.ph = .pess) :
    Design.step N D d arr l ob s = (waitStep N ob s, .stay) := by
  rcases h with h | h
  · exact step_opt h
  · exact step_pess h

theorem act_stay
    (h : s.ph = .learn ∨ s.ph = .opt ∨ s.ph = .pess ∨ s.ph = .check ∨ s.ph = .idle ∨ s.ph = .done) :
    (act N l D d arr ob s).2 = .stay := by
  unfold act
  split_ifs with h1 h2
  · rfl
  · rfl
  · rcases h with h | h | h | h | h | h
    · rw [step_learn h]
    · rw [step_opt h]
    · rw [step_pess h]
    · rw [step_check h]
    · rw [step_idle h]
    · exact absurd (Or.inl h) h1

end waits

section run2
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- whether some other agent of the node is an optimist, in round `t + 1 + j` -/
noncomputable def optSeq (e : Run N k w) (i : Ag N k) (l t : ℕ) : ℕ → Bool := fun j =>
  (Design.obs N l (others e (t + 1 + j) i) (S e (t + 1 + j) i)).optimist

theorem post_step (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {u : ℕ} (h1 : blockStart e i b ≤ u) (h2 : u + 1 ≤ blockEnd e i b) (hf : ¬ (S e u i).final)
    (hph : (S e u i).ph ≠ .wake) :
    S e (u + 1) i = { (Design.step N w.D (w.G.degree (agentPosition e u i))
      ((PortGraph.mask w.G).rev (agentPosition e u i)) (lab h i)
      (Design.obs N (lab h i) (others e u i) (S e u i)) (S e u i)).1 with age := (S e u i).age + 1 } := by
  rw [(next T hi (awake_of_ph T hi hph)).1, act_eq hf (clock T hi hst h1 (by omega) hf).2.2]

theorem pos_stay (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {u : ℕ}
    (hs : (S e u i).ph = .learn ∨ (S e u i).ph = .opt ∨ (S e u i).ph = .pess ∨ (S e u i).ph = .check ∨
      (S e u i).ph = .idle ∨ (S e u i).ph = .done) :
    agentPosition e (u + 1) i = agentPosition e u i := by
  have hne : (S e u i).ph ≠ .wake := by
    rcases hs with h | h | h | h | h | h <;> rw [h] <;> decide
  rw [(next T hi (awake_of_ph T hi hne)).2, act_stay hs]; rfl

/-- **State Learning** (p. 28): the round after it -/
theorem learn_next (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {t : ℕ} (hL : Learns e b t i) :
    (Doubt (lab h i) b (S e t i).om
      (max (S e t i).gam ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1))
      ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1) → (S e (t + 1) i).ph = .opt) ∧
    (¬ Doubt (lab h i) b (S e t i).om
      (max (S e t i).gam ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1))
      ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1) → (S e (t + 1) i).ph = .pess) ∧
    (S e (t + 1) i).gam =
      max (S e t i).gam ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1) ∧
    (S e (t + 1) i).om = (S e t i).om ∧ (S e (t + 1) i).h2 = (S e t i).h2 ∧ (S e (t + 1) i).clk = 0 ∧
    (S e (t + 1) i).run = 0 ∧ (S e (t + 1) i).hit = false ∧
    agentPosition e (t + 1) i = agentPosition e t i := by
  obtain ⟨h1, h2, -, -, -⟩ := at_learn T hi hst hL
  have hf : ¬ (S e t i).final := by unfold St.final; rw [hL.1]; decide
  have hne : (S e t i).ph ≠ .wake := by rw [hL.1]; decide
  have hb := (clock T hi hst h1 (by omega) hf).2.1
  have hpos := pos_stay T hi (Or.inl hL.1)
  rw [post_step T hi hst h1 (by omega) hf hne, step_learn hL.1]
  dsimp only [learnStep]
  rw [hb]
  exact ⟨fun hD => ite_eq_left hD, fun hD => ite_eq_right hD, rfl, rfl, rfl, rfl, rfl, rfl, hpos⟩

theorem learn_next_ph (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ}
    (hst : Starts e h b) {t : ℕ} (hL : Learns e b t i) :
    (S e (t + 1) i).ph = .opt ∨ (S e (t + 1) i).ph = .pess := by
  obtain ⟨d1, d2, -⟩ := learn_next T hi hst hL
  by_cases hD : Doubt (lab h i) b (S e t i).om
      (max (S e t i).gam ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1))
      ((Design.obs N (lab h i) (others e t i) (S e t i)).learners + 1)
  · exact Or.inl (d1 hD)
  · exact Or.inr (d2 hD)

/-- **States Optimist and Pessimist** (p. 28), round by round -/
theorem wait_phase (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {t : ℕ} (hL : Learns e b t i) : ∀ r < 3 * learnWin N,
    (S e (t + 1 + r) i).ph = (S e (t + 1) i).ph ∧ (S e (t + 1 + r) i).clk = r ∧
    (S e (t + 1 + r) i).gam = (S e (t + 1) i).gam ∧ (S e (t + 1 + r) i).om = (S e t i).om ∧
    (S e (t + 1 + r) i).h2 = true ∧ agentPosition e (t + 1 + r) i = agentPosition e t i ∧
    ((S e (t + 1) i).ph = .pess → (S e (t + 1 + r) i).run = runSeq (optSeq e i (lab h i) t) r ∧
      (S e (t + 1 + r) i).hit = hitSeq (2 * learnWin N) (optSeq e i (lab h i) t) r) := by
  obtain ⟨h1, h2, -, -, hh2⟩ := at_learn T hi hst hL
  obtain ⟨-, -, -, n3, n4, n5, n6, n7, n8⟩ := learn_next T hi hst hL
  have hpo := learn_next_ph T hi hst hL
  intro r
  induction r with
  | zero =>
    intro _
    rw [Nat.add_zero]
    exact ⟨rfl, n5, rfl, n3, n4.trans hh2, n8, fun _ => ⟨n6, n7⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := ih (by omega)
    have hp0 : (S e (t + 1 + r) i).ph = .opt ∨ (S e (t + 1 + r) i).ph = .pess := by rw [w1]; exact hpo
    have hf0 : ¬ (S e (t + 1 + r) i).final := by
      unfold St.final; rcases hp0 with h | h <;> rw [h] <;> decide
    have hne : (S e (t + 1 + r) i).ph ≠ .wake := by rcases hp0 with h | h <;> rw [h] <;> decide
    have hpos := pos_stay T hi (u := t + 1 + r) (by rcases hp0 with h | h <;> simp [h])
    rw [show t + 1 + (r + 1) = t + 1 + r + 1 by omega]
    rw [post_step T hi hst (by omega) (by omega) hf0 hne, step_wait hp0, wait_mid (by omega)]
    refine ⟨w1, by rw [w2], w3, w4, w5, hpos.trans w6, fun hp => ?_⟩
    obtain ⟨r1, r2⟩ := w7 hp
    refine ⟨by dsimp only; rw [r1]; rfl, ?_⟩
    dsimp only
    rw [w1, hp, r1, r2]
    rfl

/-- **The end of LEARN** (lines 15-20 of Algorithm 3) -/
theorem learn_end (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {t : ℕ} (hL : Learns e b t i) :
    (S e (t + 1 + 3 * learnWin N) i).ph = (if b % 3 = 2 then .check else .idle) ∧
    (S e (t + 1 + 3 * learnWin N) i).om =
      (S e t i).om + (if (S e (t + 1 + 3 * learnWin N) i).rho = true then 0 else 1) ∧
    (S e (t + 1 + 3 * learnWin N) i).gam = (S e (t + 1) i).gam ∧
    (S e (t + 1 + 3 * learnWin N) i).h2 = true ∧
    agentPosition e (t + 1 + 3 * learnWin N) i = agentPosition e t i ∧
    ((S e (t + 1) i).ph = .opt → (S e (t + 1 + 3 * learnWin N) i).rho = false) ∧
    ((S e (t + 1) i).ph = .pess → ((S e (t + 1 + 3 * learnWin N) i).rho = false ↔
      hitSeq (2 * learnWin N) (optSeq e i (lab h i) t) (3 * learnWin N) = true)) := by
  obtain ⟨h1, h2, -, -, -⟩ := at_learn T hi hst hL
  have hW := learnWin_pos N
  have hpo := learn_next_ph T hi hst hL
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wait_phase T hi hst hL (3 * learnWin N - 1) (by omega)
  have hp0 : (S e (t + 1 + (3 * learnWin N - 1)) i).ph = .opt ∨
      (S e (t + 1 + (3 * learnWin N - 1)) i).ph = .pess := by rw [w1]; exact hpo
  have hf0 : ¬ (S e (t + 1 + (3 * learnWin N - 1)) i).final := by
    unfold St.final; rcases hp0 with h | h <;> rw [h] <;> decide
  have hne : (S e (t + 1 + (3 * learnWin N - 1)) i).ph ≠ .wake := by
    rcases hp0 with h | h <;> rw [h] <;> decide
  have hblk := (clock T hi hst (u := t + 1 + (3 * learnWin N - 1)) (by omega) (by omega) hf0).2.1
  have hpos := pos_stay T hi (u := t + 1 + (3 * learnWin N - 1)) (by rcases hp0 with h | h <;> simp [h])
  obtain ⟨H, R, hR, hH, erho, eom, eph, egam, eh2⟩ := wait_end (N := N)
    (ob := Design.obs N (lab h i) (others e (t + 1 + (3 * learnWin N - 1)) i)
      (S e (t + 1 + (3 * learnWin N - 1)) i)) (s := S e (t + 1 + (3 * learnWin N - 1)) i)
    (by rw [w2]; omega)
  rw [show t + 1 + 3 * learnWin N = t + 1 + (3 * learnWin N - 1) + 1 by omega]
  rw [post_step T hi hst (by omega) (by omega) hf0 hne, step_wait hp0]
  dsimp only
  refine ⟨by rw [eph, hblk], by rw [eom, erho, w4]; cases H <;> simp, by rw [egam, w3],
    by rw [eh2, w5], hpos.trans w6, fun hopt => ?_, fun hpess => ?_⟩
  · rw [erho, hH.2 (Or.inl (Or.inl (w1.trans hopt)))]; rfl
  · obtain ⟨wr, wh⟩ := w7 hpess
    have hR' : R = runSeq (optSeq e i (lab h i) t) (3 * learnWin N - 1 + 1) := by rw [hR, wr]; rfl
    have key : ((!H) = false ↔ H = true) := by cases H <;> simp
    rw [w1.trans hpess] at hH
    rw [erho, key, hH, show 3 * learnWin N = 3 * learnWin N - 1 + 1 by omega]
    simp only [hitSeq, Bool.or_eq_true, decide_eq_true_eq, ← wh, ← hR']
    simp

/-- **From the end of LEARN to the end of the block** the agent waits (or has declared) -/
theorem tail (T : Design.Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} (hst : Starts e h b)
    {u1 : ℕ} (h1 : blockStart e i b ≤ u1)
    (hu : (S e u1 i).ph = .check ∨ (S e u1 i).ph = .idle ∨ (S e u1 i).ph = .done)
    (hh : (S e u1 i).h2 = true) : ∀ d, u1 + d ≤ blockEnd e i b →
    ((S e (u1 + d) i).ph = .check ∨ (S e (u1 + d) i).ph = .idle ∨ (S e (u1 + d) i).ph = .done) ∧
    (S e (u1 + d) i).h2 = true ∧ (S e (u1 + d) i).gam = (S e u1 i).gam ∧
    (S e (u1 + d) i).om = (S e u1 i).om ∧ (S e (u1 + d) i).rho = (S e u1 i).rho ∧
    agentPosition e (u1 + d) i = agentPosition e u1 i := by
  intro d
  induction d with
  | zero => intro _; exact ⟨hu, hh, rfl, rfl, rfl, rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ih (by omega)
    have hpos := pos_stay T hi (u := u1 + d) (by rcases p1 with h | h | h <;> simp [h])
    rw [← Nat.add_assoc, hpos]
    refine ?_
    by_cases hf : (S e (u1 + d) i).final
    · have hne : (S e (u1 + d) i).ph ≠ .wake := by rcases p1 with h | h | h <;> rw [h] <;> decide
      rw [(next T hi (awake_of_ph T hi hne)).1, act_final hf]
      exact ⟨p1, p2, p3, p4, p5, p6⟩
    · have hne : (S e (u1 + d) i).ph ≠ .wake := by rcases p1 with h | h | h <;> rw [h] <;> decide
      have hcl := (clock T hi hst (u := u1 + d) (by omega) (by omega) hf).1
      rw [post_step T hi hst (by omega) (by omega) hf hne]
      rcases p1 with hp | hp | hp
      · rw [step_check hp]
        obtain ⟨c1, c2⟩ := cs_keep (Design.obs N (lab h i) (others e (u1 + d) i) (S e (u1 + d) i))
          (S e (u1 + d) i)
        refine ⟨?_, c1.trans p2, p3, p4, p5, p6⟩
        rcases c2 with c | c
        · exact Or.inr (Or.inr c)
        · exact Or.inr (Or.inl c)
      · have hBL : u1 + d + 1 ≤ blockEnd e i b := by omega
        rw [step_idle hp, idle_mid (l := lab h i) hcl (by unfold blockEnd at hBL; omega)
          (fun hh' => by rw [p2] at hh'; exact absurd hh'.1 (by decide))]
        exact ⟨Or.inr (Or.inl hp), p2, p3, p4, p5, p6⟩
      · exact absurd (Or.inl hp) hf

/-- the agents in state Learning that the agent counts, itself included -/
theorem learners_eq {i : Ag N k} {l u : ℕ} (hph : (S e u i).ph = .learn) :
    (Design.obs N l (others e u i) (S e u i)).learners + 1 =
      cnt e u (agentPosition e u i) (fun y => y.2.ph = .learn) := by
  show num (others e u i) (fun x => x.ph = .learn) + 1 = _
  unfold num cnt
  rw [← cons_others]
  simp only [Multiset.filter_cons]
  split_ifs with hq
  · rw [Multiset.card_add, Multiset.card_singleton, Nat.add_comm 1]
  · exact absurd hph hq

/-- the vote of CHECK-GATHERING counts the agent itself -/
theorem sure_eq {i : Ag N k} {l u : ℕ} :
    (Design.obs N l (others e u i) (S e u i)).sure = decide (guessFaults (here e u (agentPosition e u i)).card <
      cnt e u (agentPosition e u i) (fun y => y.2.ph = .check ∧ y.2.om = 3)) := by
  show decide (guessFaults ((others e u i).card + 1) <
    num ((none, S e u i) ::ₘ others e u i) fun x => x.ph = .check ∧ x.om = 3) = _
  have key : num ((none, S e u i) ::ₘ others e u i) (fun x => x.ph = .check ∧ x.om = 3) =
      cnt e u (agentPosition e u i) (fun y => y.2.ph = .check ∧ y.2.om = 3) := by
    unfold num cnt
    rw [← cons_others]
    simp only [Multiset.filter_cons]
    split_ifs <;> simp_all
  rw [key, ← cons_others, Multiset.card_cons]

open Classical in
/-- an optimist among the others of the node -/
theorem opt_iff {i : Ag N k} {l u : ℕ} {v : Fin w.n} (hpos : agentPosition e u i = v)
    (hpi : (S e u i).ph ≠ .opt) :
    (Design.obs N l (others e u i) (S e u i)).optimist = true ↔
      ∃ j, agentPosition e u j = v ∧ (S e u j).ph = .opt := by
  show decide (∃ x ∈ others e u i, x.2.ph = .opt) = true ↔ _
  rw [decide_eq_true_iff]
  unfold others
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨a, ⟨-, ha⟩, rfl⟩, hx⟩
    exact ⟨a, ha.trans hpos, hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨shown e u a, ⟨a, ⟨fun hai => hpi (by subst hai; exact hx), ha.trans hpos.symm⟩, rfl⟩, hx⟩

end run2

/-! ## E. The two obligations -/

/-- **`LearnRule` holds** (LEARN, p. 28), for every run of `Team` -/
theorem learnRule : LearnRule := by
  intro N k f w h e F T b hst i hi t hL x z hx hz
  obtain ⟨h1, h2, hgam, hom, -⟩ := at_learn T hi hst hL
  have hW := learnWin_pos N
  rw [← learners_eq (l := lab h i) hL.1] at hx
  obtain ⟨d1, d2, n2, -, -, -, -, -, -⟩ := learn_next T hi hst hL
  rw [hom, hgam, ← hx, ← hz] at d1 d2
  rw [hgam, ← hx, ← hz] at n2
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := learn_end T hi hst hL
  have hph1 : (S e (t + 1 + 3 * learnWin N) i).ph = .check ∨ (S e (t + 1 + 3 * learnWin N) i).ph = .idle ∨
      (S e (t + 1 + 3 * learnWin N) i).ph = .done := by
    rw [E1]; split_ifs <;> simp
  obtain ⟨-, -, M3, M4, M5, M6⟩ := tail T hi hst (u1 := t + 1 + 3 * learnWin N) (by omega) hph1 E4
    (blockEnd e i b - (t + 1 + 3 * learnWin N)) (by omega)
  rw [show t + 1 + 3 * learnWin N + (blockEnd e i b - (t + 1 + 3 * learnWin N)) = blockEnd e i b by
    omega] at M3 M4 M5 M6
  have wait := wait_phase T hi hst hL
  refine ⟨h2, ?_, M6.trans E5, M3.trans (E3.trans n2), ?_, ?_, ?_⟩
  · intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rfl
    · by_cases hr1 : r = 3 * learnWin N + 1
      · subst hr1
        rw [show t + (3 * learnWin N + 1) = t + 1 + 3 * learnWin N by omega]
        exact E5
      · have := (wait (r - 1) (by omega)).2.2.2.2.2.1
        rwa [show t + 1 + (r - 1) = t + r by omega] at this
  · rw [M4, M5, E2, hom]
  · intro hD
    have hopt := d1 hD
    refine ⟨?_, fun r hr => ((wait r hr).1).trans hopt⟩
    unfold Design.Zero; rw [M5]; exact E6 hopt
  · intro hD
    have hpess := d2 hD
    refine ⟨fun r hr => ((wait r hr).1).trans hpess, ?_⟩
    have hO : ∀ m < 3 * learnWin N, (optSeq e i (lab h i) t m = true ↔
        ∃ j, agentPosition e (t + 1 + m) j = agentPosition e t i ∧ (S e (t + 1 + m) j).ph = .opt) := by
      intro m hm
      obtain ⟨o1, -, -, -, -, o6, -⟩ := wait m hm
      exact opt_iff o6 (by rw [o1, hpess]; decide)
    unfold Design.Zero
    rw [M5, E7 hpess, hitSeq_spec _ (by omega) _ (3 * learnWin N)]
    constructor
    · rintro ⟨a, ha, hq⟩
      refine ⟨a, by omega, fun r hr => ?_⟩
      have := (hO (a + r) (by omega)).1 (hq r hr)
      rwa [← Nat.add_assoc] at this
    · rintro ⟨a, ha, hq⟩
      refine ⟨a, by omega, fun q hq' => (hO (a + q) (by omega)).2 ?_⟩
      rw [← Nat.add_assoc]; exact hq q hq'

/-- **`CheckRule` holds** (CHECK-GATHERING, p. 28), for every run of `Team` -/
theorem checkRule : CheckRule := by
  intro N k f w h e F T b hst hb3 i hi t hL c hc
  obtain ⟨h1, h2, -, -, -⟩ := at_learn T hi hst hL
  obtain ⟨E1, -, -, E4, -, -, -⟩ := learn_end T hi hst hL
  rw [ite_eq_left hb3] at E1
  subst hc
  obtain ⟨-, -, -, M4, -, -⟩ := tail T hi hst (u1 := t + 1 + 3 * learnWin N) (by omega)
    (Or.inl E1) E4 (blockEnd e i b - (t + 1 + 3 * learnWin N)) (by omega)
  rw [show t + 1 + 3 * learnWin N + (blockEnd e i b - (t + 1 + 3 * learnWin N)) = blockEnd e i b by
    omega] at M4
  refine ⟨E1, M4.symm, ?_⟩
  have hf : ¬ (S e (t + 1 + 3 * learnWin N) i).final := by unfold St.final; rw [E1]; decide
  have hne : (S e (t + 1 + 3 * learnWin N) i).ph ≠ .wake := by rw [E1]; decide
  rw [post_step T hi hst (by omega) (by omega) hf hne, step_check E1]
  dsimp only [checkStep]
  rw [sure_eq]
  split_ifs with hq
  · simpa using hq
  · simpa using hq

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.LearnCheck
