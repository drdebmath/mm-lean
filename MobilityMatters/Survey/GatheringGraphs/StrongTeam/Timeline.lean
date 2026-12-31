module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

@[expose] public section

/-!
# The timeline of one good agent of our repaired version of Algorithm GATHER

Hub task #7154 (T1). The file proves the obligations `Lemma41`, `HalfClock` and `Registers` of
`StrongTeam/Design.lean`, exactly as they stand there, for all `N`, `k`, `f`, all graphs and all runs `Team`:
dormant agents, shared starts, Byzantine agents that show any label and any state. The algorithm is *our
repaired version of GATHER*, not the printed one. **Theorem 4.1 (p. 34) is not proved here**, and no row of
the survey is proved or booked. The other fields of `Obligations` are not used.

Source: B22 = [Bouchard2022Polynomial]: GROUP pp. 10-12, MERGE p. 21 (replaced in `Design.lean`), Algorithm 3
p. 27, Lemma 4.1 p. 29.

**Idea.** Whatever an agent reads off its node, its phase is a function of its clock, and the clocks have
fixed bounds. `TimelinePhase` is the invariant of one state in round `c` of block `b`; `timeline_step` shows
that every round keeps it, for every observation `Obs`. Hence no hypothesis on the other agents is needed.
The node is treated apart: every move of GROUP, Build-up and MERGE is a move of EXPLO, a move back or a stay
(`TimelineMove`), so the agent is always on the walk EXPLO from the node on which the phase began, at the
distance given by the length of its way back (`TimelineOn`).

## What later proofs can use

Rounds: `blockStart e i b + c`, and `halfStart e i b hf + r` for a half. `i` is a good agent and `Starts e h b`
holds, unless said otherwise.

* **Phase, clock, block, half:** `timeline_live` (round `c` up to CHECK-GATHERING), `timeline_block` (every
  round of the block, with the agents that declared), `timeline_locate` (from a round of any nonfaulty agent in
  the loop to `b` and `c`), `timeline_all` (from the wake-up on), `timeline_over` (after the loop).
* **One half at a glance:** `timeline_half` gives `TimelineHalf e i b hf κ ℓ C`: phase Process for `groupLen`
  rounds, Build-up for `κ + 1` rounds, MERGE for `ℓ + 1` rounds, then `Left`; state and node in each round;
  `C` is the largest number of agents in phase Process met in one round, `κ` the last such round, and MERGE
  begins `groupLen + 1` rounds after round `κ` on the node of that round.
* **Inside a step of GROUP:** `TimelineGroup.fit` with `TimelineFollow` and `TimelineSearch`;
  `TimelineHalf.home`: on the node of the half in the first `X_N + 1` rounds of each step.
* **Inside MERGE:** `TimelineMerge.len` with `timelineMergeLen`: the number of moves away from the node of the
  tower as a function of clock, rank, `won` and `sidx`.
* **Nodes:** `timelineSpot`, `timelineSpot_follow`, `timelineSpot_visits` (EXPLO visits every node).
* **Registers:** `timeline_const`: `ρ`, `ω`, `γ` keep their values up to state Learning; `timeline_start`.
* **One round:** `timeline_next`, `timeline_live_next`, `timeline_groupStep`, `timeline_buildStep`,
  `timeline_mergeStep`.

## Status

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Lemma 4.1, p. 29, for the repaired algorithm | `timeline_lemma41 : Lemma41` | PROVED |
| clock of a block (Algorithm 3, p. 27) | `timeline_halfClock : HalfClock` | PROVED |
| registers, Algorithm 3, lines 8-11, 15-18, p. 27 | `timeline_registers : Registers` | PROVED |
| one round of GROUP, pp. 10-12, repaired | `timeline_followStep`, `timeline_searchStep`, `timeline_groupStep` | PROVED; the invariant before the round; any `Obs` |
| one round of Build-up, p. 12 | `timeline_buildStep` | PROVED; bounds on clock, record and way back; any `Obs` |
| one round of the new MERGE | `timeline_mergeMove`, `timeline_mergeStep` | PROVED; `TimelineMerge` before the round; any `Obs` |
| one round of the loop | `timeline_step` | PROVED; `TimelineAt` before the round, not declared; any `Obs` |
| all wake within `P(N)` rounds, p. 29 | `timeline_awake` | PROVED; `Team`, nonfaulty agent |
| the whole run of one agent | `timeline_all`, `timeline_over`, `timeline_locate` | PROVED; `Team`, nonfaulty agent; `timeline_locate`: awake and not stopped |
| a block | `timeline_block`, `timeline_live`, `timeline_const`, `timeline_start` | PROVED; `Team`, good agent, `Starts e h b` |
| a half | `timeline_half`, `TimelineHalf.home`, `timeline_wait` | PROVED; `Team`, good agent, `Starts e h b`; `timeline_wait`: also `Left` in the first half |
| other fields of `Obligations` | none | not used here, STATED ONLY in `Design.lean` |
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

/-! ## A. Numbers -/

/-- the linear relations between the durations -/
theorem timeline_numbers (N : ℕ) : tX N = walkLen N + 1 ∧ 1 ≤ hold N ∧ stepLen N = 9 * tX N + hold N ∧
    stepLen N ≤ groupLen N ∧ shift N = tX N + groupLen N ∧ slotLen N = 2 * tX N + shift N ∧
    verdictAt N = 1 + shift N + 4 * slotLen N ∧ finalAt N = verdictAt N + 1 + shift N ∧
    goAt N = finalAt N + 2 * tX N ∧ syncAt N = goAt N + tX N + shift N ∧
    mergeLen N = syncAt N + shift N + 1 ∧ halfLen N = 2 * groupLen N + mergeLen N + 1 ∧
    learnWin N = tX N + halfLen N ∧ blockLen N = 2 * halfLen N + 3 * learnWin N + 3 := by
  refine ⟨rfl, Nat.succ_pos _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- one more round: the step goes on, or the next one begins -/
theorem timeline_mod {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    (n % Q + 1 < Q ∧ (n + 1) % Q = n % Q + 1 ∧ (n + 1) / Q = n / Q) ∨
      (n % Q + 1 = Q ∧ (n + 1) % Q = 0 ∧ (n + 1) / Q = n / Q + 1) := by
  have h1 := Nat.div_add_mod n Q
  have h2 := Nat.mod_lt n hQ
  rcases Nat.lt_or_ge (n % Q + 1) Q with h3 | h3
  · left
    obtain ⟨h4, h5⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / Q) (c := n % Q + 1) hQ).2
      ⟨by omega, h3⟩
    exact ⟨h3, h5, h4⟩
  · right
    obtain ⟨h4, h5⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / Q + 1) (c := 0) hQ).2
      ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hQ⟩
    exact ⟨by omega, h5, h4⟩

/-- the block and the round of the block are determined by the age -/
theorem timeline_unique {N b c b' c' : ℕ} (hc : c < blockLen N) (hc' : c' < blockLen N)
    (he : tX N + b * blockLen N + c = tX N + b' * blockLen N + c') : b = b' ∧ c = c' := by
  have h0 : 0 < blockLen N := by omega
  have h1 := (Nat.div_mod_unique (a := b * blockLen N + c) (d := b) (c := c) h0).2
    ⟨by rw [Nat.mul_comm]; omega, hc⟩
  have h2 := (Nat.div_mod_unique (a := b * blockLen N + c) (d := b') (c := c') h0).2
    ⟨by rw [Nat.mul_comm (blockLen N)]; omega, hc'⟩
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- the first round of a half, counted from the start of the block -/
noncomputable def timelineOff (N : ℕ) (hf : Bool) : ℕ := if hf = true then halfLen N else 0

/-- the number of stored moves in round `r` of a tour -/
noncomputable def timelineTour (N r : ℕ) : ℕ := if r ≤ walkLen N then r else 2 * walkLen N + 1 - r

/-- the number of moves of EXPLO that lead a searcher to its target; `0` for an empty map -/
noncomputable def timelineIdx (Z : Finset (ℕ × ℕ)) : ℕ := if Z.Nonempty then mapIndex Z else 0

theorem timelineIdx_le {Z : Finset (ℕ × ℕ)} {m : ℕ} (hZ : ∀ p ∈ Z, p.2 ≤ m) : timelineIdx Z ≤ m := by
  unfold timelineIdx
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have h1 : mapLabel Z ∈ {a | ∃ j, (a, j) ∈ Z} := Nat.sInf_mem ⟨p.1, p.2, hp⟩
    obtain ⟨j, hj⟩ := h1
    have h2 : mapIndex Z ∈ {j | (mapLabel Z, j) ∈ Z} := Nat.sInf_mem ⟨j, hj⟩
    exact hZ _ h2
  · exact Nat.zero_le _

/-! ## B. One round of GROUP -/

section state
variable {N D d : ℕ} {arr : Fin D → Fin D} {ob : Obs}

/-- a move of an agent: it stays, plays the next move of EXPLO, or goes one move back -/
def TimelineMove (N D d : ℕ) (arr : Fin D → Fin D) (s : St) (r : St × AgentAct (Fin D)) : Prop :=
  (r.1.st = s.st ∧ r.2 = .stay) ∨
  (r.1.st = (adv N D d arr s).1.st ∧ r.2 = (adv N D d arr s).2) ∨
  (r.1.st = s.st.tail ∧ r.2 = popAct D (s.st.headD 0))

/-- a follower in round `c` of a step: `walk` and the number `L` of stored moves -/
structure TimelineFollow (N c : ℕ) (walk : Bool) (L : ℕ) : Prop where
  early : c ≤ 5 * tX N → walk = false
  sits : walk = false → L = 0
  start : c ≤ 6 * tX N → L = 0
  back : 8 * tX N + hold N ≤ c → L ≤ walkLen N - (c - (8 * tX N + hold N))

/-- a searcher in round `c` of step `σ` -/
structure TimelineSearch (N σ c : ℕ) (walk : Bool) (L : ℕ) (Z : Finset (ℕ × ℕ)) : Prop where
  early : c ≤ 4 * tX N → walk = false
  start : c ≤ tX N → L = 0
  look : tX N ≤ c → c < 3 * tX N → L = if σ = 0 then timelineTour N (c - tX N) else 0
  go : 3 * tX N ≤ c → c ≤ 4 * tX N → L = min (c - 3 * tX N) (timelineIdx Z)
  stand : 4 * tX N ≤ c → c ≤ 7 * tX N + hold N → walk = false → L = timelineIdx Z
  back : 7 * tX N + hold N ≤ c → L ≤ walkLen N - (c - (7 * tX N + hold N))

/-- an agent in round `c` of step `σ` of GROUP -/
structure TimelineFit (N σ c : ℕ) (s : St) : Prop where
  len : s.st.length ≤ walkLen N
  map : ∀ p ∈ s.Z, p.2 ≤ walkLen N
  search : s.searcher = true → TimelineSearch N σ c s.walk s.st.length s.Z
  follow : s.searcher = false → TimelineFollow N c s.walk s.st.length

/-- a round of GROUP changes only the way back, the map and `walk` -/
def TimelineSame (s s' : St) : Prop := s' = { s with st := s'.st, Z := s'.Z, walk := s'.walk }

theorem timeline_followStep (σ c : ℕ) (s : St) (hs : s.searcher = false)
    (hF : TimelineFit N σ c s) :
    TimelineFit N σ (c + 1) (followStep N D d arr ob c s).1 ∧
      TimelineSame s (followStep N D d arr ob c s).1 ∧
      (followStep N D d arr ob c s).1.st.length ≤ s.st.length + 1 ∧
      TimelineMove N D d arr s (followStep N D d arr ob c s) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := timeline_numbers N
  obtain ⟨g1, g2, -, g4⟩ := hF
  obtain ⟨f1, f2, f3, f4⟩ := g4 hs
  unfold followStep
  split_ifs with c1 c2 c3 c4
  · exact ⟨⟨g1, g2, fun h => by simp [hs] at h, fun _ => ⟨fun _ => f1 (by omega), f2,
      fun _ => f3 (by omega), fun _ => by omega⟩⟩, rfl, Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
  · have := f2 c3
    exact ⟨⟨g1, g2, fun h => by exact absurd (h.symm.trans hs) (by decide), fun _ =>
      ⟨fun _ => by omega, fun _ => this, fun _ => this, fun _ => by
        show s.st.length ≤ _; omega⟩⟩, rfl, Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨g1, g2, fun h => by simp [hs] at h, fun _ => ⟨fun _ => by omega, f2,
      fun _ => f3 (by omega), fun _ => by show s.st.length ≤ _; omega⟩⟩, rfl, Nat.le_succ _,
      Or.inl ⟨rfl, rfl⟩⟩
  · push Not at c4
    refine ⟨⟨?_, g2, fun h => by exact absurd (h.symm.trans hs) (by decide), fun _ =>
      ⟨fun _ => by omega, fun h => absurd h c3, fun _ => by omega, fun _ => ?_⟩⟩, rfl, ?_,
      Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · simp only [adv, List.length_cons]; omega
    · simp only [adv, List.length_cons]; omega
    · simp [adv]
  · have hl : (back D s).1.st.length = s.st.length - 1 := by simp [back]
    have f4 := f4 (by omega)
    refine ⟨⟨by omega, g2, fun h => by exact absurd (h.symm.trans hs) (by decide), fun _ =>
      ⟨fun _ => by omega, fun h => ?_, fun _ => by omega, fun _ => by omega⟩⟩, rfl, by omega,
      Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    have := f2 h; omega

theorem timeline_tour (r : ℕ) (s : St) (hr : r < 2 * tX N) (hL : s.st.length = timelineTour N r) :
    (tour N D d arr r s).1 = { s with st := (tour N D d arr r s).1.st } ∧
      (tour N D d arr r s).1.st.length = (if r + 1 < 2 * tX N then timelineTour N (r + 1) else 0) ∧
      TimelineMove N D d arr s (tour N D d arr r s) := by
  obtain ⟨h1, -⟩ := timeline_numbers N
  unfold tour
  unfold timelineTour at *
  split_ifs at hL ⊢ <;> first
    | omega
    | exact ⟨rfl, by simp only [adv, List.length_cons]; omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | exact ⟨rfl, by show s.st.length = _; omega, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨rfl, by simp only [back, List.length_tail]; omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem timeline_searchStep (σ c : ℕ) (s : St) (hs : s.searcher = true)
    (hF : TimelineFit N σ c s) :
    TimelineFit N σ (c + 1) (searchStep N D d arr ob σ c s).1 ∧
      TimelineSame s (searchStep N D d arr ob σ c s).1 ∧
      (searchStep N D d arr ob σ c s).1.st.length ≤ s.st.length + 1 ∧
      TimelineMove N D d arr s (searchStep N D d arr ob σ c s) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := timeline_numbers N
  obtain ⟨g1, g2, g3, -⟩ := hF
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := g3 hs
  have hidx := timelineIdx_le g2
  have hno : s.searcher ≠ false := by rw [hs]; decide
  unfold searchStep
  have q2 : ∀ p ∈ (if c - tX N ≤ walkLen N then
      { s with Z := s.Z ∪ ob.hosts.image fun a => (a, s.st.length) } else s : St).Z,
      p.2 ≤ walkLen N := by
    split_ifs
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact g2 p hp
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
        exact g1
    · exact g2
  have q1 : (if c - tX N ≤ walkLen N then
      { s with Z := s.Z ∪ ob.hosts.image fun a => (a, s.st.length) } else s : St) =
      { s with Z := (if c - tX N ≤ walkLen N then
        { s with Z := s.Z ∪ ob.hosts.image fun a => (a, s.st.length) } else s : St).Z } := by
    split_ifs <;> rfl
  generalize (if c - tX N ≤ walkLen N then
      { s with Z := s.Z ∪ ob.hosts.image fun a => (a, s.st.length) } else s : St) = q at q1 q2 ⊢
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
  · refine ⟨⟨g1, g2, fun _ => ⟨fun _ => f1 (by omega), fun _ => f2 (by omega), fun _ _ => ?_,
      by omega, by omega, by omega⟩, fun h => absurd h hno⟩, rfl, Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
    have := f2 (by omega)
    have h0 : c + 1 - tX N = 0 := by omega
    rw [h0, this]; simp [timelineTour]
  · -- the tour of the first step
    subst c3
    have f3 := f3 (by omega) c2
    rw [ite_eq_left rfl] at f3
    have q3 : q.st = s.st := by rw [q1]
    have q4 : q.walk = s.walk := by rw [q1]
    obtain ⟨t1, t2, t3⟩ := timeline_tour (N := N) (D := D) (d := d) (arr := arr) (c - tX N) q
      (by omega) (by rw [q3]; exact f3)
    set r := tour N D d arr (c - tX N) q
    have r1 : r.1.Z = q.Z := by rw [t1]
    have r2 : r.1.walk = s.walk := by rw [t1]; exact q4
    have r3 : r.1.st.length ≤ walkLen N := by
      rw [t2]; unfold timelineTour; split_ifs <;> omega
    have hsame : TimelineSame s r.1 := by
      unfold TimelineSame
      rw [r2, r1]
      conv_lhs => rw [t1, q1]
    have hm : TimelineMove N D d arr s r := by
      unfold TimelineMove adv at t3 ⊢; rw [q3] at t3; exact t3
    have hw := f1 (by omega)
    refine ⟨⟨r3, by rw [r1]; exact q2, fun _ => ⟨fun _ => r2.trans hw, by omega, fun _ h => ?_,
      fun h _ => ?_, by omega, by omega⟩, fun h => absurd ?_ hno⟩, hsame, ?_, hm⟩
    · rw [t2, ite_eq_left (by omega), ite_eq_left rfl]; congr 1; omega
    · rw [t2, ite_eq_right (by omega)]
      have : c + 1 - 3 * tX N = 0 := by omega
      rw [this, Nat.zero_min]
    · rw [hsame] at h; exact h
    · rcases hm with hm | hm | hm <;> rw [hm.1] <;> simp [adv]
      omega
  · have h0 := f3 (by omega) c2
    rw [ite_eq_right c3] at h0
    refine ⟨⟨g1, g2, fun _ => ⟨fun _ => f1 (by omega), fun _ => h0, fun _ _ => by
      rw [ite_eq_right c3]; exact h0, fun h _ => ?_, by omega, by omega⟩, fun h => absurd h hno⟩, rfl,
      Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
    have : c + 1 - 3 * tX N = 0 := by omega
    rw [h0, this, Nat.zero_min]
  · have h0 := f4 (by omega) (by omega)
    have hi : timelineIdx s.Z = mapIndex s.Z := ite_eq_left c5.1
    have hl : (adv N D d arr s).1.st.length = s.st.length + 1 := by simp [adv]
    have c6 := c5.2
    refine ⟨⟨by omega, g2, fun _ => ⟨fun _ => f1 (by omega), by omega, by omega, fun _ _ => ?_,
      fun _ _ _ => ?_, by omega⟩, fun h => absurd h hno⟩, rfl, hl.le, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · show _ = min _ (timelineIdx s.Z); omega
    · show _ = timelineIdx s.Z; omega
  · have h0 := f4 (by omega) (by omega)
    have hi : timelineIdx s.Z ≤ s.st.length := by
      by_cases hz : s.Z.Nonempty
      · have hi : timelineIdx s.Z = mapIndex s.Z := ite_eq_left hz
        have : ¬ s.st.length < mapIndex s.Z := fun h => c5 ⟨hz, h⟩
        omega
      · have hi : timelineIdx s.Z = 0 := ite_eq_right hz
        omega
    exact ⟨⟨g1, g2, fun _ => ⟨fun _ => f1 (by omega), by omega, by omega,
      fun _ _ => by show s.st.length = min _ (timelineIdx s.Z); omega,
      fun _ _ _ => by show s.st.length = timelineIdx s.Z; omega, by omega⟩,
      fun h => absurd h hno⟩, rfl, Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
  · have hl : (back D s).1.st.length = s.st.length - 1 := by simp [back]
    refine ⟨⟨by omega, g2, fun _ => ⟨by omega, by omega, by omega, by omega,
      fun _ _ h => ?_, by omega⟩, fun h => absurd h hno⟩, rfl, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    exact absurd (c7.symm.trans h) (by decide)
  · exact ⟨⟨g1, fun p hp => g2 p (Finset.mem_of_mem_erase hp), fun _ => ⟨by omega, by omega, by omega,
      by omega, fun _ _ h => absurd (show true = false from h) Bool.noConfusion, fun _ => by show s.st.length ≤ _; omega⟩,
      fun h => absurd h hno⟩, rfl, Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨g1, g2, fun _ => ⟨by omega, by omega, by omega, by omega,
      fun _ _ h => f5 (by omega) (by omega) h, fun _ => by show s.st.length ≤ _; omega⟩, fun h => absurd h hno⟩, rfl,
      Nat.le_succ _, Or.inl ⟨rfl, rfl⟩⟩
  · have hl : (back D s).1.st.length = s.st.length - 1 := by simp [back]
    have f6 := f6 (by omega)
    exact ⟨⟨by omega, g2, fun _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      fun h => absurd h hno⟩, rfl, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- at the end of a step the agent is back -/
theorem TimelineFit.at_end {σ : ℕ} {s : St} (hF : TimelineFit N σ (stepLen N) s) : s.st = [] := by
  obtain ⟨h1, h2, h3, -⟩ := timeline_numbers N
  refine List.eq_nil_of_length_eq_zero ?_
  cases hs : s.searcher with
  | true => have := (hF.search hs).back (by omega); omega
  | false => have := (hF.follow hs).back (by omega); omega

theorem timelineFit_zero {σ : ℕ} {s : St} (hst : s.st = []) (hw : s.walk = false)
    (hZ : ∀ p ∈ s.Z, p.2 ≤ walkLen N) : TimelineFit N σ 0 s := by
  obtain ⟨h1, -⟩ := timeline_numbers N
  have h0 : s.st.length = 0 := by rw [hst]; rfl
  exact ⟨by omega, hZ, fun _ => ⟨fun _ => hw, fun _ => h0, by omega, by omega, by omega, by omega⟩,
    fun _ => ⟨fun _ => hw, fun _ => h0, fun _ => h0, by omega⟩⟩

/-- **An agent in phase Process**: its clock, its way back and its record -/
structure TimelineGroup (N : ℕ) (s : St) : Prop where
  lt : s.clk < groupLen N
  fit : TimelineFit N (s.clk / stepLen N) (s.clk % stepLen N) s
  len : s.st.length ≤ s.clk
  bclk : 0 < s.clk → s.bclk < s.clk
  zero : s.clk = 0 → s.cnt = 0 ∧ s.bclk = 0
  blen : s.blen ≤ s.bclk
  blen' : s.blen ≤ walkLen N

/-- the state before the end of the step is taken into account -/
noncomputable def timelineRaw (N D d : ℕ) (arr : Fin D → Fin D) (ob : Obs) (s : St) :
    St × AgentAct (Fin D) :=
  let s1 := if s.cnt ≤ ob.inGroup + 1 then
    { s with cnt := ob.inGroup + 1, bclk := s.clk, blen := s.st.length } else s
  if s.searcher = true then searchStep N D d arr ob (s.clk / stepLen N) (s.clk % stepLen N) s1
    else followStep N D d arr ob (s.clk % stepLen N) s1

/-- the fields that no round of GROUP, Build-up and MERGE changes -/
def TimelineKeep (s s' : St) : Prop :=
  s'.h2 = s.h2 ∧ s'.rho = s.rho ∧ s'.om = s.om ∧ s'.gam = s.gam

/-- **One round of phase Process** -/
theorem timeline_groupStep {s : St} (hG : TimelineGroup N s) :
    let s' := (groupStep N D d arr ob s).1
    let r := timelineRaw N D d arr ob s
    TimelineMove N D d arr s r ∧ (groupStep N D d arr ob s).2 = r.2 ∧ s'.st = r.1.st ∧
    TimelineKeep s s' ∧
    (s'.cnt = max s.cnt (ob.inGroup + 1) ∧
      (if s.cnt ≤ ob.inGroup + 1 then s'.bclk = s.clk ∧ s'.blen = s.st.length
        else s'.bclk = s.bclk ∧ s'.blen = s.blen)) ∧
    if s.clk + 1 = groupLen N then s'.ph = .build ∧ s'.clk = 0 ∧ s'.st = [] ∧ s'.bclk < groupLen N ∧
      s'.blen ≤ walkLen N ∧ s'.blen ≤ s'.bclk
    else s'.ph = s.ph ∧ s'.clk = s.clk + 1 ∧ TimelineGroup N s' := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have hQ : 0 < stepLen N := by omega
  obtain ⟨h1, h2, h3, h4, h4', h5, h6⟩ := hG
  intro s' r
  set c := s.clk % stepLen N with hc
  have hcQ : c < stepLen N := Nat.mod_lt _ hQ
  set s1 : St := (if s.cnt ≤ ob.inGroup + 1 then
    { s with cnt := ob.inGroup + 1, bclk := s.clk, blen := s.st.length } else s) with hs1
  have e1 : s1 = { s with cnt := s1.cnt, bclk := s1.bclk, blen := s1.blen } := by
    rw [hs1]; split_ifs <;> rfl
  have e2 : s1.cnt = max s.cnt (ob.inGroup + 1) := by
    rw [hs1]; split_ifs with hh
    · exact (max_eq_right hh).symm
    · exact (max_eq_left (by omega)).symm
  have e3 : if s.cnt ≤ ob.inGroup + 1 then s1.bclk = s.clk ∧ s1.blen = s.st.length
        else s1.bclk = s.bclk ∧ s1.blen = s.blen := by
    rw [hs1]; split_ifs <;> exact ⟨rfl, rfl⟩
  have e4 : s1.bclk ≤ s.clk ∧ s1.blen ≤ s1.bclk ∧ s1.blen ≤ walkLen N := by
    have := h2.len
    split_ifs at e3 with hh
    · rw [e3.1, e3.2]; exact ⟨le_rfl, h3, this⟩
    · rw [e3.1, e3.2]
      refine ⟨?_, h5, h6⟩
      rcases Nat.eq_zero_or_pos s.clk with h0 | h0
      · rw [(h4' h0).2]; exact Nat.zero_le _
      · exact (h4 h0).le
  have e5 : s1.st = s.st ∧ s1.walk = s.walk ∧ s1.Z = s.Z ∧ s1.searcher = s.searcher := by
    rw [e1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hF1 : TimelineFit N (s.clk / stepLen N) c s1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e5.1]; exact a1
    · rw [e5.2.2.1]; exact a2
    · rw [e5.1, e5.2.1, e5.2.2.1, e5.2.2.2]; exact a3
    · rw [e5.1, e5.2.1, e5.2.2.2]; exact a4
  have hr : TimelineFit N (s.clk / stepLen N) (c + 1) r.1 ∧ TimelineSame s1 r.1 ∧
      r.1.st.length ≤ s1.st.length + 1 ∧ TimelineMove N D d arr s1 r := by
    cases hs : s.searcher with
    | true =>
      have : r = searchStep N D d arr ob (s.clk / stepLen N) c s1 := ite_eq_left hs
      rw [this]
      exact timeline_searchStep _ _ _ (e5.2.2.2.trans hs) hF1
    | false =>
      have : r = followStep N D d arr ob c s1 := ite_eq_right (by rw [hs]; decide)
      rw [this]
      exact timeline_followStep _ _ _ (e5.2.2.2.trans hs) hF1
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hm : TimelineMove N D d arr s r := by
    unfold TimelineMove adv at r4 ⊢; rw [e5.1] at r4; exact r4
  have hend : c + 1 = stepLen N → r.1.st = [] := fun hh => by rw [hh] at r1; exact r1.at_end
  set s2 : St := (if c + 1 = stepLen N then { r.1 with walk := false, st := [] } else r.1) with hs2
  have x1 : s2 = { s1 with st := s2.st, Z := s2.Z, walk := s2.walk } := by
    rw [hs2]
    split_ifs
    · conv_lhs => rw [r2]
    · exact r2
  have x2 : s2.st = r.1.st := by
    rw [hs2]; split_ifs with hh
    · exact (hend hh).symm
    · rfl
  have x3 : s2 = { s with
      st := s2.st, Z := s2.Z, walk := s2.walk, cnt := s1.cnt, bclk := s1.bclk, blen := s1.blen } := by
    conv_lhs => rw [x1, e1]
  have hs' : s' = if s.clk + 1 = groupLen N then { s2 with ph := .build, clk := 0, st := [] }
    else { s2 with clk := s.clk + 1 } := rfl
  have hlast : s.clk + 1 = groupLen N → c + 1 = stepLen N := by
    intro hh
    rcases timeline_mod hQ s.clk with hm | hm
    · have : groupLen N % stepLen N = 0 := Nat.mul_mod_left _ _
      rw [hh, this] at hm; omega
    · exact hm.1
  have y1 : s'.st = r.1.st := by
    rw [hs']; split_ifs with hh
    · exact (hend (hlast hh)).symm
    · exact x2
  have y2 : s'.cnt = s1.cnt ∧ s'.bclk = s1.bclk ∧ s'.blen = s1.blen ∧ TimelineKeep s s' := by
    rw [hs']; split_ifs <;> (rw [x3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine ⟨hm, rfl, y1, y2.2.2.2, ⟨y2.1.trans e2, by rw [y2.2.1, y2.2.2.1]; exact e3⟩, ?_⟩
  split_ifs with hh
  · rw [y1, y2.2.1, y2.2.2.1]
    rw [hs', ite_eq_left hh]
    exact ⟨rfl, rfl, hend (hlast hh), by omega, e4.2.2, e4.2.1⟩
  · have z1 : s' = { s2 with clk := s.clk + 1 } := by rw [hs', ite_eq_right hh]
    have z2 : s'.clk = s.clk + 1 := by rw [z1]
    refine ⟨by rw [z1, x3], z2, ⟨by omega, ?_, ?_, fun _ => by rw [y2.2.1]; omega, by omega,
      by rw [y2.2.1, y2.2.2.1]; exact e4.2.1, by rw [y2.2.2.1]; exact e4.2.2⟩⟩
    · rw [z2]
      rcases timeline_mod hQ s.clk with hq | hq
      · rw [hq.2.1, hq.2.2]
        have : s2 = r.1 := ite_eq_right (by omega)
        rw [z1, this]
        exact ⟨r1.1, r1.2, r1.3, r1.4⟩
      · rw [hq.2.1]
        have h7 : s2 = { r.1 with walk := false, st := [] } := ite_eq_left hq.1
        rw [z1, h7]
        exact timelineFit_zero rfl rfl r1.map
    · rw [y1, z2]; rw [e5.1] at r3; omega

/-! ## C. One round of Build-up and of MERGE -/

/-- the way back of an agent in MERGE, as a function of its clock and its register -/
noncomputable def timelineMergeLen (N clk rank : ℕ) (won : Bool) (sidx : ℕ) : ℕ :=
  if clk < 1 + shift N then 0
  else if clk < verdictAt N then
    if (clk - (1 + shift N)) / slotLen N = rank % 4 ∧ (clk - (1 + shift N)) % slotLen N < 2 * tX N then
      timelineTour N ((clk - (1 + shift N)) % slotLen N) else 0
  else if won = true ∨ clk < finalAt N then 0
  else if clk < goAt N then timelineTour N (clk - finalAt N)
  else min (clk - goAt N) sidx

/-- **An agent in MERGE**: its clock and its way back -/
structure TimelineMerge (N : ℕ) (s : St) : Prop where
  le : s.clk ≤ syncAt N + shift N
  won_le : s.won = true → s.clk ≤ syncAt N
  early : s.clk ≤ verdictAt N → s.won = false
  sidx : s.sidx ≤ walkLen N
  len : s.st.length = timelineMergeLen N s.clk s.rank s.won s.sidx

/-- **One round of Build-up** -/
theorem timeline_buildStep {s : St} (h4 : s.blen ≤ s.bclk)
    (h5 : s.st.length = min s.clk s.blen) :
    let s' := (buildStep N D d arr s).1
    let r := if s.clk < s.blen then adv N D d arr s else (s, .stay)
    TimelineMove N D d arr s r ∧ (buildStep N D d arr s).2 = r.2 ∧
      r.1.st.length = min (s.clk + 1) s.blen ∧
      TimelineKeep s s' ∧ (s'.cnt = s.cnt ∧ s'.bclk = s.bclk ∧ s'.blen = s.blen) ∧
      if s.clk = s.bclk then s'.ph = .merge ∧ s'.clk = 0 ∧ s'.st = [] ∧ TimelineMerge N s' ∧
        r.1.st.length = s.blen
      else s'.ph = s.ph ∧ s'.clk = s.clk + 1 ∧ s'.st = r.1.st := by
  intro s' r
  have hr : r.1 = { s with st := r.1.st } ∧ TimelineMove N D d arr s r ∧
      r.1.st.length = min (s.clk + 1) s.blen := by
    by_cases hh : s.clk < s.blen
    · have : r = adv N D d arr s := ite_eq_left hh
      rw [this]
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [adv, List.length_cons]; omega⟩
    · have : r = (s, .stay) := ite_eq_right hh
      rw [this]
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by show s.st.length = _; omega⟩
  obtain ⟨r1, r2, r3⟩ := hr
  have hs' : s' = if s.clk = s.bclk then { r.1 with
      ph := .merge, clk := 0, st := [], low := [], rank := 0, lost := false, won := false,
      sel := 0, sidx := 0 } else { r.1 with clk := s.clk + 1 } := rfl
  refine ⟨r2, rfl, r3, ?_, ?_, ?_⟩
  · rw [hs']; split_ifs <;> (rw [r1]; exact ⟨rfl, rfl, rfl, rfl⟩)
  · rw [hs']; split_ifs <;> (rw [r1]; exact ⟨rfl, rfl, rfl⟩)
  · split_ifs with hh
    · rw [hs', ite_eq_left hh]
      refine ⟨rfl, rfl, rfl, ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => rfl, Nat.zero_le _, ?_⟩,
        by omega⟩
      show 0 = timelineMergeLen N 0 0 false 0
      unfold timelineMergeLen
      rw [ite_eq_left (by omega)]
    · rw [hs', ite_eq_right hh]
      exact ⟨by show r.1.ph = _; rw [r1], rfl, rfl⟩

/-- **The move of a round of MERGE** -/
theorem timeline_mergeMove {s : St} (hM : TimelineMerge N s) :
    let r := mergeMove N D d arr ob s
    TimelineMove N D d arr s r ∧
    r.1 = { s with
      st := r.1.st, low := r.1.low, rank := r.1.rank, lost := r.1.lost, won := r.1.won,
      sel := r.1.sel, sidx := r.1.sidx } ∧
    r.1.sidx ≤ walkLen N ∧ (s.clk + 1 ≤ verdictAt N → r.1.won = false) ∧
    (s.clk ≠ verdictAt N → r.1.won = s.won) ∧
    r.1.st.length = timelineMergeLen N (s.clk + 1) r.1.rank r.1.won r.1.sidx ∧
    (goAt N + tX N ≤ s.clk → r.2 = .stay) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨m1, m2, m3, m4, m5⟩ := hM
  intro r
  have hr : r = mergeMove N D d arr ob s := rfl
  unfold mergeMove at hr
  by_cases c0 : s.clk = 0
  · rw [ite_eq_left c0] at hr
    have h0 : s.st.length = 0 := by
      rw [m5]; unfold timelineMergeLen; rw [ite_eq_left (by omega)]
    rw [hr]
    refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => m3 (by omega), fun _ => rfl, ?_, fun _ => rfl⟩
    show s.st.length = _
    unfold timelineMergeLen
    rw [ite_eq_left (by omega), h0]
  rw [ite_eq_right c0] at hr
  by_cases c1 : s.clk < 1 + shift N
  · rw [ite_eq_left c1] at hr
    have h0 : s.st.length = 0 := by
      rw [m5]; unfold timelineMergeLen; rw [ite_eq_left (by omega)]
    rw [hr]
    refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => m3 (by omega), fun _ => rfl, ?_, fun _ => rfl⟩
    show s.st.length = timelineMergeLen N (s.clk + 1) s.rank s.won s.sidx
    rw [h0]
    unfold timelineMergeLen
    by_cases c2 : s.clk + 1 < 1 + shift N
    · rw [ite_eq_left c2]
    · have h1 : s.clk + 1 - (1 + shift N) = 0 := by omega
      rw [ite_eq_right c2, ite_eq_left (by omega), h1, Nat.zero_mod]
      split_ifs <;> simp [timelineTour]
  rw [ite_eq_right c1] at hr
  by_cases c2 : s.clk < verdictAt N
  · rw [ite_eq_left c2] at hr
    have hw := m3 c2.le
    set y := s.clk - (1 + shift N) with hy
    have hy' : s.clk + 1 - (1 + shift N) = y + 1 := by omega
    have hsl : 0 < slotLen N := by omega
    have hlen : ∀ L ρ σ, (y % slotLen N + 1 < slotLen N → L =
        if y / slotLen N = ρ % 4 ∧ y % slotLen N + 1 < 2 * tX N then
          timelineTour N (y % slotLen N + 1) else 0) → (y % slotLen N + 1 = slotLen N → L = 0) →
        L = timelineMergeLen N (s.clk + 1) ρ false σ := by
      intro L ρ σ a1 a2
      unfold timelineMergeLen
      rw [ite_eq_right (by omega), hy']
      by_cases c3 : s.clk + 1 < verdictAt N
      · rw [ite_eq_left c3]
        rcases timeline_mod hsl y with hq | hq
        · rw [hq.2.1, hq.2.2]; exact a1 hq.1
        · rw [hq.2.1, a2 hq.1]; split_ifs <;> simp [timelineTour]
      · rw [ite_eq_right c3, ite_eq_left (Or.inr (by omega))]
        apply a2
        have h1 : y + 1 = 4 * slotLen N := by omega
        have h2 : (y + 1) % slotLen N = 0 := by rw [h1]; exact Nat.mul_mod_left _ _
        rcases timeline_mod hsl y with hq | hq
        · rw [hq.2.1] at h2; omega
        · exact hq.1
    have m5' : s.st.length = if y / slotLen N = s.rank % 4 ∧ y % slotLen N < 2 * tX N then
        timelineTour N (y % slotLen N) else 0 := by
      rw [m5]; unfold timelineMergeLen; rw [ite_eq_right c1, ite_eq_left c2]
    by_cases c3 : y / slotLen N = s.rank % 4 ∧ y % slotLen N < 2 * tX N
    · have hr : r = tour N D d arr (y % slotLen N) (if y % slotLen N ≤ walkLen N then
        { s with lost := s.lost || ob.beaten } else s) := hr.trans (ite_eq_left c3)
      rw [ite_eq_left c3] at m5'
      have q1 : (if y % slotLen N ≤ walkLen N then
        { s with lost := s.lost || ob.beaten } else s : St) = { s with
          lost := (if y % slotLen N ≤ walkLen N then
            { s with lost := s.lost || ob.beaten } else s : St).lost } := by split_ifs <;> rfl
      generalize (if y % slotLen N ≤ walkLen N then
        { s with lost := s.lost || ob.beaten } else s : St) = q at q1 hr
      have q2 : q.st = s.st := by rw [q1]
      obtain ⟨t1, t2, t3⟩ := timeline_tour (N := N) (D := D) (d := d) (arr := arr) _ q c3.2
        (by rw [q2]; exact m5')
      rw [← hr] at t1 t2 t3
      have t4 : r.1 = { s with st := r.1.st, lost := q.lost } := by
        conv_lhs => rw [t1, q1]
      have t5 : r.1.rank = s.rank ∧ r.1.won = s.won ∧ r.1.sidx = s.sidx ∧ r.1.low = s.low ∧
          r.1.sel = s.sel ∧ r.1.lost = q.lost := by rw [t4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨u1, u2, u3, u4, u5, u6⟩ := t5
      refine ⟨by unfold TimelineMove adv at t3 ⊢; rw [q2] at t3; exact t3, ?_, by omega,
        fun _ => u2.trans hw, fun _ => u2, ?_, by omega⟩
      · rw [u1, u2, u3, u4, u5, u6]; exact t4
      · rw [u2, hw, u1]
        refine hlen _ _ _ (fun _ => ?_) fun _ => ?_
        · rw [t2]
          by_cases c4 : y % slotLen N + 1 < 2 * tX N
          · rw [ite_eq_left c4, ite_eq_left ⟨c3.1, c4⟩]
          · rw [ite_eq_right c4, ite_eq_right fun hh => c4 hh.2]
        · omega
    · have hr : r = (s, .stay) := hr.trans (ite_eq_right c3)
      rw [ite_eq_right c3] at m5'
      rw [hr]
      refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => hw, fun _ => rfl, ?_, fun _ => rfl⟩
      show s.st.length = timelineMergeLen N (s.clk + 1) s.rank s.won s.sidx
      rw [hw]
      refine hlen _ _ _ (fun _ => ?_) fun _ => m5'
      rw [m5', ite_eq_right fun hh => c3 ⟨hh.1, by omega⟩]
  rw [ite_eq_right c2] at hr
  by_cases c3 : s.clk = verdictAt N
  · rw [ite_eq_left c3] at hr
    have h0 : s.st.length = 0 := by
      rw [m5]; unfold timelineMergeLen
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left (Or.inr (by omega))]
    rw [hr]
    refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => by omega, fun h => absurd c3 h, ?_, fun _ => rfl⟩
    show s.st.length = _
    unfold timelineMergeLen
    rw [h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]
  rw [ite_eq_right c3] at hr
  have m5' : s.st.length = if s.won = true ∨ s.clk < finalAt N then 0
      else if s.clk < goAt N then timelineTour N (s.clk - finalAt N) else min (s.clk - goAt N) s.sidx := by
    rw [m5]; unfold timelineMergeLen; rw [ite_eq_right c1, ite_eq_right c2]
  have hlen : ∀ ρ w σ, timelineMergeLen N (s.clk + 1) ρ w σ = if w = true ∨ s.clk + 1 < finalAt N then 0
      else if s.clk + 1 < goAt N then timelineTour N (s.clk + 1 - finalAt N)
        else min (s.clk + 1 - goAt N) σ := by
    intro ρ w σ
    unfold timelineMergeLen
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases c4 : s.won = true ∨ s.clk < finalAt N
  · rw [ite_eq_left c4] at hr m5'
    rw [hr]
    refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => by omega, fun h => rfl, ?_, fun _ => rfl⟩
    show s.st.length = _
    rw [hlen, m5']
    by_cases c5 : s.won = true ∨ s.clk + 1 < finalAt N
    · rw [ite_eq_left c5]
    · rw [ite_eq_right c5]
      push Not at c5
      have c6 : s.clk < finalAt N := c4.resolve_left c5.1
      have h1 : s.clk + 1 - finalAt N = 0 := by omega
      rw [ite_eq_left (by omega), h1]; simp [timelineTour]
  rw [ite_eq_right c4] at hr m5'
  push Not at c4
  by_cases c5 : s.clk < goAt N
  · rw [ite_eq_left c5] at hr m5'
    have q1 : (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
        { s with sel := ob.winner, sidx := s.st.length } else s : St) = { s with
          sel := (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
            { s with sel := ob.winner, sidx := s.st.length } else s : St).sel
          sidx := (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
            { s with sel := ob.winner, sidx := s.st.length } else s : St).sidx } := by
      split_ifs <;> rfl
    have q3 : (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
        { s with sel := ob.winner, sidx := s.st.length } else s : St).sidx ≤ walkLen N := by
      split_ifs with hh
      · show s.st.length ≤ _
        rw [m5']; unfold timelineTour; rw [ite_eq_left hh.1]; exact hh.1
      · exact m4
    generalize (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
        { s with sel := ob.winner, sidx := s.st.length } else s : St) = q at q1 q3 hr
    have q2 : q.st = s.st := by rw [q1]
    obtain ⟨t1, t2, t3⟩ := timeline_tour (N := N) (D := D) (d := d) (arr := arr) (s.clk - finalAt N) q
      (by omega) (by rw [q2]; exact m5')
    rw [← hr] at t1 t2 t3
    have t4 : r.1 = { s with st := r.1.st, sel := q.sel, sidx := q.sidx } := by
      conv_lhs => rw [t1, q1]
    have t5 : r.1.rank = s.rank ∧ r.1.won = s.won ∧ r.1.sidx = q.sidx ∧ r.1.low = s.low ∧
        r.1.sel = q.sel ∧ r.1.lost = s.lost := by rw [t4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := t5
    refine ⟨by unfold TimelineMove adv at t3 ⊢; rw [q2] at t3; exact t3, ?_, by omega,
      fun _ => by omega, fun _ => u2, ?_, by omega⟩
    · rw [u1, u2, u3, u4, u5, u6]; exact t4
    · rw [hlen, u2, ite_eq_right (by push Not; exact ⟨c4.1, by omega⟩), t2]
      by_cases c6 : s.clk + 1 < goAt N
      · rw [ite_eq_left c6, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right c6, ite_eq_right (by omega)]; omega
  rw [ite_eq_right c5] at hr m5'
  have hge : ∀ ρ σ, timelineMergeLen N (s.clk + 1) ρ s.won σ = min (s.clk + 1 - goAt N) σ := by
    intro ρ σ
    rw [hlen, ite_eq_right (by push Not; exact ⟨c4.1, by omega⟩), ite_eq_right (by omega)]
  by_cases c6 : s.clk < goAt N + tX N ∧ s.st.length < s.sidx
  · rw [ite_eq_left c6] at hr
    rw [hr]
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, m4, fun _ => by omega, fun _ => rfl, ?_, by omega⟩
    show (pushOf d arr _ :: s.st).length = timelineMergeLen N (s.clk + 1) s.rank s.won s.sidx
    rw [hge, List.length_cons]; omega
  · rw [ite_eq_right c6] at hr
    rw [hr]
    refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, m4, fun _ => by omega, fun _ => rfl, ?_, fun _ => rfl⟩
    show s.st.length = timelineMergeLen N (s.clk + 1) s.rank s.won s.sidx
    rw [hge]; omega

/-- **One round of MERGE** -/
theorem timeline_mergeStep {s : St} (hM : TimelineMerge N s) :
    let s' := (mergeStep N D d arr ob s).1
    let r := mergeMove N D d arr ob s
    TimelineMove N D d arr s r ∧ (mergeStep N D d arr ob s).2 = r.2 ∧ TimelineKeep s s' ∧
      (s'.cnt = s.cnt ∧ s'.bclk = s.bclk ∧ s'.blen = s.blen) ∧
      ((mergeEnds N ob s ∧ s'.ph = (if s.h2 = true then .learn else .idle) ∧ s'.clk = 0 ∧ s'.st = [] ∧
          goAt N + tX N ≤ s.clk ∧ r.2 = .stay) ∨
        (¬ mergeEnds N ob s ∧ s'.ph = s.ph ∧ s'.clk = s.clk + 1 ∧ s'.st = r.1.st ∧
          TimelineMerge N s')) := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := timeline_mergeMove (D := D) (d := d) (arr := arr) (ob := ob) hM
  intro s' r
  have hs' : s' = if mergeEnds N ob s then
      { r.1 with ph := if s.h2 = true then .learn else .idle, clk := 0, st := [] }
      else { r.1 with clk := s.clk + 1 } := by
    show (mergeStep N D d arr ob s).1 = _
    unfold mergeStep
    dsimp only
  change r.1 = _ at r2
  have k : r.1.h2 = s.h2 ∧ r.1.rho = s.rho ∧ r.1.om = s.om ∧ r.1.gam = s.gam ∧ r.1.cnt = s.cnt ∧
      r.1.bclk = s.bclk ∧ r.1.blen = s.blen ∧ r.1.ph = s.ph := by
    rw [r2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  refine ⟨r1, rfl, ?_, ?_, ?_⟩
  · rw [hs']; split_ifs <;> exact ⟨k1, k2, k3, k4⟩
  · rw [hs']; split_ifs <;> exact ⟨k5, k6, k7⟩
  · by_cases hh : mergeEnds N ob s
    · rw [hs', ite_eq_left hh]
      have hg : goAt N + tX N ≤ s.clk := by
        unfold mergeEnds at hh
        split_ifs at hh
        · omega
        · exact hh.1
      exact Or.inl ⟨hh, rfl, rfl, rfl, hg, r7 hg⟩
    · rw [hs', ite_eq_right hh]
      refine Or.inr ⟨hh, k8, rfl, rfl, ⟨?_, fun hw => ?_, r4, r3, r6⟩⟩
      · show s.clk + 1 ≤ _
        have := hM.le
        have h2 := hM.won_le
        unfold mergeEnds at hh
        split_ifs at hh with hw
        · have := h2 hw; omega
        · by_contra hc
          exact hh ⟨by omega, Or.inr (by omega)⟩
      · show s.clk + 1 ≤ _
        change r.1.won = true at hw
        by_cases hv : s.clk = verdictAt N
        · omega
        · have hw' : s.won = true := (r5 hv).symm.trans hw
          have h2 := hM.won_le hw'
          unfold mergeEnds at hh
          rw [ite_eq_left hw'] at hh
          omega

/-! ## D. The phase of an agent in every round of a block -/

/-- **The timeline.** What the state of an agent satisfies in round `c` of block `b`, whatever the other
agents show. -/
inductive TimelinePhase (N b c : ℕ) (s : St) : Prop
  | group (hp : s.ph = .group) (hc : c = timelineOff N s.h2 + s.clk) (hG : TimelineGroup N s)
  | build (hp : s.ph = .build) (hc : c = timelineOff N s.h2 + groupLen N + s.clk) (h1 : s.clk ≤ s.bclk)
      (h2 : s.bclk < groupLen N) (h3 : s.blen ≤ walkLen N) (h4 : s.blen ≤ s.bclk)
      (h5 : s.st.length = min s.clk s.blen)
  | merge (hp : s.ph = .merge) (hc : c = timelineOff N s.h2 + groupLen N + s.bclk + 1 + s.clk)
      (h1 : s.bclk < groupLen N) (hM : TimelineMerge N s)
  | wait (hp : s.ph = .idle) (hh : s.h2 = false) (h1 : groupLen N + goAt N < c) (h2 : c < halfLen N)
      (hst : s.st = [])
  | learn (hp : s.ph = .learn) (hh : s.h2 = true) (h0 : s.clk = 0)
      (h1 : halfLen N + groupLen N + goAt N < c) (h2 : c < 2 * halfLen N) (hst : s.st = [])
  | opt (hp : s.ph = .opt ∨ s.ph = .pess) (hh : s.h2 = true) (h0 : s.clk < 3 * learnWin N)
      (h1 : halfLen N + groupLen N + goAt N + 1 + s.clk < c) (h2 : c ≤ 2 * halfLen N + s.clk)
      (hst : s.st = [])
  | check (hp : s.ph = .check) (hh : s.h2 = true) (h0 : s.clk = 0) (hb : b % 3 = 2)
      (h1 : halfLen N + groupLen N + goAt N + 1 + 3 * learnWin N < c)
      (h2 : c ≤ 2 * halfLen N + 3 * learnWin N) (hst : s.st = [])
  | rest (hp : s.ph = .idle) (hh : s.h2 = true)
      (h1 : halfLen N + groupLen N + goAt N + 1 + 3 * learnWin N < c) (h2 : c < blockLen N)
      (hst : s.st = [])
  | done (hp : s.ph = .done) (hh : s.h2 = true) (hb : b % 3 = 2)
      (h1 : halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N < c)
      (h2 : c ≤ 2 * halfLen N + 3 * learnWin N + 1) (hst : s.st = [])

/-- round `c` of block `b`, with the age -/
def TimelineAt (N b c : ℕ) (s : St) : Prop :=
  s.age = tX N + b * blockLen N + c ∧ c < blockLen N ∧ TimelinePhase N b c s

theorem TimelineAt.blk_eq {b c : ℕ} {s : St} (hA : TimelineAt N b c s) : blk N s = b ∧ bclock N s = c := by
  obtain ⟨h1, h2, -⟩ := hA
  have h0 : 0 < blockLen N := by omega
  exact (Nat.div_mod_unique (d := b) (c := c) h0).2 ⟨by rw [Nat.mul_comm]; omega, h2⟩

theorem TimelinePhase.with_age {b c a : ℕ} {s : St} (hP : TimelinePhase N b c s) :
    TimelinePhase N b c { s with age := a } := by
  rcases hP with ⟨hp, hc, h1, h2, h3, h4, h4', h5, h6⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, m1, m2, m3, m4, m5⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · exact .group hp hc ⟨h1, ⟨h2.1, h2.2, h2.3, h2.4⟩, h3, h4, h4', h5, h6⟩
  · exact .build hp hc h1 h2 h3 h4 h5
  · exact .merge hp hc h1 ⟨m1, m2, m3, m4, m5⟩
  · exact .wait hp hh h1 h2 h3
  · exact .learn hp hh h0 h1 h2 h3
  · exact .opt hp hh h0 h1 h2 h3
  · exact .check hp hh h0 hb h1 h2 h3
  · exact .rest hp hh h1 h2 h3
  · exact .done hp hh hb h1 h2 h3

/-- before the round after state Learning of the second half -/
def TimelineEarly (s : St) : Prop :=
  s.h2 = false ∨ s.ph = .group ∨ s.ph = .build ∨ s.ph = .merge ∨ s.ph = .learn

theorem timeline_startGroup (b : ℕ) (hf : Bool) (s : St) :
    TimelinePhase N b (timelineOff N hf) (startGroup hf s) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  refine .group rfl rfl ⟨?_, ?_, le_rfl, fun h => absurd h (Nat.lt_irrefl 0), fun _ => ⟨rfl, rfl⟩,
    le_rfl, Nat.zero_le _⟩
  · show 0 < _; omega
  · show TimelineFit N (0 / stepLen N) (0 % stepLen N) _
    rw [Nat.zero_mod]
    exact timelineFit_zero rfl rfl fun p hp => absurd hp (Finset.notMem_empty p)

/-- **One round of the timeline.** The phase follows the clock, the registers stay until state Learning,
and the last round of a block starts the next block. -/
theorem timeline_step {l b c : ℕ} {s : St} (hA : TimelineAt N b c s) (hd : s.ph ≠ .done) :
    let s' := (step N D d arr l ob s).1
    (c + 1 < blockLen N ∧ TimelinePhase N b (c + 1) s' ∧
      (TimelineEarly s' → TimelineEarly s ∧ s'.rho = s.rho ∧ s'.om = s.om ∧ s'.gam = s.gam)) ∨
    (c + 1 = blockLen N ∧ s.ph = .idle ∧ s' = startBlock l (b + 1) s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨hblk, hbc⟩ := hA.blk_eq
  obtain ⟨ha, hcB, hP⟩ := hA
  intro s'
  have hs' : s' = (step N D d arr l ob s).1 := rfl
  have ho : ∀ x, timelineOff N x ≤ halfLen N := by
    intro x; unfold timelineOff; split_ifs <;> omega
  have hof : timelineOff N false = 0 := rfl
  have hot : timelineOff N true = halfLen N := rfl
  unfold step at hs'
  rcases hP with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · left
    have hE : TimelineEarly s := Or.inr (Or.inl hp)
    simp only [hp] at hs'
    obtain ⟨-, -, -, k, -, x⟩ := timeline_groupStep (D := D) (d := d) (arr := arr) (ob := ob) hG
    rw [← hs'] at k x
    have := ho s.h2
    have := hG.lt
    refine ⟨by omega, ?_, fun _ => ⟨hE, k.2.1, k.2.2.1, k.2.2.2⟩⟩
    split_ifs at x with hh
    · obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
      exact .build x1 (by rw [k.1, x2]; omega) (by omega) x4 x5 x6 (by rw [x3, x2]; simp)
    · exact .group (x.1.trans hp) (by rw [k.1, x.2.1]; omega) x.2.2
  · left
    have hE : TimelineEarly s := Or.inr (Or.inr (Or.inl hp))
    simp only [hp] at hs'
    obtain ⟨-, -, y, k, x', x⟩ := timeline_buildStep (N := N) (D := D) (d := d) (arr := arr) h4 h5
    rw [← hs'] at k x x'
    have := ho s.h2
    refine ⟨by omega, ?_, fun _ => ⟨hE, k.2.1, k.2.2.1, k.2.2.2⟩⟩
    by_cases hh : s.clk = s.bclk
    · rw [ite_eq_left hh] at x
      exact .merge x.1 (by rw [k.1, x'.2.1, x.2.1]; omega) (by omega) x.2.2.2.1
    · rw [ite_eq_right hh] at x
      exact .build (x.1.trans hp) (by rw [k.1, x.2.1]; omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [x.2.2, x.2.1, x'.2.2]; exact y)
  · left
    have hE : TimelineEarly s := Or.inr (Or.inr (Or.inr (Or.inl hp)))
    simp only [hp] at hs'
    obtain ⟨-, -, k, x', x⟩ := timeline_mergeStep (D := D) (d := d) (arr := arr) (ob := ob) hM
    rw [← hs'] at k x x'
    have := ho s.h2
    have := hM.le
    refine ⟨by omega, ?_, fun _ => ⟨hE, k.2.1, k.2.2.1, k.2.2.2⟩⟩
    rcases x with ⟨-, x1, x2, x3, x4, -⟩ | ⟨-, x1, x2, x3, x4⟩
    · cases hh : s.h2 with
      | false =>
        rw [hh] at x1 hc
        exact .wait (by simpa using x1) (k.1.trans hh) (by omega) (by omega) x3
      | true =>
        rw [hh] at x1 hc
        exact .learn (by simpa using x1) (k.1.trans hh) x2 (by omega) (by omega) x3
    · exact .merge (x1.trans hp) (by rw [k.1, x'.2.1, x2]; omega) (by omega) x4
  · left
    simp only [hp] at hs'
    have hE : TimelineEarly s := Or.inl hh
    refine ⟨by omega, ?_⟩
    unfold idleStep at hs'
    rw [hbc] at hs'
    split_ifs at hs' with c1 c2
    · rw [hs', c1.2]
      exact ⟨timeline_startGroup b true s, fun _ => ⟨hE, rfl, rfl, rfl⟩⟩
    · omega
    · have : c + 1 ≠ halfLen N := fun h => c1 ⟨hh, h⟩
      rw [hs']
      exact ⟨.wait hp hh (by omega) (by omega) h3, fun _ => ⟨hE, rfl, rfl, rfl⟩⟩
  · left
    simp only [hp] at hs'
    have hph : s'.ph = .opt ∨ s'.ph = .pess := by
      rw [hs']; unfold learnStep; dsimp only; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨by omega, .opt hph (by rw [hs']; exact hh) (by rw [hs']; show 0 < _; omega)
      (by rw [hs']; show _ + 0 < _; omega) (by rw [hs']; show _ ≤ _ + 0; omega) (by rw [hs']; exact h3),
      fun hE => ?_⟩
    have hh' : s'.h2 = true := by rw [hs']; exact hh
    rcases hE with hE | hE | hE | hE | hE
    · rw [hh'] at hE; exact Bool.noConfusion hE
    all_goals rcases hph with hph | hph <;> rw [hph] at hE <;> exact Ph.noConfusion hE
  · left
    have hs2 : s' = waitStep N ob s := by
      rcases hp with hp | hp <;> simp only [hp] at hs' <;> exact hs'
    refine ⟨by omega, ?_⟩
    unfold waitStep at hs2
    dsimp only at hs2
    rw [hblk] at hs2
    split_ifs at hs2 with c1 c2 c3 c3
    all_goals
      have hh' : s'.h2 = true := by rw [hs2]; exact hh
      have hst' : s'.st = [] := by rw [hs2]; exact h3
      have hck : s'.clk = 0 ∨ s'.clk = s.clk + 1 := by rw [hs2]; first | exact Or.inl rfl | exact Or.inr rfl
    all_goals first
      | (have hph : s'.ph = .check := by rw [hs2]
         have h0' : s'.clk = 0 := by rw [hs2]
         refine ⟨.check hph hh' h0' (by assumption) (by omega) (by omega) hst', fun hE => ?_⟩
         rcases hE with hE | hE | hE | hE | hE
         · rw [hh'] at hE; exact Bool.noConfusion hE
         all_goals rw [hph] at hE; exact Ph.noConfusion hE)
      | (have hph : s'.ph = .idle := by rw [hs2]
         refine ⟨.rest hph hh' (by omega) (by omega) hst', fun hE => ?_⟩
         rcases hE with hE | hE | hE | hE | hE
         · rw [hh'] at hE; exact Bool.noConfusion hE
         all_goals rw [hph] at hE; exact Ph.noConfusion hE)
      | (have hph : s'.ph = s.ph := by rw [hs2]
         have h0' : s'.clk = s.clk + 1 := by rw [hs2]
         refine ⟨.opt (by rw [hph]; exact hp) hh' (by omega) (by omega) (by omega) hst', fun hE => ?_⟩
         rcases hE with hE | hE | hE | hE | hE
         · rw [hh'] at hE; exact Bool.noConfusion hE
         all_goals
           rw [hph] at hE
           rcases hp with hp | hp <;> rw [hp] at hE <;> exact Ph.noConfusion hE)
  · left
    simp only [hp] at hs'
    have hh' : s'.h2 = true := by rw [hs']; exact hh
    have hst' : s'.st = [] := by rw [hs']; exact h3
    have hph : s'.ph = .done ∨ s'.ph = .idle := by
      rw [hs']; unfold checkStep; dsimp only; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨by omega, ?_, fun hE => ?_⟩
    · rcases hph with hph | hph
      · exact .done hph hh' hb (by omega) (by omega) hst'
      · exact .rest hph hh' (by omega) (by omega) hst'
    · rcases hE with hE | hE | hE | hE | hE
      · rw [hh'] at hE; exact Bool.noConfusion hE
      all_goals rcases hph with hph | hph <;> rw [hph] at hE <;> exact Ph.noConfusion hE
  · simp only [hp] at hs'
    unfold idleStep at hs'
    rw [hbc, hblk] at hs'
    split_ifs at hs' with c1 c2
    · exact absurd (hh.symm.trans c1.1) (by decide)
    · exact Or.inr ⟨c2, hp, hs'⟩
    · refine Or.inl ⟨by omega, ?_, fun hE => ?_⟩
      · rw [hs']; exact .rest hp hh (by omega) (by omega) h3
      · rw [hs'] at hE
        rcases hE with hE | hE | hE | hE | hE
        · exact Bool.noConfusion (hh.symm.trans hE)
        all_goals exact Ph.noConfusion (hp.symm.trans hE)
  · exact absurd hp hd

theorem timeline_step_group {l : ℕ} {s : St} (hp : s.ph = .group) :
    step N D d arr l ob s = groupStep N D d arr ob s := by unfold step; simp only [hp]

theorem timeline_step_build {l : ℕ} {s : St} (hp : s.ph = .build) :
    step N D d arr l ob s = buildStep N D d arr s := by unfold step; simp only [hp]

theorem timeline_step_merge {l : ℕ} {s : St} (hp : s.ph = .merge) :
    step N D d arr l ob s = mergeStep N D d arr ob s := by unfold step; simp only [hp]

/-- outside GROUP, Build-up and MERGE an agent of the loop does not move -/
theorem timeline_stay {l : ℕ} {s : St} (h1 : s.ph ≠ .wake) (h2 : s.ph ≠ .group) (h3 : s.ph ≠ .build)
    (h4 : s.ph ≠ .merge) : (step N D d arr l ob s).2 = .stay := by
  unfold step
  cases hp : s.ph <;> first | rfl | exact absurd hp ‹_›

end state

/-! ## E. The way back and the node of an agent -/

section walk
variable (w : GraphAgentInstance) (N : ℕ)

/-- the node after `j` moves of EXPLO from `v` -/
noncomputable def timelineSpot (v : Fin w.n) : ℕ → Fin w.n
  | 0 => v
  | j + 1 => RetraceWalk.actMove w.G (timelineSpot v j)
      (portAct w.D (w.G.degree (timelineSpot v j)) ((exploSeq N).getD j 0))

/-- the way back after `j` moves of EXPLO from `v` -/
noncomputable def timelineTrail (v : Fin w.n) : ℕ → List ℕ
  | 0 => []
  | j + 1 => pushOf (w.G.degree (timelineSpot w N v j)) ((PortGraph.mask w.G).rev (timelineSpot w N v j))
      (portAct w.D (w.G.degree (timelineSpot w N v j)) ((exploSeq N).getD j 0)) :: timelineTrail v j

/-- the agent is on `u`, after as many moves of EXPLO from `v` as it has stored -/
def TimelineOn (v u : Fin w.n) (st : List ℕ) : Prop :=
  u = timelineSpot w N v st.length ∧ st = timelineTrail w N v st.length

end walk

section runs
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

theorem timelineOn_nil (v : Fin w.n) : TimelineOn w N v v [] := ⟨rfl, rfl⟩

theorem TimelineOn.eq_of_nil {v u : Fin w.n} {st : List ℕ} (hO : TimelineOn w N v u st) (h0 : st = []) :
    u = v := by subst h0; exact hO.1

/-- the nodes of `timelineSpot` are those of the walk EXPLO -/
theorem timelineSpot_follow (v : Fin w.n) : ∀ j ≤ walkLen N,
    timelineSpot w N v j = RetraceWalk.follow w.G v ((exploSeq N).take j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj' : j < (exploSeq N).length := hj
    rw [List.take_succ_eq_append_getElem hj', RetraceWalk.follow_append, ← ih (by omega),
      ← actMove_portAct, timelineSpot, List.getD_eq_getElem _ _ hj']

/-- **EXPLO visits every node** -/
theorem timelineSpot_visits (hc : w.H.Connected) (hN : w.n ≤ N) (v u : Fin w.n) :
    ∃ j ≤ walkLen N, timelineSpot w N v j = u := by
  obtain ⟨j, hj, hv⟩ := exploSeq_isUXS.2.2 N w.G w.H w.compat hc (by simpa using hN) v u
  exact ⟨j, hj, (timelineSpot_follow v j hj).trans hv⟩

/-- every move of an agent keeps it on the walk EXPLO -/
theorem TimelineOn.move {v u : Fin w.n} {s : St} {r : St × AgentAct (Fin w.D)}
    (hO : TimelineOn w N v u s.st)
    (hm : TimelineMove N w.D (w.G.degree u) ((PortGraph.mask w.G).rev u) s r) :
    TimelineOn w N v (RetraceWalk.actMove w.G u r.2) r.1.st := by
  obtain ⟨h1, h2⟩ := hO
  rcases hm with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]; exact ⟨h1, h2⟩
  · rw [a, b]
    unfold adv
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      rw [timelineSpot, ← h1]
    · simp only [List.length_cons]
      rw [timelineTrail, ← h1, ← h2]
  · rw [a, b]
    rcases hst : s.st with _ | ⟨x, st⟩
    · rw [hst] at h1 h2
      exact ⟨h1, h2⟩
    · rw [hst] at h1 h2
      simp only [List.length_cons] at h1 h2
      rw [timelineTrail] at h2
      obtain ⟨h3, h4⟩ := List.cons.inj h2
      simp only [List.headD_cons, List.tail_cons]
      refine ⟨?_, h4⟩
      have h5 := retrace_pop w.G u x []
      have h6 := retrace_push w.G (timelineSpot w N v st.length)
        (portAct w.D (w.G.degree (timelineSpot w N v st.length)) ((exploSeq N).getD st.length 0)) []
      rw [timelineSpot] at h1
      rw [← h1, ← h3] at h6
      exact h5.trans h6

/-! ## F. The timeline of a run -/

/-- the round of an agent of the loop, without the count of the rounds -/
noncomputable def timelineRound (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents
    = w.team) (e : Run N k w) (t : ℕ) (i : Ag N k) : St × AgentAct (Fin w.D) :=
  step N w.D (w.G.degree (agentPosition e t i)) ((PortGraph.mask w.G).rev (agentPosition e t i))
    (lab h i) (obs N (lab h i) (others e t i) (S e t i)) (S e t i)

theorem timeline_decision (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) (t : ℕ) :
    decision e t i = act N (lab h i) w.D (w.G.degree (agentPosition e t i))
      ((PortGraph.mask w.G).rev (agentPosition e t i))
      (obs N (lab h i) (others e t i) (S e t i)) (S e t i) := by
  have hl : (reportedLabel e t i).getD 0 = lab h i := by rw [T.run.label_true t hi]; rfl
  rw [← hl]; rfl

/-- one round of an active agent of the loop -/
theorem timeline_next (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ} (ha : i ∈ e.sched t)
    (hf : ¬ (S e t i).final) (hl : (S e t i).age < lastAge N (lab h i)) :
    decision e t i = ({ (timelineRound h e t i).1 with age := (S e t i).age + 1 },
      (timelineRound h e t i).2) ∧
    S e (t + 1) i = { (timelineRound h e t i).1 with age := (S e t i).age + 1 } ∧
      agentPosition e (t + 1) i =
        RetraceWalk.actMove w.G (agentPosition e t i) (timelineRound h e t i).2 := by
  have hd : decision e t i = ({ (timelineRound h e t i).1 with age := (S e t i).age + 1 },
      (timelineRound h e t i).2) := by
    rw [timeline_decision T hi]
    unfold act
    rw [ite_eq_right hf, ite_eq_right (by omega)]
    rfl
  have h1 := step_awake (T.run.follows t i hi) ha
  rw [hd] at h1
  exact ⟨hd, congrArg Prod.snd h1.2, h1.1⟩

/-- the first EXPLO of an agent -/
theorem timeline_wake (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {r : ℕ} (hr : i ∈ e.sched r)
    (hlt : ∀ s < r, i ∉ e.sched s) : ∀ a ≤ walkLen N, S e (r + a) i = { St.init with clk := a, age := a } := by
  intro a
  induction a with
  | zero =>
    intro _
    have h1 : e.conf r i = e.conf 0 i := dormant_conf (fun s _ => T.run.follows s i hi) hlt
    have h2 : S e 0 i = St.init := congrArg Prod.snd (T.run.start_facts i).2
    have h3 : S e r i = S e 0 i := by unfold S shown; rw [h1]
    exact h3.trans h2
  | succ a ih =>
    intro ha
    have hs := ih (by omega)
    have h1 := (timeline_next T hi (T.run.awake_mono (Nat.le_add_right r a) hr)
      (by rw [hs]; rintro (h | h) <;> exact Ph.noConfusion h)
      (by rw [hs]; show a < lastAge N _; unfold lastAge tX; omega)).2.1
    rw [← Nat.add_assoc, h1]
    unfold timelineRound step
    rw [hs]
    show ({ (if a < walkLen N then _ else _ : St × AgentAct (Fin w.D)).1 with age := a + 1 } : St) = _
    rw [ite_eq_left (show a < walkLen N by omega)]

/-- **Every nonfaulty agent wakes** at most `P(N)` rounds after the first good one. -/
theorem timeline_awake (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) :
    i ∈ e.sched (wakeAt e i) ∧ (∀ s < wakeAt e i, i ∉ e.sched s) ∧
      wakeAt e i ≤ firstGoodWake e + walkLen N := by
  have h1 : i ∈ e.sched (firstGoodWake e + (exploSeq N).length) := by
    refine T.run.all_awake_after_first T.conn T.size (fun j hj r hr hlt m hm => ?_) hi
    have hs := timeline_wake T hj hr hlt m (Nat.le_of_lt hm)
    rw [(timeline_next T hj (T.run.awake_mono (Nat.le_add_right r m) hr)
      (by rw [hs]; rintro (h | h) <;> exact Ph.noConfusion h)
      (by rw [hs]; show m < lastAge N _; unfold lastAge tX walkLen; omega)).1]
    unfold timelineRound step
    rw [hs]
    show (if m < walkLen N then _ else _ : St × AgentAct (Fin w.D)).2 = _
    rw [ite_eq_left (show m < walkLen N from hm)]
    show portAct _ _ ((exploSeq N).getD m 0) = _
    rw [List.getD_eq_getElem _ _ hm]
  have hne : {t | i ∈ e.sched t}.Nonempty := ⟨_, h1⟩
  exact ⟨Nat.sInf_mem hne, fun s hs h2 => Nat.notMem_of_lt_sInf hs h2, Nat.sInf_le h1⟩

theorem TimelinePhase.ne_halt {b c : ℕ} {s : St} (hP : TimelinePhase N b c s) : s.ph ≠ .halt ∧ s.ph ≠ .wake := by
  rcases hP with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp | hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ |
    ⟨hp, -⟩ <;> rw [hp] <;> exact ⟨by decide, by decide⟩

/-- **The timeline**, from the wake-up to the end of the loop. In the round of age `a ≤ lastAge` the agent
is in its first EXPLO, or in round `c` of block `b` with `a = X_N + b · blockLen + c`, or it declared in such a
round before. -/
theorem timeline_all (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) : ∀ a ≤ lastAge N (lab h i),
    (a ≤ walkLen N ∧ S e (wakeAt e i + a) i = { St.init with clk := a, age := a }) ∨
    (∃ b c, a = tX N + b * blockLen N + c ∧ TimelineAt N b c (S e (wakeAt e i + a) i) ∧
      (S e (wakeAt e i + a) i).ph ≠ .done) ∨
    ∃ b c a0, a0 ≤ a ∧ a0 = tX N + b * blockLen N + c ∧ TimelineAt N b c (S e (wakeAt e i + a) i) ∧
      (S e (wakeAt e i + a) i).ph = .done ∧ S e (wakeAt e i + a0) i = S e (wakeAt e i + a) i := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨hr, hlt, -⟩ := timeline_awake T hi
  have new : ∀ a b c, a = tX N + b * blockLen N + c → TimelineAt N b c (S e (wakeAt e i + a) i) →
      (∃ b c, a = tX N + b * blockLen N + c ∧ TimelineAt N b c (S e (wakeAt e i + a) i) ∧
        (S e (wakeAt e i + a) i).ph ≠ .done) ∨
      ∃ b c a0, a0 ≤ a ∧ a0 = tX N + b * blockLen N + c ∧ TimelineAt N b c (S e (wakeAt e i + a) i) ∧
        (S e (wakeAt e i + a) i).ph = .done ∧ S e (wakeAt e i + a0) i = S e (wakeAt e i + a) i := by
    intro a b c h1 h2
    by_cases hd : (S e (wakeAt e i + a) i).ph = .done
    · exact Or.inr ⟨b, c, a, le_rfl, h1, h2, hd, rfl⟩
    · exact Or.inl ⟨b, c, h1, h2, hd⟩
  intro a
  induction a with
  | zero => intro _; exact Or.inl ⟨Nat.zero_le _, timeline_wake T hi hr hlt 0 (Nat.zero_le _)⟩
  | succ a ih =>
    intro ha
    by_cases hw : a + 1 ≤ walkLen N
    · exact Or.inl ⟨hw, timeline_wake T hi hr hlt _ hw⟩
    refine Or.inr ?_
    have hon := T.run.awake_mono (Nat.le_add_right (wakeAt e i) a) hr
    rcases ih (by omega) with ⟨h1, h2⟩ | ⟨b, c, h1, h2, h3⟩ | ⟨b, c, a0, h1, h2, h3, h4, h5⟩
    · have ha' : a = walkLen N := by omega
      refine new (a + 1) 0 0 (by omega) ?_
      have h3 := (timeline_next T hi hon (by rw [h2]; rintro (h | h) <;> exact Ph.noConfusion h)
        (by rw [h2]; show a < _; omega)).2.1
      have h4 : (timelineRound h e (wakeAt e i + a) i).1 =
          startBlock (lab h i) 0 (S e (wakeAt e i + a) i) := by
        unfold timelineRound step
        rw [h2]
        show (if a < walkLen N then _ else _ : St × AgentAct (Fin w.D)).1 = _
        rw [ite_eq_right (show ¬ a < walkLen N by omega)]
      rw [← Nat.add_assoc, h3, h4]
      refine ⟨?_, by omega, (timeline_startGroup 0 false _).with_age⟩
      rw [h2]; show a + 1 = _; omega
    · have hnf : ¬ (S e (wakeAt e i + a) i).final := by
        rintro (h | h)
        · exact h3 h
        · exact h2.2.2.ne_halt.1 h
      have hage : (S e (wakeAt e i + a) i).age = a := h2.1.trans h1.symm
      have h4 := (timeline_next T hi hon hnf (by rw [hage]; omega)).2.1
      rcases timeline_step (D := w.D) (d := w.G.degree (agentPosition e (wakeAt e i + a) i))
        (arr := (PortGraph.mask w.G).rev (agentPosition e (wakeAt e i + a) i))
        (ob := obs N (lab h i) (others e (wakeAt e i + a) i) (S e (wakeAt e i + a) i)) (l := lab h i) h2 h3
        with ⟨h5, h6, -⟩ | ⟨h5, h6, h7⟩
      · refine new (a + 1) b (c + 1) (by omega) ?_
        rw [← Nat.add_assoc, h4]
        exact ⟨by show _ + 1 = _; omega, h5, h6.with_age⟩
      · have h8 : a + 1 = tX N + (b + 1) * blockLen N + 0 := by rw [Nat.add_mul, Nat.one_mul]; omega
        refine new (a + 1) (b + 1) 0 h8 ?_
        rw [← Nat.add_assoc, h4]
        refine ⟨by show _ + 1 = _; omega, by omega, TimelinePhase.with_age ?_⟩
        change (timelineRound h e (wakeAt e i + a) i).1 = _ at h7
        rw [h7]
        exact timeline_startGroup (b + 1) false _
    · right
      have h6 := (final_stays T hi (Or.inl h4) (wakeAt e i + (a + 1)) (by omega)).1
      refine ⟨b, c, a0, by omega, h2, ?_, ?_, ?_⟩
      · rw [h6]; exact h3
      · rw [h6]; exact h4
      · rw [h6]; exact h5

/-- after the loop an agent has stopped -/
theorem timeline_over (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ}
    (ht : wakeAt e i + lastAge N (lab h i) < t) : (S e t i).final := by
  have hc := codeLen_eq (lab h i)
  obtain ⟨n1, -⟩ := timeline_numbers N
  obtain ⟨hr, -⟩ := timeline_awake T hi
  have key : (S e (wakeAt e i + lastAge N (lab h i) + 1) i).final := by
    by_cases hf : (S e (wakeAt e i + lastAge N (lab h i)) i).final
    · rw [(final_stays T hi hf _ (Nat.le_succ _)).1]; exact hf
    · have hage : (S e (wakeAt e i + lastAge N (lab h i)) i).age = lastAge N (lab h i) := by
        rcases timeline_all T hi _ le_rfl with ⟨h1, -⟩ | ⟨b, c, h1, h2, h3⟩ | ⟨b, c, a0, -, -, -, h4, -⟩
        · unfold lastAge at h1; omega
        · exact h2.1.trans h1.symm
        · exact absurd (Or.inl h4) hf
      have h1 := step_awake (T.run.follows _ i hi)
        (T.run.awake_mono (Nat.le_add_right (wakeAt e i) (lastAge N (lab h i))) hr)
      have h2 : S e (wakeAt e i + lastAge N (lab h i) + 1) i = _ := congrArg Prod.snd h1.2
      rw [h2, timeline_decision T hi]
      unfold act
      rw [ite_eq_right hf, ite_eq_left hage.ge]
      exact Or.inr rfl
  rw [(final_stays T hi key t ht).1]; exact key

/-- **Every round of an agent in the loop** is round `c` of some block `b`. -/
theorem timeline_locate (T : Team N f h e F) {i : Ag N k} (hi : i ∉ F) {t : ℕ}
    (hw : (S e t i).ph ≠ .wake) (hf : ¬ (S e t i).final) :
    ∃ b c, t = blockStart e i b + c ∧ TimelineAt N b c (S e t i) := by
  have h1 : wakeAt e i ≤ t := by
    by_contra hn
    have h2 := (T.run.dormant_facts hi ((timeline_awake T hi).2.1 t (by omega))).2
    exact hw (by rw [show S e t i = St.init from congrArg Prod.snd h2]; rfl)
  have h2 : t ≤ wakeAt e i + lastAge N (lab h i) := by
    by_contra hn
    exact hf (timeline_over T hi (by omega))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases timeline_all T hi a (by omega) with ⟨-, h3⟩ | ⟨b, c, h3, h4, -⟩ | ⟨b, c, a0, -, -, -, h4, -⟩
  · exact absurd (by rw [h3]; rfl) hw
  · exact ⟨b, c, by unfold blockStart; omega, h4⟩
  · exact absurd (Or.inl h4) hf

/-- the first round of a block -/
theorem TimelinePhase.at_zero {b : ℕ} {s : St} (hP : TimelinePhase N b 0 s) :
    s.ph = .group ∧ s.clk = 0 ∧ s.h2 = false := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  rcases hP with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · refine ⟨hp, by omega, ?_⟩
    cases hh : s.h2 with
    | false => rfl
    | true =>
      have : timelineOff N s.h2 = halfLen N := by rw [hh]; rfl
      omega
  all_goals omega

/-- the last round of a block, unless the agent declared -/
theorem TimelinePhase.at_last {b : ℕ} {s : St} (hP : TimelinePhase N b (blockLen N - 1) s) :
    s.ph = .idle ∧ s.h2 = true := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ho : timelineOff N s.h2 ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
  rcases hP with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · have := hG.lt; omega
  · omega
  · have := hM.le; omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hp, hh⟩
  · omega

theorem timeline_lastAge {l b c : ℕ} (hb : b < 3 * codeLen l) (hc : c < blockLen N) :
    tX N + b * blockLen N + c < lastAge N l := by
  have h1 : (b + 1) * blockLen N ≤ 3 * codeLen l * blockLen N := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold lastAge; omega

/-- **The timeline of a block** that has started: every round of the block, unless the agent declared in
it before. -/
theorem timeline_block (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {c : ℕ} (hc : c < blockLen N) :
    (TimelineAt N b c (S e (blockStart e i b + c) i) ∧ (S e (blockStart e i b + c) i).ph ≠ .done) ∨
    ((S e (blockStart e i b + c) i).ph = .done ∧ ∃ c0 ≤ c, TimelineAt N b c0 (S e (blockStart e i b + c) i) ∧
      S e (blockStart e i b + c0) i = S e (blockStart e i b + c) i) := by
  have hF := T.notMem hi
  obtain ⟨hb, hs, -⟩ := hS i hi
  have ht : blockStart e i b + c = wakeAt e i + (tX N + b * blockLen N + c) := by unfold blockStart; omega
  rw [ht]
  rcases timeline_all T hF _ (timeline_lastAge hb hc).le with
    ⟨h1, -⟩ | ⟨b', c', h1, h2, h3⟩ | ⟨b', c', a0, h1, h2, h3, h4, h5⟩
  · unfold tX at h1; omega
  · obtain ⟨rfl, rfl⟩ := timeline_unique hc h2.2.1 h1
    exact Or.inl ⟨h2, h3⟩
  · refine Or.inr ⟨h4, ?_⟩
    have h6 : tX N + b * blockLen N ≤ a0 := by
      by_contra hn
      have h7 := (final_stays T hF (t := wakeAt e i + a0) (Or.inl (by rw [h5]; exact h4))
        (blockStart e i b) (by unfold blockStart; omega)).1
      rw [h7, h5, h4] at hs
      exact Ph.noConfusion hs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h6
    obtain ⟨rfl, rfl⟩ := timeline_unique (N := N) (b := b) (c := d) (b' := b') (c' := c') (by omega) h3.2.1
      (by omega)
    refine ⟨d, by omega, h3, ?_⟩
    rw [← h5]; congr 1; unfold blockStart; omega

/-- **Before CHECK-GATHERING nobody has declared**: the agent is active and in the loop. -/
theorem timeline_live (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {c : ℕ} (hc : c ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N) :
    TimelineAt N b c (S e (blockStart e i b + c) i) ∧ (S e (blockStart e i b + c) i).ph ≠ .done ∧
      i ∈ e.sched (blockStart e i b + c) ∧ ¬ (S e (blockStart e i b + c) i).final ∧
      (S e (blockStart e i b + c) i).age < lastAge N (lab h i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have hcB : c < blockLen N := by omega
  have key : TimelineAt N b c (S e (blockStart e i b + c) i) ∧ (S e (blockStart e i b + c) i).ph ≠ .done := by
    rcases timeline_block T hS hi hcB with h1 | ⟨h1, c0, h2, h3, -⟩
    · exact h1
    · exfalso
      rcases h3.2.2 with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp | hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ |
        ⟨-, -, -, h4, -⟩
      all_goals first
        | omega
        | exact Ph.noConfusion (h1.symm.trans hp)
  refine ⟨key.1, key.2, T.run.awake_mono (by unfold blockStart; omega) (timeline_awake T (T.notMem hi)).1, ?_, ?_⟩
  · rintro (h | h)
    · exact key.2 h
    · exact key.1.2.2.ne_halt.1 h
  · rw [key.1.1]; exact timeline_lastAge (hS i hi).1 hcB

/-- one round of a block before CHECK-GATHERING -/
theorem timeline_live_next (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {c : ℕ} (hc : c ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N) :
    S e (blockStart e i b + c + 1) i = { (timelineRound h e (blockStart e i b + c) i).1 with
      age := (S e (blockStart e i b + c) i).age + 1 } ∧
    agentPosition e (blockStart e i b + c + 1) i = RetraceWalk.actMove w.G
      (agentPosition e (blockStart e i b + c) i) (timelineRound h e (blockStart e i b + c) i).2 := by
  obtain ⟨-, -, h1, h2, h3⟩ := timeline_live T hS hi hc
  exact (timeline_next T (T.notMem hi) h1 h2 h3).2

/-- **The registers of a block**: `ρ`, `ω` and `γ` keep their values up to state Learning of the second
half. -/
theorem timeline_const (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {c : ℕ} (hc : c ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N)
    (hE : TimelineEarly (S e (blockStart e i b + c) i)) :
    (S e (blockStart e i b + c) i).rho = (S e (blockStart e i b) i).rho ∧
    (S e (blockStart e i b + c) i).om = (S e (blockStart e i b) i).om ∧
    (S e (blockStart e i b + c) i).gam = (S e (blockStart e i b) i).gam := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  induction c with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ c ih =>
    have hc' : c ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N := by omega
    obtain ⟨h1, h2, -⟩ := timeline_live T hS hi hc'
    have h3 := (timeline_live_next T hS hi hc').1
    rw [← Nat.add_assoc, h3] at hE ⊢
    rcases timeline_step (D := w.D) (d := w.G.degree (agentPosition e (blockStart e i b + c) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (blockStart e i b + c) i))
      (ob := obs N (lab h i) (others e (blockStart e i b + c) i) (S e (blockStart e i b + c) i))
      (l := lab h i) h1 h2 with ⟨-, -, h4⟩ | ⟨h4, -⟩
    · obtain ⟨h5, h6, h7, h8⟩ := h4 hE
      obtain ⟨h9, h10, h11⟩ := ih hc' h5
      exact ⟨h6.trans h9, h7.trans h10, h8.trans h11⟩
    · omega

/-- **The start of a block**: lines 8-11 of Algorithm 3, applied to the last state before it. -/
theorem timeline_start (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i) :
    ∃ s a, S e (blockStart e i b) i = { startBlock (lab h i) b s with age := a } ∧
      (b = 0 → s.gam = 1) ∧ ∀ b', b = b' + 1 → s = S e (blockEnd e i b') i := by
  have hF := T.notMem hi
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨hb, hs, -⟩ := hS i hi
  obtain ⟨hr, hlt, -⟩ := timeline_awake T hF
  rcases b with _ | b'
  · have h2 := timeline_wake T hF hr hlt (walkLen N) le_rfl
    refine ⟨S e (wakeAt e i + walkLen N) i, walkLen N + 1, ?_, fun _ => by rw [h2]; rfl,
      fun b' hb' => by omega⟩
    have h3 := (timeline_next T hF (T.run.awake_mono (Nat.le_add_right _ (walkLen N)) hr)
      (by rw [h2]; rintro (h | h) <;> exact Ph.noConfusion h)
      (by rw [h2]; show walkLen N < lastAge N _; unfold lastAge; omega)).2.1
    have h4 : (timelineRound h e (wakeAt e i + walkLen N) i).1 =
        startBlock (lab h i) 0 (S e (wakeAt e i + walkLen N) i) := by
      unfold timelineRound step
      rw [h2]
      show (if walkLen N < walkLen N then _ else _ : St × AgentAct (Fin w.D)).1 = _
      rw [ite_eq_right (Nat.lt_irrefl _)]
    have h5 : blockStart e i 0 = wakeAt e i + walkLen N + 1 := by unfold blockStart; omega
    rw [h5, h3, h4, h2]
  · have h1 : tX N + b' * blockLen N + (blockLen N - 1) < lastAge N (lab h i) :=
      timeline_lastAge (by omega) (by omega)
    have h2 : blockEnd e i b' = wakeAt e i + (tX N + b' * blockLen N + (blockLen N - 1)) := by
      unfold blockEnd blockStart; omega
    have h3 : blockStart e i (b' + 1) = blockEnd e i b' + 1 := by
      unfold blockEnd blockStart; rw [Nat.add_mul, Nat.one_mul]; omega
    have hnf : ¬ (S e (blockEnd e i b') i).final := fun hf => by
      have h4 := (final_stays T hF hf (blockStart e i (b' + 1)) (by omega)).1
      rw [← h4] at hf
      rcases hf with hf | hf <;> exact Ph.noConfusion (hs.symm.trans hf)
    refine ⟨S e (blockEnd e i b') i, (S e (blockEnd e i b') i).age + 1, ?_, fun h => by omega,
      fun b1 hb1 => by rw [Nat.succ.inj hb1]⟩
    rw [h3]
    rcases timeline_all T hF _ h1.le with ⟨h4, -⟩ | ⟨b1, c1, h4, h5, h6⟩ | ⟨b1, c1, a0, -, -, -, h4, -⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := timeline_unique (by omega) h5.2.1 h4
      rw [← h2] at h5 h6
      have h7 := (timeline_next T hF (T.run.awake_mono (by omega) hr) hnf (by rw [h5.1]; exact h1)).2.1
      rcases timeline_step (D := w.D) (d := w.G.degree (agentPosition e (blockEnd e i b') i))
        (arr := (PortGraph.mask w.G).rev (agentPosition e (blockEnd e i b') i))
        (ob := obs N (lab h i) (others e (blockEnd e i b') i) (S e (blockEnd e i b') i))
        (l := lab h i) h5 h6 with ⟨h8, -⟩ | ⟨-, -, h8⟩
      · omega
      · change (timelineRound h e (blockEnd e i b') i).1 = _ at h8
        rw [h7, h8]
    · rw [← h2] at h4; exact absurd (Or.inl h4) hnf

/-- **Lemma 4.1 (p. 29)** -/
theorem timeline_lemma41 : Lemma41 := by
  intro N k f w h e F T
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  refine ⟨fun i hi => ⟨?_, (timeline_awake T (T.notMem hi)).2.2⟩, fun i hi => ?_, fun b hS hb hd i hi => ?_⟩
  · by_contra hn
    exact (first_good_wake T.run.wake).2 _ (by omega) i hi (timeline_awake T (T.notMem hi)).1
  · have h0 : 0 < 3 * codeLen (lab h i) := by rw [codeLen_eq]; omega
    have h1 : blockStart e i 0 = wakeAt e i + (tX N + 0 * blockLen N + 0) := by unfold blockStart; omega
    refine ⟨h0, ?_⟩
    rw [h1]
    have hB : 0 < blockLen N := by omega
    rcases timeline_all T (T.notMem hi) _ (timeline_lastAge h0 hB).le with
      ⟨h2, -⟩ | ⟨b, c, h2, h3, -⟩ | ⟨b, c, a0, h2, h3, h4, h5, -⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := timeline_unique hB h3.2.1 h2
      exact h3.2.2.at_zero
    · obtain ⟨rfl, rfl⟩ := timeline_unique (N := N) (b := 0) (c := 0) (b' := b) (c' := c) hB h4.2.1 (by omega)
      exact h4.2.2.at_zero
  · have hF := T.notMem hi
    refine ⟨hb i hi, ?_⟩
    have h1 : tX N + b * blockLen N + (blockLen N - 1) < lastAge N (lab h i) :=
      timeline_lastAge (hS i hi).1 (by omega)
    have h3 : blockStart e i (b + 1) = blockEnd e i b + 1 := by
      unfold blockEnd blockStart; rw [Nat.add_mul, Nat.one_mul]; omega
    rcases timeline_block T hS hi (c := blockLen N - 1) (by omega) with ⟨h4, h5⟩ | ⟨h4, -⟩
    · have h6 := (timeline_next T hF (t := blockEnd e i b)
        (T.run.awake_mono (by unfold blockEnd blockStart; omega) (timeline_awake T hF).1)
        (by rintro (h | h)
            · exact h5 h
            · exact h4.2.2.ne_halt.1 h) (by show (S e (blockStart e i b + (blockLen N - 1)) i).age < _
                                            rw [h4.1]; exact h1)).2.1
      rcases timeline_step (D := w.D) (d := w.G.degree (agentPosition e (blockEnd e i b) i))
        (arr := (PortGraph.mask w.G).rev (agentPosition e (blockEnd e i b) i))
        (ob := obs N (lab h i) (others e (blockEnd e i b) i) (S e (blockEnd e i b) i))
        (l := lab h i) h4 h5 with ⟨h8, -⟩ | ⟨-, -, h8⟩
      · omega
      · change (timelineRound h e (blockEnd e i b) i).1 = _ at h8
        rw [h3, h6, h8]
        exact ⟨rfl, rfl, rfl⟩
    · exact absurd h4 (hd i hi)

/-- **The registers between blocks** -/
theorem timeline_registers : Registers := by
  intro N k f w h e F T b hS i hi
  obtain ⟨s, a, h1, h2, h3⟩ := timeline_start T hS hi
  rw [h1]
  refine ⟨fun hb => ?_, fun hb => ?_, fun b' hb' => ?_⟩
  · unfold startBlock; rw [ite_eq_left hb]; exact ⟨rfl, rfl⟩
  · refine Eq.trans ?_ (h2 hb)
    unfold startBlock; split_ifs <;> rfl
  · rw [← h3 b' hb']
    refine ⟨by unfold startBlock; split_ifs <;> rfl, fun hb => ?_⟩
    unfold startBlock; rw [ite_eq_right hb]; exact ⟨rfl, rfl⟩

/-! ## G. The timeline of a half: GROUP, Build-up, MERGE -/

/-- the number of agents in phase Process at the node of `i` -/
noncomputable def timelineMeet (e : Run N k w) (t : ℕ) (i : Ag N k) : ℕ :=
  cnt e t (agentPosition e t i) fun y => y.2.ph = .group

theorem timelineMeet_eq {t : ℕ} {i : Ag N k} (hp : (S e t i).ph = .group) (l : ℕ) (s : St) :
    (obs N l (others e t i) s).inGroup + 1 = timelineMeet e t i := by
  classical
  unfold timelineMeet cnt
  rw [← cons_others, Multiset.filter_cons_of_pos (p := fun y : Option ℕ × St => y.2.ph = .group) _ hp,
    Multiset.card_cons]
  simp only [obs, num]

/-- **The first `groupLen` rounds of a half are phase Process**, with the clock of the agent. -/
theorem timeline_group (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) {r : ℕ} (hr : r < groupLen N) :
    (S e (halfStart e i b hf + r) i).ph = .group ∧ (S e (halfStart e i b hf + r) i).clk = r ∧
      (S e (halfStart e i b hf + r) i).h2 = hf ∧ TimelineGroup N (S e (halfStart e i b hf + r) i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ht : halfStart e i b hf + r = blockStart e i b + (timelineOff N hf + r) := by
    show blockStart e i b + timelineOff N hf + r = _; omega
  have hof : timelineOff N false = 0 := rfl
  have hot : timelineOff N true = halfLen N := rfl
  have ho : ∀ x, timelineOff N x ≤ halfLen N := by
    intro x; cases x <;> omega
  have := ho hf
  obtain ⟨h1, h2, -⟩ := timeline_live T hS hi (c := timelineOff N hf + r) (by omega)
  rw [ht]
  generalize S e (blockStart e i b + (timelineOff N hf + r)) i = s at h1 h2
  rcases h1.2.2 with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · have := hG.lt
    have h3 : s.h2 = hf := by
      cases h4 : s.h2 <;> cases h5 : hf <;> first | rfl | (rw [h4, h5] at hc; omega)
    exact ⟨hp, by rw [h3] at hc; omega, h3, hG⟩
  · exfalso; cases h6 : s.h2 <;> cases h7 : hf <;> rw [h6, h7] at hc <;> omega
  · have := hM.le
    exfalso; cases h6 : s.h2 <;> cases h7 : hf <;> rw [h6, h7] at hc <;> omega
  · exfalso; cases h7 : hf <;> rw [h7] at h1 h2 <;> omega
  all_goals omega

/-- **Then Build-up begins.** -/
theorem timeline_build (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) :
    (S e (halfStart e i b hf + groupLen N) i).ph = .build ∧ (S e (halfStart e i b hf + groupLen N) i).clk = 0 ∧
      (S e (halfStart e i b hf + groupLen N) i).h2 = hf ∧
      (S e (halfStart e i b hf + groupLen N) i).bclk < groupLen N ∧
      (S e (halfStart e i b hf + groupLen N) i).blen ≤ (S e (halfStart e i b hf + groupLen N) i).bclk := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ht : halfStart e i b hf + groupLen N = blockStart e i b + (timelineOff N hf + groupLen N) := by
    show blockStart e i b + timelineOff N hf + _ = _; omega
  have hof : timelineOff N false = 0 := rfl
  have hot : timelineOff N true = halfLen N := rfl
  have ho : ∀ x, timelineOff N x ≤ halfLen N := by
    intro x; cases x <;> omega
  have := ho hf
  obtain ⟨h1, h2, -⟩ := timeline_live T hS hi (c := timelineOff N hf + groupLen N) (by omega)
  rw [ht]
  generalize S e (blockStart e i b + (timelineOff N hf + groupLen N)) i = s at h1 h2
  rcases h1.2.2 with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · have := hG.lt
    exfalso; cases h6 : s.h2 <;> cases h7 : hf <;> rw [h6, h7] at hc <;> omega
  · have h6 : s.h2 = hf := by
      cases h7 : s.h2 <;> cases h8 : hf <;> first | rfl | (rw [h7, h8] at hc; omega)
    exact ⟨hp, by rw [h6] at hc; omega, h6, h2, h4⟩
  · have := hM.le
    exfalso; cases h6 : s.h2 <;> cases h7 : hf <;> rw [h6, h7] at hc <;> omega
  · exfalso; cases h7 : hf <;> rw [h7] at h1 h2 <;> omega
  all_goals omega

/-- **The timeline of one half.** `κ` is the last round of phase Process with the largest number `C` of
agents in phase Process on the node of `i`; `ℓ` is the last round of MERGE. With `r` rounds since the start of
the half, of Build-up and of MERGE: the phase, the clock, the half, the state and the node of `i`. -/
structure TimelineHalf (e : Run N k w) (i : Ag N k) (b : ℕ) (hf : Bool) (κ ℓ C : ℕ) : Prop where
  κ_lt : κ < groupLen N
  ℓ_ge : goAt N + tX N ≤ ℓ
  ℓ_le : ℓ ≤ syncAt N + shift N
  /-- phase Process: the agent has made `st.length` moves of EXPLO from the node of the half -/
  group : ∀ r < groupLen N, let s := S e (halfStart e i b hf + r) i
    s.ph = .group ∧ s.clk = r ∧ s.h2 = hf ∧ TimelineGroup N s ∧
      TimelineOn w N (agentPosition e (halfStart e i b hf) i) (agentPosition e (halfStart e i b hf + r) i) s.st
  /-- `C` agents met in round `κ`, at most `C` before and fewer after it -/
  best : timelineMeet e (halfStart e i b hf + κ) i = C ∧ ∀ r < groupLen N,
    timelineMeet e (halfStart e i b hf + r) i ≤ C ∧ (κ < r → timelineMeet e (halfStart e i b hf + r) i < C)
  /-- Build-up -/
  build : ∀ r ≤ κ, let s := S e (halfStart e i b hf + groupLen N + r) i
    s.ph = .build ∧ s.clk = r ∧ s.h2 = hf ∧ s.bclk = κ ∧ s.cnt = C ∧
      TimelineOn w N (agentPosition e (halfStart e i b hf) i)
        (agentPosition e (halfStart e i b hf + groupLen N + r) i) s.st
  /-- MERGE begins on the node of the largest meeting -/
  meet : agentPosition e (halfStart e i b hf + groupLen N + κ + 1) i =
    agentPosition e (halfStart e i b hf + κ) i
  /-- MERGE: the agent has made `st.length` moves of EXPLO from that node -/
  merge : ∀ r ≤ ℓ, let s := S e (halfStart e i b hf + groupLen N + κ + 1 + r) i
    s.ph = .merge ∧ s.clk = r ∧ s.h2 = hf ∧ s.bclk = κ ∧ s.cnt = C ∧ TimelineMerge N s ∧
      TimelineOn w N (agentPosition e (halfStart e i b hf + κ) i)
        (agentPosition e (halfStart e i b hf + groupLen N + κ + 1 + r) i) s.st
  /-- the round after MERGE -/
  left : Left N b hf (S e (halfStart e i b hf + groupLen N + κ + 1 + ℓ + 1) i) ∧
    (S e (halfStart e i b hf + groupLen N + κ + 1 + ℓ + 1) i).st = [] ∧
    agentPosition e (halfStart e i b hf + groupLen N + κ + 1 + ℓ + 1) i =
      agentPosition e (halfStart e i b hf + groupLen N + κ + 1 + ℓ) i

/-- **Every half of a started block has this timeline**, whatever the other agents do and show. -/
theorem timeline_half (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) : ∃ κ ℓ C, TimelineHalf e i b hf κ ℓ C := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
  set H := halfStart e i b hf with hH
  have hHt : ∀ r, H + r = blockStart e i b + (timelineOff N hf + r) := fun r => by
    show blockStart e i b + timelineOff N hf + r = _; omega
  set v := agentPosition e H i with hv
  -- one round, for a clock before the end of the half
  have next : ∀ r, r ≤ groupLen N + goAt N + 2 + 3 * learnWin N →
      S e (H + r + 1) i = { (timelineRound h e (H + r) i).1 with age := (S e (H + r) i).age + 1 } ∧
      agentPosition e (H + r + 1) i = RetraceWalk.actMove w.G (agentPosition e (H + r) i)
        (timelineRound h e (H + r) i).2 := fun r hr => by
    have := timeline_live_next T hS hi (c := timelineOff N hf + r) (by omega)
    rw [← hHt r] at this
    exact this
  -- phase Process
  have G := fun r (hr : r < groupLen N) => timeline_group T hS hi hf hr
  have gstep : ∀ r < groupLen N,
      let s := S e (H + r) i
      let s' := S e (H + r + 1) i
      let m := timelineMeet e (H + r) i
      (TimelineOn w N v (agentPosition e (H + r) i) s.st →
        TimelineOn w N v (agentPosition e (H + r + 1) i) s'.st) ∧
      s'.cnt = max s.cnt m ∧ (if s.cnt ≤ m then s'.bclk = r ∧ s'.blen = s.st.length
        else s'.bclk = s.bclk ∧ s'.blen = s.blen) := by
    intro r hr s s' m
    obtain ⟨g1, g2, g3, g4⟩ := G r hr
    obtain ⟨a1, a2⟩ := next r (by omega)
    have hm : (obs N (lab h i) (others e (H + r) i) (S e (H + r) i)).inGroup + 1 = m := timelineMeet_eq g1 _ _
    have hR : timelineRound h e (H + r) i = groupStep N w.D (w.G.degree (agentPosition e (H + r) i))
        ((PortGraph.mask w.G).rev (agentPosition e (H + r) i))
        (obs N (lab h i) (others e (H + r) i) (S e (H + r) i)) (S e (H + r) i) := timeline_step_group g1
    obtain ⟨b1, b2, b3, -, b5, -⟩ := timeline_groupStep (D := w.D)
      (d := w.G.degree (agentPosition e (H + r) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (H + r) i))
      (ob := obs N (lab h i) (others e (H + r) i) (S e (H + r) i)) g4
    rw [← hR] at b2 b3 b5
    rw [hm, g2] at b5
    refine ⟨fun hO => ?_, ?_, ?_⟩
    · have := hO.move b1
      rw [← b2, ← a2, ← b3] at this
      show TimelineOn w N v _ (S e (H + r + 1) i).st
      rw [a1]; exact this
    · show (S e (H + r + 1) i).cnt = _
      rw [a1]; exact b5.1
    · show if _ then (S e (H + r + 1) i).bclk = _ ∧ (S e (H + r + 1) i).blen = _
        else (S e (H + r + 1) i).bclk = _ ∧ (S e (H + r + 1) i).blen = _
      rw [a1]; exact b5.2
  have h0 : 0 < groupLen N := by omega
  have G0 := G 0 h0
  have hnil : (S e H i).st = [] := by
    have := G0.2.2.2.len
    rw [G0.2.1] at this
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 this)
  have gon : ∀ r ≤ groupLen N, TimelineOn w N v (agentPosition e (H + r) i) (S e (H + r) i).st := by
    intro r
    induction r with
    | zero => intro _; show TimelineOn w N v v (S e H i).st; rw [hnil]; exact timelineOn_nil v
    | succ r ih => intro hr; exact (gstep r hr).1 (ih (by omega))
  have grec : ∀ r ≤ groupLen N, 0 < r → let s := S e (H + r) i
      s.bclk < r ∧ s.cnt = timelineMeet e (H + s.bclk) i ∧ s.blen = (S e (H + s.bclk) i).st.length ∧
      ∀ q < r, timelineMeet e (H + q) i ≤ s.cnt ∧ (s.bclk < q → timelineMeet e (H + q) i < s.cnt) := by
    intro r
    induction r with
    | zero => intro _ h1; exact absurd h1 (Nat.lt_irrefl 0)
    | succ r ih =>
      intro hr _ s
      obtain ⟨-, a1, a2⟩ := gstep r hr
      change s.cnt = _ at a1
      change if _ then s.bclk = _ ∧ s.blen = _ else s.bclk = _ ∧ s.blen = _ at a2
      by_cases hc : (S e (H + r) i).cnt ≤ timelineMeet e (H + r) i
      · rw [ite_eq_left hc] at a2
        rw [max_eq_right hc] at a1
        refine ⟨by omega, by rw [a1, a2.1], by rw [a2.2, a2.1], fun q hq => ⟨?_, fun h1 => by omega⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h1 | rfl
        · have := ((ih (by omega) (by omega)).2.2.2 q h1).1
          omega
        · exact a1.ge
      · rw [ite_eq_right hc] at a2
        rw [max_eq_left (by omega)] at a1
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | h1
          · exact absurd (by rw [(G0.2.2.2.zero G0.2.1).1]; exact Nat.zero_le _) hc
          · exact h1
        obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) hr0
        refine ⟨by omega, by rw [a1, a2.1]; exact i2, by rw [a2.2, a2.1]; exact i3, fun q hq => ?_⟩
        rw [a1, a2.1]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h1 | rfl
        · exact i4 q h1
        · exact ⟨by omega, fun _ => by omega⟩
  -- Build-up
  obtain ⟨u1, u2, u3, u4, u5⟩ := timeline_build T hS hi hf
  obtain ⟨-, r2, r3, r4⟩ := grec _ le_rfl h0
  set κ := (S e (H + groupLen N) i).bclk with hκ
  set C := (S e (H + groupLen N) i).cnt with hC
  set L := (S e (H + groupLen N) i).blen with hL
  have hgO := gon _ le_rfl
  have hst0 : (S e (H + groupLen N) i).st.length = 0 := by
    have hb := (timeline_live T hS hi (c := timelineOff N hf + groupLen N) (by omega)).1.2.2
    rw [← hHt] at hb
    rcases hb with ⟨hp, -⟩ | ⟨-, -, -, -, -, -, h5⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp | hp, -⟩ | ⟨hp, -⟩ |
      ⟨hp, -⟩ | ⟨hp, -⟩
    · exact Ph.noConfusion (u1.symm.trans hp)
    · rw [h5, u2, Nat.zero_min]
    all_goals exact Ph.noConfusion (u1.symm.trans hp)
  have bstep : ∀ r ≤ κ, let s := S e (H + groupLen N + r) i
      s.ph = .build → s.clk = r → s.h2 = hf → s.bclk = κ → s.cnt = C → s.blen = L →
      s.st.length = min r L → TimelineOn w N v (agentPosition e (H + groupLen N + r) i) s.st →
      let s' := S e (H + groupLen N + r + 1) i
      s'.h2 = hf ∧ s'.bclk = κ ∧ s'.cnt = C ∧ s'.blen = L ∧
      if r = κ then s'.ph = .merge ∧ s'.clk = 0 ∧ s'.st = [] ∧ TimelineMerge N s' ∧
        agentPosition e (H + groupLen N + r + 1) i = timelineSpot w N v L
      else s'.ph = .build ∧ s'.clk = r + 1 ∧ s'.st.length = min (r + 1) L ∧
        TimelineOn w N v (agentPosition e (H + groupLen N + r + 1) i) s'.st := by
    intro r hr s c1 c2 c3 c4 c5 c6 c7 c8 s'
    obtain ⟨a1, a2⟩ := next (groupLen N + r) (by omega)
    rw [← Nat.add_assoc] at a1 a2
    have hR : timelineRound h e (H + groupLen N + r) i =
        buildStep N w.D (w.G.degree (agentPosition e (H + groupLen N + r) i))
        ((PortGraph.mask w.G).rev (agentPosition e (H + groupLen N + r) i)) s := timeline_step_build c1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := timeline_buildStep (N := N) (D := w.D)
      (d := w.G.degree (agentPosition e (H + groupLen N + r) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (H + groupLen N + r) i)) (s := s)
      (by omega) (by rw [c2, c6]; exact c7)
    rw [← hR] at b2 b4 b5 b6
    have hO := c8.move b1
    rw [← b2, ← a2] at hO
    have e1 : s' = _ := a1
    obtain ⟨b4, -⟩ := b4
    obtain ⟨b51, b52, b53⟩ := b5
    refine ⟨by rw [e1]; exact b4.trans c3, by rw [e1]; exact b52.trans c4, by rw [e1]; exact b51.trans c5,
      by rw [e1]; exact b53.trans c6, ?_⟩
    rw [c2, c4] at b6
    rw [c2, c6] at b3
    by_cases hh : r = κ
    · rw [ite_eq_left hh] at b6 ⊢
      obtain ⟨d1, d2, d3, ⟨d4, d5, d6, d7, d8⟩, d9⟩ := b6
      refine ⟨by rw [e1]; exact d1, by rw [e1]; exact d2, by rw [e1]; exact d3,
        by rw [e1]; exact ⟨d4, d5, d6, d7, d8⟩, ?_⟩
      have := hO.1
      rw [c2, c6] at this
      rw [c6] at d9
      rw [d9] at this
      exact this
    · rw [ite_eq_right hh] at b6 ⊢
      obtain ⟨d1, d2, d3⟩ := b6
      rw [c2, c6] at hO
      rw [c6] at d3
      refine ⟨by rw [e1]; exact d1.trans c1, by rw [e1]; exact d2, ?_, ?_⟩
      · rw [e1]; show List.length (timelineRound h e (H + groupLen N + r) i).1.st = _
        rw [d3]; exact b3
      · rw [e1]; show TimelineOn w N v _ (timelineRound h e (H + groupLen N + r) i).1.st
        rw [d3]; exact hO
  have B : ∀ r ≤ κ, let s := S e (H + groupLen N + r) i
      s.ph = .build ∧ s.clk = r ∧ s.h2 = hf ∧ s.bclk = κ ∧ s.cnt = C ∧ s.blen = L ∧
      s.st.length = min r L ∧ TimelineOn w N v (agentPosition e (H + groupLen N + r) i) s.st := by
    intro r
    induction r with
    | zero => intro _; exact ⟨u1, u2, u3, rfl, rfl, rfl, by rw [Nat.zero_min]; exact hst0, hgO⟩
    | succ r ih =>
      intro hr
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih (by omega)
      obtain ⟨d1, d2, d3, d4, d5⟩ := bstep r (by omega) c1 c2 c3 c4 c5 c6 c7 c8
      rw [ite_eq_right (by omega)] at d5
      exact ⟨d5.1, d5.2.1, d1, d2, d3, d4, d5.2.2.1, d5.2.2.2⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := B κ le_rfl
  obtain ⟨m1, m2, m3, -, m5⟩ := bstep κ le_rfl c1 c2 c3 c4 c5 c6 c7 c8
  rw [ite_eq_left rfl] at m5
  obtain ⟨m5, m6, m7, m8, m9⟩ := m5
  have hmeet : agentPosition e (H + groupLen N + κ + 1) i = agentPosition e (H + κ) i := by
    rw [m9, r3]; exact (gon κ u4.le).1.symm
  -- MERGE
  set M := H + groupLen N + κ + 1 with hM
  set v' := agentPosition e (H + κ) i with hv'
  let P : ℕ → Prop := fun r => let s := S e (M + r) i
    s.ph = .merge ∧ s.clk = r ∧ s.h2 = hf ∧ s.bclk = κ ∧ s.cnt = C ∧ TimelineMerge N s ∧
      TimelineOn w N v' (agentPosition e (M + r) i) s.st
  have P0 : P 0 := ⟨m5, m6, m1, m2, m3, m8, by
    show TimelineOn w N v' (agentPosition e M i) (S e M i).st
    rw [m7, hmeet]; exact timelineOn_nil _⟩
  have mstep : ∀ r, P r → P (r + 1) ∨ (goAt N + tX N ≤ r ∧
      Left N b hf (S e (M + r + 1) i) ∧ (S e (M + r + 1) i).st = [] ∧
      agentPosition e (M + r + 1) i = agentPosition e (M + r) i) := by
    rintro r ⟨c1, c2, c3, c4, c5, c6, c7⟩
    have hle := c6.le
    rw [c2] at hle
    obtain ⟨a1, a2⟩ := next (groupLen N + κ + 1 + r) (by omega)
    have hMr : H + (groupLen N + κ + 1 + r) = M + r := by omega
    rw [hMr] at a1 a2
    have hR : timelineRound h e (M + r) i = mergeStep N w.D (w.G.degree (agentPosition e (M + r) i))
        ((PortGraph.mask w.G).rev (agentPosition e (M + r) i))
        (obs N (lab h i) (others e (M + r) i) (S e (M + r) i)) (S e (M + r) i) := timeline_step_merge c1
    obtain ⟨b1, b2, b3, b4, b5⟩ := timeline_mergeStep (D := w.D)
      (d := w.G.degree (agentPosition e (M + r) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (M + r) i))
      (ob := obs N (lab h i) (others e (M + r) i) (S e (M + r) i)) c6
    rw [← hR] at b2 b3 b4 b5
    rcases b5 with ⟨-, d1, d2, d3, d4, d5⟩ | ⟨-, d1, d2, d3, ⟨d4, d5, d6, d7, d8⟩⟩
    · right
      rw [c2] at d4
      rw [c3] at d1
      refine ⟨d4, ⟨by rw [a1]; exact d1, by rw [a1]; exact d2, ?_, by rw [a1]; exact b3.1.trans c3⟩,
        by rw [a1]; exact d3, ?_⟩
      · have h1 := (timeline_live T hS hi (c := timelineOff N hf + (groupLen N + κ + 1 + r + 1))
          (by omega)).1.blk_eq.1
        rw [← hHt, show H + (groupLen N + κ + 1 + r + 1) = M + r + 1 by omega] at h1
        exact h1
      · rw [a2, b2, d5]; rfl
    · left
      have hO := c7.move b1
      rw [← b2, ← a2, ← d3] at hO
      show (S e (M + r + 1) i).ph = _ ∧ (S e (M + r + 1) i).clk = _ ∧ (S e (M + r + 1) i).h2 = _ ∧
        (S e (M + r + 1) i).bclk = _ ∧ (S e (M + r + 1) i).cnt = _ ∧ TimelineMerge N (S e (M + r + 1) i) ∧
        TimelineOn w N v' (agentPosition e (M + r + 1) i) (S e (M + r + 1) i).st
      rw [a1]
      exact ⟨d1.trans c1, d2.trans (by rw [c2]), b3.1.trans c3, b4.2.1.trans c4, b4.1.trans c5,
        ⟨d4, d5, d6, d7, d8⟩, hO⟩
  have hend : ∀ m, (∀ r ≤ m, P r) ∨ ∃ ℓ, (∀ r ≤ ℓ, P r) ∧ goAt N + tX N ≤ ℓ ∧
      Left N b hf (S e (M + ℓ + 1) i) ∧ (S e (M + ℓ + 1) i).st = [] ∧
      agentPosition e (M + ℓ + 1) i = agentPosition e (M + ℓ) i := by
    intro m
    induction m with
    | zero => exact Or.inl fun r hr => by rw [Nat.le_zero.1 hr]; exact P0
    | succ m ih =>
      rcases ih with ih | ih
      · rcases mstep m (ih m le_rfl) with h1 | h1
        · refine Or.inl fun r hr => ?_
          rcases Nat.le_succ_iff.1 hr with h2 | rfl
          · exact ih r h2
          · exact h1
        · exact Or.inr ⟨m, ih, h1⟩
      · exact Or.inr ih
  rcases hend (syncAt N + shift N + 1) with h1 | ⟨ℓ, h1, h2, h3⟩
  · obtain ⟨-, c2, -, -, -, c6, -⟩ := h1 _ le_rfl
    have := c6.le
    omega
  · have h4 : ℓ ≤ syncAt N + shift N := by
      obtain ⟨-, c2, -, -, -, c6, -⟩ := h1 _ le_rfl
      have := c6.le
      omega
    refine ⟨κ, ℓ, C, u4, h2, h4, fun r hr => ⟨(G r hr).1, (G r hr).2.1, (G r hr).2.2.1, (G r hr).2.2.2,
      gon r hr.le⟩, ⟨r2.symm, r4⟩, fun r hr => ?_, hmeet, h1, h3⟩
    obtain ⟨c1, c2, c3, c4, c5, -, -, c8⟩ := B r hr
    exact ⟨c1, c2, c3, c4, c5, c8⟩

/-- **At the start of every step of GROUP** the agent is on the node on which the half began. -/
theorem TimelineHalf.home {i : Ag N k} {b κ ℓ C : ℕ} {hf : Bool} (H : TimelineHalf e i b hf κ ℓ C) {r : ℕ}
    (hr : r < groupLen N) (h0 : r % stepLen N ≤ tX N) :
    agentPosition e (halfStart e i b hf + r) i = agentPosition e (halfStart e i b hf) i := by
  obtain ⟨-, g2, -, g4, g5⟩ := H.group r hr
  refine g5.eq_of_nil (List.eq_nil_of_length_eq_zero ?_)
  have hF := g4.fit
  rw [g2] at hF
  cases hs : (S e (halfStart e i b hf + r) i).searcher with
  | true => exact (hF.search hs).start h0
  | false => exact (hF.follow hs).start (by omega)

/-- after MERGE of the first half an agent waits on its node for the second half -/
theorem timeline_wait (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {t : ℕ} (hL : Left N b false (S e t i)) :
    t < halfStart e i b true ∧ ∀ t', t ≤ t' → t' ≤ halfStart e i b true →
      agentPosition e t' i = agentPosition e t i ∧
      (t' < halfStart e i b true → (S e t' i).ph = .idle ∧ (S e t' i).h2 = false) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨l1, -, l3, l4⟩ := hL
  have hH : halfStart e i b true = blockStart e i b + halfLen N := rfl
  have l1 : (S e t i).ph = .idle := l1
  obtain ⟨b', c, h1, h2⟩ := timeline_locate T (T.notMem hi) (t := t) (by rw [l1]; decide)
    (by rintro (h | h) <;> exact Ph.noConfusion (l1.symm.trans h))
  obtain rfl : b' = b := h2.blk_eq.1.symm.trans l3
  have wt : ∀ {c s}, TimelinePhase N b' c s → s.ph = .idle → s.h2 = false → c < halfLen N := by
    intro c s hP a1 a2
    rcases hP with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨hp, -⟩ | ⟨hp | hp, -⟩ | ⟨hp, -⟩ |
      ⟨-, hh, -⟩ | ⟨hp, -⟩
    · exact Ph.noConfusion (a1.symm.trans hp)
    · exact Ph.noConfusion (a1.symm.trans hp)
    · exact Ph.noConfusion (a1.symm.trans hp)
    · exact h2
    all_goals first
      | exact Ph.noConfusion (a1.symm.trans hp)
      | exact Bool.noConfusion (a2.symm.trans hh)
  have hc := wt h2.2.2 l1 l4
  refine ⟨by omega, fun t' ht => ?_⟩
  induction t', ht using Nat.le_induction with
  | base => intro _; exact ⟨rfl, fun _ => ⟨l1, l4⟩⟩
  | succ t' ht ih =>
    intro ht'
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨i2, i3⟩ := i2 (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, t' = blockStart e i b' + d := ⟨t' - blockStart e i b', by omega⟩
    have hd : d ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N := by omega
    obtain ⟨a1, a2⟩ := timeline_live_next T hS hi hd
    have a3 : (timelineRound h e (blockStart e i b' + d) i).2 = .stay :=
      timeline_stay (by rw [i2]; decide) (by rw [i2]; decide) (by rw [i2]; decide) (by rw [i2]; decide)
    refine ⟨by rw [a2, a3]; exact i1, fun h3 => ?_⟩
    have hbc := (timeline_live T hS hi hd).1.blk_eq.2
    rw [a1]
    unfold timelineRound step
    simp only [i2]
    unfold idleStep
    rw [hbc, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨i2, i3⟩

/-- **The clock of a block** -/
theorem timeline_halfClock : HalfClock := by
  intro N k f w h e F T b hS i hi
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  refine ⟨fun hf r hr => ?_, ?_, fun t hL => ?_, ?_⟩
  · obtain ⟨κ, ℓ, C, H⟩ := timeline_half T hS hi hf
    have hrg : r < groupLen N := by omega
    refine ⟨H.home hrg (by rw [Nat.mod_eq_of_lt (by omega)]; omega), (H.group r hrg).1, ?_,
      (H.group r hrg).2.2.1⟩
    have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
    have h1 := (timeline_live T hS hi (c := timelineOff N hf + r) (by omega)).1.blk_eq.1
    rwa [show blockStart e i b + (timelineOff N hf + r) = halfStart e i b hf + r by
      show _ = blockStart e i b + timelineOff N hf + r; omega] at h1
  · exact (timeline_const T hS hi (c := halfLen N) (by omega)
      (Or.inr (Or.inl (timeline_group T hS hi true (r := 0) (by omega)).1))).1
  · obtain ⟨h1, h2⟩ := timeline_wait T hS hi hL
    exact (h2 _ h1.le le_rfl).1
  · obtain ⟨κ, ℓ, C, H⟩ := timeline_half T hS hi true
    exact ⟨_, H.left.1.1, H.left.1.2.2.1⟩

end runs

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
