module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown.Rule

@[expose] public section

/-!
# Weak Byzantine gathering: one agent of the replacement rule in the engine (hub task #7077)

Part P2 of #7072, whose target is `dieudonne36StrictTime` of
`Survey/GatheringGraphs/FaultBudgetRows.lean`. This file proves the five statements for one agent that
`WeakKnown/Rule.lean` (#7076) states.

**The algorithm is ours, not the source's.** [Dieudonne2014Mischief] (D14), Theorem 3.6 (p. 1:10), has
another algorithm, whose printed proof rests on a false lemma (Lemma 3.4, p. 1:9; #7079). The printed
algorithm is NOT FORMALISED. The model is that of D14, p. 1:3. EXPLO is `exploSeq` of
`FaultBudget/Shared.lean`.

**Setting.** `Setting P` (`Rule.lean`): an admitted wake run under weak faults on a connected graph with at
most `P.N` nodes, distinct labels, at most `P.N` agents, and a program that plays the rule with the
parameters `P = (N, D, E, T, s₀, U)`. `R.Live t i`: agent `i` has started the schedule by round `t` and has
played the rule in every round since. The first three theorems do not use `Close` (starts at most `D`
apart). The Byzantine agents are arbitrary.

**Proofs.** `Sound` is an invariant of the state of one agent: in slot `σ`, `k` steps of EXPLO are done by
own clock `start σ + N (D + 1) + 2 + k`, the way back ends by `start σ + N (D + 1) + 2X + 4`, which is before
`due (σ + 1)` (`Par.slot_fits`), and then the slot ends within `N (D + 1)` rounds (`starts_of_le`). `Noted`
says what the agent has noted in the first `J` rounds of a trip. The stack of ports leads back to every
node of the walk (`retrace_push`, `retrace_pop`). For the register, the next state depends on the view
only through the set of labels at the node and the two decisions `Starts` and `Stops` (`rule_view`), and the
state does not change after the horizon.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| invariant of one agent (ours) | `Sound`, `Sound.step`, `Setting.sound` | `Sound` DEFINED; PROVED; `step`: fewer than `N` others at the node; `sound`: nonfaulty, `Live` |
| P2.1, clock and slot (ours) | `clockStatement : ClockStatement` | PROVED; nonfaulty, `Live t` |
| P2.2, the base (ours) | `baseStatement : BaseStatement` | PROVED; nonfaulty, `Live t` (`Live (t + 1)` for the position) |
| P2.3, the trip (ours; EXPLO visits every node) | `tripStatement : TripStatement`, parts `Setting.walk_part`, `Setting.back_part` | PROVED; nonfaulty, mode `walk 0` in round `t`, `Live (t + 2X + 2)` |
| P2.4, wake-up, known size (for the simultaneous start in D14 Thm 3.6, p. 1:10) | `wakeStatement : WakeStatement`, part `KnownRun.first_walk` | PROVED; `KnownRun`, both agents nonfaulty |
| P2.5 = L6, bounded register, known size | `registerStatement : RegisterStatement`, parts `rule_view`, `capped_capped`, `known_frozen` | PROVED; every instance, every agent that has followed the program so far |
| P3 (#7078), D14 Thm 3.6, p. 1:10 | none here | NOT STATED here |
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

/-! ## A. What `look` and `note` keep -/

section keep
variable {l N : ℕ} {c : Coord} {L : Finset ℕ} {s : St}

theorem look_slot : (look l c L s).slot = s.slot := by
  unfold look; split <;> (try split_ifs) <;> rfl

theorem look_cand : (look l c L s).cand = s.cand := by
  unfold look; split <;> (try split_ifs) <;> rfl

theorem look_stack : (look l c L s).stack = s.stack := by
  unfold look; split <;> (try split_ifs) <;> rfl

theorem look_agree : (look l c L s).agree = s.agree := by
  unfold look; split <;> (try split_ifs) <;> rfl

/-- An agent without a host changes only its clock and `last` when it looks. -/
theorem look_none (h : s.host = none) :
    look l c L s = { s with clock := s.clock + 1, last := c.win } := by
  unfold look; rw [h]

theorem look_host_none (h : s.host = none) : (look l c L s).host = none := by
  rw [look_none h]; exact h

theorem look_drops (h : s.host = none) : (look l c L s).drops = s.drops := by
  rw [look_none h]

theorem note_slot : (note N c L s).slot = s.slot := by unfold note; split_ifs <;> rfl

theorem note_stack : (note N c L s).stack = s.stack := by unfold note; split_ifs <;> rfl

theorem note_host : (note N c L s).host = s.host := by unfold note; split_ifs <;> rfl

theorem note_drops : (note N c L s).drops = s.drops := by unfold note; split_ifs <;> rfl

theorem note_agree : (note N c L s).agree = s.agree := by unfold note; split_ifs <;> rfl

/-- An agent without a host that has noted nothing notes the smallest label on offer. -/
theorem note_pos {A : Finset ℕ} (hA : offer N c s.drops L = A) (h1 : s.host = none)
    (h2 : s.cand = none) (h : A.Nonempty) :
    (note N c L s).cand = some (A.min' h, s.stack.length) := by
  subst hA
  unfold note; rw [dite_eq_left ⟨h1, h2, h⟩]

/-- In the other cases nothing is noted. -/
theorem note_neg (h : ¬ (s.host = none ∧ s.cand = none ∧ (offer N c s.drops L).Nonempty)) :
    note N c L s = s := by
  unfold note; rw [dite_eq_right h]

/-- Only an agent without a host has a label noted; `look` and `note` keep this. -/
theorem look_excl (h : s.host = none ∨ s.cand = none) :
    (look l c L s).host = none ∨ (look l c L s).cand = none := by
  rcases h with h | h
  · exact Or.inl (look_host_none h)
  · exact Or.inr (look_cand.trans h)

theorem note_excl (h : s.host = none ∨ s.cand = none) :
    (note N c L s).host = none ∨ (note N c L s).cand = none := by
  by_cases hq : s.host = none ∧ s.cand = none ∧ (offer N c s.drops L).Nonempty
  · exact Or.inl (note_host.trans hq.1)
  · rw [note_neg hq]; exact h

end keep

/-! ## B. The rule, mode by mode -/

section modes
variable {P : Par} {l D d : ℕ} {arr : Fin D → Fin D} {o : Multiset (Option ℕ × St)} {s : St}

theorem rule_idle (hm : s.mode = .idle) : rule P l D d arr o s =
    if Starts P s o then
      if P.Tailed (s.slot + 1) then
        ({ look l (P.coord s.slot) (labelsOf o) s with
            mode := .tail 0, agree := decide (Stops P.N s o) }, .stay)
      else (enter l (P.coord (s.slot + 1)) (look l (P.coord s.slot) (labelsOf o) s), .stay)
    else (look l (P.coord s.slot) (labelsOf o) s, .stay) := by
  unfold rule; dsimp only; rw [hm]

theorem rule_walk_lt {k : ℕ} (hm : s.mode = .walk k) (hk : k < P.U.length) :
    rule P l D d arr o s =
      ({ note P.N (P.coord s.slot) (labelsOf o) (look l (P.coord s.slot) (labelsOf o) s) with
          mode := .walk (k + 1)
          stack := pushOf d arr (portAct D d P.U[k]) ::
            (note P.N (P.coord s.slot) (labelsOf o)
              (look l (P.coord s.slot) (labelsOf o) s)).stack }, portAct D d P.U[k]) := by
  unfold rule; dsimp only; rw [hm]; exact dite_eq_left hk

theorem rule_walk_end {k : ℕ} (hm : s.mode = .walk k) (hk : ¬ k < P.U.length) :
    rule P l D d arr o s =
      ({ note P.N (P.coord s.slot) (labelsOf o) (look l (P.coord s.slot) (labelsOf o) s) with
          mode := .back }, .stay) := by
  unfold rule; dsimp only; rw [hm]; exact dite_eq_right hk

theorem rule_back (hm : s.mode = .back) : rule P l D d arr o s =
    if target s < s.stack.length then
      ({ look l (P.coord s.slot) (labelsOf o) s with stack := s.stack.tail },
        popAct D (s.stack.headD 0))
    else (settle (P.coord s.slot) (look l (P.coord s.slot) (labelsOf o) s), .stay) := by
  unfold rule; dsimp only; rw [hm]
  dsimp only
  unfold target
  rw [look_stack, look_cand]

theorem rule_tail {k : ℕ} (hm : s.mode = .tail k) : rule P l D d arr o s =
    if k < P.E then ({ s with clock := s.clock + 1, mode := .tail (k + 1) }, .stay)
    else (enter l (P.coord (s.slot + 1)) { s with clock := s.clock + 1 }, .stay) := by
  unfold rule; dsimp only; rw [hm]

theorem settle_slot (c : Coord) : (settle c s).slot = s.slot := by unfold settle; split <;> rfl
theorem settle_mode (c : Coord) : (settle c s).mode = .idle := by unfold settle; split <;> rfl
theorem settle_stack (c : Coord) : (settle c s).stack = [] := by unfold settle; split <;> rfl
theorem settle_cand (c : Coord) : (settle c s).cand = none := by
  unfold settle; split
  · assumption
  · rfl

/-- The end condition of a slot holds only from clock `due` on. -/
theorem Starts.due_le (h : Starts P s o) : P.due (s.slot + 1) ≤ s.clock := by
  obtain ⟨θ, h, -⟩ := h
  exact (Finset.mem_Icc.1 h).1.trans (Finset.mem_Icc.1 h).2

/-! ## C. The invariant of one agent -/

/-- what the mode says about the clock, the noted label and the stack -/
def ModeOk (P : Par) (s : St) : Mode → Prop
  | .idle => s.cand = none ∧ s.stack = [] ∧ s.clock ≤ P.due (s.slot + 1) + P.N * (P.D + 1)
  | .walk k => k ≤ P.X ∧ s.stack.length = k ∧ s.clock ≤ P.start s.slot + P.N * (P.D + 1) + 2 + k ∧
      (k = 0 → s.cand = none)
  | .back => s.clock + s.stack.length ≤ P.start s.slot + P.N * (P.D + 1) + 2 + (2 * P.X + 1)
  | .tail k => s.cand = none ∧ s.stack = [] ∧ k ≤ P.E ∧ P.Tailed (s.slot + 1) ∧
      P.due (s.slot + 1) + (k + 1) ≤ s.clock ∧
      s.clock ≤ P.due (s.slot + 1) + P.N * (P.D + 1) + (k + 1)

/-- **The invariant**: the slot has begun, an agent with a host has nothing noted, and the clock, the
noted label and the stack fit the mode. -/
def Sound (P : Par) (s : St) : Prop :=
  P.start s.slot ≤ s.clock ∧ (s.host = none ∨ s.cand = none) ∧ ModeOk P s s.mode

theorem sound_start (P : Par) : Sound P (St.start P.T) := by
  have h0 : P.start 0 = P.T := by
    unfold Par.start; rw [P.due_zero, ite_eq_right (fun h => absurd h.1 (by omega))]; rfl
  refine ⟨h0.le, Or.inl rfl, Nat.zero_le _, rfl, ?_, fun _ => rfl⟩
  show P.T ≤ P.start 0 + _ + 2 + 0
  omega

/-- A slot that begins in time begins in a sound state. -/
theorem sound_enter {c : Coord} (h1 : P.start (s.slot + 1) ≤ s.clock)
    (h2 : s.clock ≤ P.start (s.slot + 1) + P.N * (P.D + 1) + 2) : Sound P (enter l c s) := by
  have h3 := P.slot_fits
  have h4 := P.due_succ (s.slot + 1)
  refine ⟨h1, Or.inr rfl, ?_⟩
  unfold enter
  dsimp only
  generalize (if c.first = true then if c.Matches l then some l else none else s.host) = g
  cases c.waits g
  · exact ⟨Nat.zero_le _, rfl, h2, fun _ => rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    show s.clock ≤ P.due (s.slot + 1 + 1) + _
    omega

/-- **The rule keeps the invariant**, whatever the others show, if there are fewer than `N` others. -/
theorem Sound.step (h : Sound P s) (ho : o.card < P.N) : Sound P (rule P l D d arr o s).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf := P.slot_fits
  have hd := P.due_succ s.slot
  rcases hm : s.mode with _ | k | _ | k <;> rw [hm] at h3
  · obtain ⟨a, b, c⟩ := h3
    rw [rule_idle hm]
    split_ifs with hs ht
    · have := hs.due_le
      refine ⟨?_, look_excl h2, look_cand.trans a, look_stack.trans b, Nat.zero_le _, ?_, ?_, ?_⟩ <;>
        dsimp only <;> simp only [look_slot, look_clock]
      · omega
      · exact ht
      · omega
      · omega
    · have := hs.due_le
      have e : P.start (s.slot + 1) = P.due (s.slot + 1) := by
        unfold Par.start; rw [ite_eq_right ht]; rfl
      apply sound_enter <;> rw [look_slot, look_clock] <;> omega
    · have hc : s.clock < P.due (s.slot + 1) + P.N * (P.D + 1) := by
        by_contra hc; exact hs (starts_of_le ho (not_lt.1 hc))
      have hm' : (look l (P.coord s.slot) (labelsOf o) s).mode = .idle := by
        rw [← hm]; unfold look; split <;> (try split_ifs) <;> rfl
      refine ⟨?_, look_excl h2, ?_⟩
      · rw [look_slot, look_clock]; omega
      · dsimp only
        rw [hm']
        refine ⟨look_cand.trans a, look_stack.trans b, ?_⟩
        rw [look_slot, look_clock]; omega
  · obtain ⟨a, b, c, -⟩ := h3
    by_cases hk : k < P.U.length
    · rw [rule_walk_lt hm hk]
      refine ⟨?_, note_excl (look_excl h2), hk, ?_, ?_, fun h => absurd h (Nat.succ_ne_zero k)⟩ <;> dsimp only <;>
        simp only [note_slot, look_slot, note_clock, look_clock, note_stack, look_stack,
          List.length_cons] <;> omega
    · rw [rule_walk_end hm hk]
      have hk' : k = P.X := le_antisymm a (not_lt.1 hk)
      refine ⟨?_, note_excl (look_excl h2), ?_⟩
      · dsimp only; simp only [note_slot, look_slot, note_clock, look_clock]; omega
      · show (note _ _ _ _).clock + (note _ _ _ _).stack.length ≤
          P.start (note _ _ _ _).slot + _ + 2 + _
        simp only [note_slot, look_slot, note_clock, look_clock, note_stack, look_stack]; omega
  · have h3' : s.clock + s.stack.length ≤ P.start s.slot + P.N * (P.D + 1) + 2 + (2 * P.X + 1) := h3
    rw [rule_back hm]
    split_ifs with ht
    · have hm' : (look l (P.coord s.slot) (labelsOf o) s).mode = .back := by
        rw [← hm]; unfold look; split <;> (try split_ifs) <;> rfl
      refine ⟨?_, look_excl h2, ?_⟩
      · dsimp only; rw [look_slot, look_clock]; omega
      · dsimp only
        rw [hm']
        show (look _ _ _ _).clock + s.stack.tail.length ≤ P.start (look _ _ _ _).slot + _ + 2 + _
        rw [look_slot, look_clock, List.length_tail]; omega
    · refine ⟨?_, Or.inr (settle_cand _), ?_⟩
      · dsimp only; rw [settle_slot, settle_clock, look_slot, look_clock]; omega
      · dsimp only
        rw [settle_mode]
        refine ⟨settle_cand _, settle_stack _, ?_⟩
        rw [settle_slot, settle_clock, look_slot, look_clock]; omega
  · obtain ⟨a, b, c, e, f, g⟩ := h3
    rw [rule_tail hm]
    have e' : P.start (s.slot + 1) = P.due (s.slot + 1) + P.E := by
      unfold Par.start; rw [ite_eq_left e]
    split_ifs with hk
    · refine ⟨?_, h2, a, b, hk, e, ?_, ?_⟩ <;> dsimp only <;> omega
    · apply sound_enter <;> dsimp only <;> omega

end modes

/-! ## D. The clock and the base in a run (P2.1, P2.2) -/

namespace Setting
variable {P : Par} (R : Setting P)

variable {R} in
theorem Live.mono {t u : ℕ} {i : R.Ag} (h : R.Live t i) (h1 : R.enter i ≤ u) (h2 : u ≤ t) :
    R.Live u i := ⟨h1, fun v hv hv' => h.2 v hv (hv'.trans_le h2)⟩

theorem card_others (t : ℕ) (i : R.Ag) : (lift R.π (others R.e t i)).card < P.N := by
  rw [card_lift]
  exact (card_others_lt R.e t i).trans_le (R.agents.le.trans R.team)

/-- The invariant holds in every round of a nonfaulty agent that plays the rule, and its clock counts
the rounds. -/
theorem sound {i : R.Ag} (hi : i ∉ R.F) {t : ℕ} (h : R.Live t i) :
    Sound P (R.st t i) ∧ (R.st t i).clock = P.T + (t - R.enter i) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h.1
  induction u with
  | zero =>
    have e : R.st (R.enter i + 0) i = St.start P.T := R.fresh i hi
    rw [e]
    exact ⟨sound_start P, by simp [St.start]⟩
  | succ u ih =>
    have h1 := ih (h.mono (Nat.le_add_right _ _) (by omega))
    rw [← Nat.add_assoc] at h ⊢
    rw [R.st_succ hi h (Nat.le_add_right _ _)]
    refine ⟨h1.1.step (R.card_others _ _), ?_⟩
    rw [rule_clock, h1.2]; omega

end Setting

/-- **P2.1, clock and slot.** -/
theorem clockStatement : ClockStatement := by
  intro P R i hi t h
  obtain ⟨⟨h1, -, h3⟩, hc⟩ := R.sound hi h
  have hf := P.slot_fits
  have hd := P.due_succ (R.st t i).slot
  refine ⟨hc, h1, fun hk => ?_, fun k hk => ?_⟩
  · rcases hm : (R.st t i).mode with _ | k | _ | k <;> rw [hm] at h3
    · exact h3.2.2
    · obtain ⟨a, -, c, -⟩ := h3; omega
    · have h3' : (R.st t i).clock + (R.st t i).stack.length ≤
        P.start (R.st t i).slot + P.N * (P.D + 1) + 2 + (2 * P.X + 1) := h3
      omega
    · exact absurd hm (hk k)
  · rw [hk] at h3
    exact ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2⟩

/-- **P2.2, the base.** -/
theorem baseStatement : BaseStatement := by
  intro P R i hi t h
  obtain ⟨⟨-, h2, h3⟩, -⟩ := R.sound hi h
  refine ⟨fun hm hl => ?_, fun hm => ?_, fun hh => h2.resolve_left hh⟩
  · rw [R.pos_succ hi hl h.1 (fun k hk => by rw [hm] at hk; cases hk), rule_idle_stay hm]
    rfl
  · rcases hm with hm | ⟨k, hm⟩ <;> rw [hm] at h3 <;> exact ⟨h3.1, h3.2.1⟩

/-! ## E. The trip (P2.3) -/

namespace Setting
variable {P : Par} (R : Setting P)

/-- the labels on offer in round `t + j` to an agent whose slot and drops are those of round `t` -/
noncomputable def off (t : ℕ) (i : R.Ag) (j : ℕ) : Finset ℕ :=
  offer P.N (P.coord (R.st t i).slot) (R.st t i).drops (R.near (t + j) i)

/-- **What is noted in the first `J` rounds of a trip** that begins in round `t`: nothing, or a label seen
in one of these rounds, with its number. An agent that had no host in round `t` still has none and the
same drops, and it has noted the smallest label of the first round with an offer, if there is one. -/
def Noted (t : ℕ) (i : R.Ag) (J : ℕ) (s : St) : Prop :=
  (s.cand = none ∨ ∃ m < J, ∃ x ∈ R.near (t + m) i, s.cand = some (x, m)) ∧
  ((R.st t i).host = none → s.host = none ∧ s.drops = (R.st t i).drops ∧
    ((s.cand = none ∧ ∀ m < J, R.off t i m = ∅) ∨
      ∃ m < J, ∃ hm : (R.off t i m).Nonempty, (∀ m' < m, R.off t i m' = ∅) ∧
        s.cand = some ((R.off t i m).min' hm, m)))

variable {R}

/-- One round of walking: look, then note. -/
theorem Noted.succ {t J l : ℕ} {i : R.Ag} {s : St} (h : R.Noted t i J s)
    (hs : s.slot = (R.st t i).slot) (hl : s.stack.length = J) :
    R.Noted t i (J + 1) (note P.N (P.coord s.slot) (R.near (t + J) i)
      (look l (P.coord s.slot) (R.near (t + J) i) s)) := by
  set s₁ := look l (P.coord s.slot) (R.near (t + J) i) s with hs₁
  have hc : s₁.cand = s.cand := look_cand
  have hk : s₁.stack.length = J := by rw [hs₁, look_stack]; exact hl
  constructor
  · by_cases q : s₁.host = none ∧ s₁.cand = none ∧
        (offer P.N (P.coord s.slot) s₁.drops (R.near (t + J) i)).Nonempty
    · refine Or.inr ⟨J, Nat.lt_succ_self J, _, ?_, (note_pos rfl q.1 q.2.1 q.2.2).trans (by rw [hk])⟩
      exact (Finset.mem_filter.1 (Finset.min'_mem _ q.2.2)).1
    · rw [note_neg q, hc]
      rcases h.1 with h | ⟨m, hm, x, hx, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self J), x, hx, h⟩
  · intro h0
    obtain ⟨a, b, c⟩ := h.2 h0
    have a1 : s₁.host = none := look_host_none a
    have b1 : s₁.drops = (R.st t i).drops := (look_drops a).trans b
    have ho : offer P.N (P.coord s.slot) s₁.drops (R.near (t + J) i) = R.off t i J := by
      rw [b1, hs]; rfl
    refine ⟨note_host.trans a1, note_drops.trans b1, ?_⟩
    rcases c with ⟨c1, c2⟩ | ⟨m, hm, hne, hb, c1⟩
    · by_cases q : (R.off t i J).Nonempty
      · exact Or.inr ⟨J, Nat.lt_succ_self J, q, c2,
          (note_pos ho a1 (hc.trans c1) q).trans (by rw [hk])⟩
      · rw [note_neg fun q' => q (ho ▸ q'.2.2)]
        refine Or.inl ⟨hc.trans c1, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
        · exact c2 m h
        · exact Finset.not_nonempty_iff_eq_empty.1 q
    · rw [note_neg fun q' => by rw [hc, c1] at q'; exact absurd q'.2.1 (by simp)]
      exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self J), hne, hb, hc.trans c1⟩

/-- On the way back nothing is noted. -/
theorem Noted.look {t J l : ℕ} {i : R.Ag} {s : St} {c : Coord} {L : Finset ℕ} (h : R.Noted t i J s) :
    R.Noted t i J (look l c L s) := by
  refine ⟨by rw [look_cand]; exact h.1, fun h0 => ?_⟩
  obtain ⟨a, b, c⟩ := h.2 h0
  exact ⟨look_host_none a, (look_drops a).trans b, by rw [look_cand]; exact c⟩

/-- **EXPLO**: after `j ≤ X` rounds the agent has made `j` steps, and the last `j - m` stored ports lead
back to its node of round `t + m`. -/
theorem walk_part {i : R.Ag} (hi : i ∉ R.F) {t : ℕ} (hen : R.enter i ≤ t)
    (hL : R.Live (t + (2 * P.X + 2)) i) (hw : (R.st t i).mode = .walk 0) : ∀ j ≤ P.X,
    (R.st (t + j) i).mode = .walk j ∧ (R.st (t + j) i).slot = (R.st t i).slot ∧
    R.pos (t + j) i = RetraceWalk.follow R.w.G (R.pos t i) (P.U.take j) ∧
    (R.st (t + j) i).stack.length = j ∧
    (∀ m ≤ j, RetraceWalk.retrace R.w.G (R.pos (t + j) i) ((R.st (t + j) i).stack.take (j - m)) =
      R.pos (t + m) i) ∧
    R.Noted t i j (R.st (t + j) i) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := (R.sound hi (hL.mono hen (by omega))).1.2.2
    rw [hw] at h
    refine ⟨hw, rfl, rfl, h.2.1, fun m hm => ?_, ?_⟩
    · obtain rfl := Nat.le_zero.1 hm; rfl
    · have hc := h.2.2.2 rfl
      exact ⟨Or.inl hc, fun h0 => ⟨h0, rfl, Or.inl ⟨hc, fun m hm => absurd hm (Nat.not_lt_zero m)⟩⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, b, c, d, f, g⟩ := ih (by omega)
    have hk : j < P.U.length := hj
    have hl : R.Live (t + j + 1) i := hL.mono (by omega) (by omega)
    have hs := R.st_succ hi hl (by omega)
    have hp := R.pos_succ hi hl (by omega) (fun k hk => by rw [a] at hk; cases hk)
    rw [rule_walk_lt a hk] at hs hp
    rw [labelsOf_lift] at hs
    dsimp only at hs hp
    rw [← Nat.add_assoc]
    refine ⟨by rw [hs], ?_, ?_, ?_, fun m hm => ?_, ?_⟩
    · rw [hs]; dsimp only; rw [note_slot, look_slot, b]
    · rw [hp, actMove_portAct, c, List.take_succ_eq_append_getElem hk, RetraceWalk.follow_append]
    · rw [hs]; dsimp only; rw [List.length_cons, note_stack, look_stack, d]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hm) with h | rfl
      · rw [hs, hp]
        dsimp only
        rw [note_stack, look_stack, show j + 1 - m = (j - m) + 1 by omega, List.take_succ_cons,
          retrace_push]
        exact f m (by omega)
      · rw [Nat.sub_self]; rfl
    · rw [hs]
      exact g.succ b d

/-- The turn: after `X + 1` rounds the agent is on the way back, on the last node of EXPLO. -/
theorem turn_part {i : R.Ag} (hi : i ∉ R.F) {t : ℕ} (hen : R.enter i ≤ t)
    (hL : R.Live (t + (2 * P.X + 2)) i) (hw : (R.st t i).mode = .walk 0) :
    (R.st (t + (P.X + 1)) i).mode = .back ∧ (R.st (t + (P.X + 1)) i).slot = (R.st t i).slot ∧
    (R.st (t + (P.X + 1)) i).stack.length = P.X ∧
    (∀ m ≤ P.X, RetraceWalk.retrace R.w.G (R.pos (t + (P.X + 1)) i)
      ((R.st (t + (P.X + 1)) i).stack.take (P.X - m)) = R.pos (t + m) i) ∧
    R.Noted t i (P.X + 1) (R.st (t + (P.X + 1)) i) := by
  obtain ⟨a, b, -, d, f, g⟩ := walk_part hi hen hL hw P.X le_rfl
  have hl : R.Live (t + P.X + 1) i := hL.mono (by omega) (by omega)
  have hs := R.st_succ hi hl (by omega)
  have hp := R.pos_succ hi hl (by omega) (fun k hk => by rw [a] at hk; cases hk)
  rw [rule_walk_end a (lt_irrefl P.X)] at hs hp
  rw [labelsOf_lift] at hs
  dsimp only at hs hp
  rw [← Nat.add_assoc]
  refine ⟨by rw [hs], ?_, ?_, fun m hm => ?_, ?_⟩
  · rw [hs]; dsimp only; rw [note_slot, look_slot, b]
  · rw [hs]; dsimp only; rw [note_stack, look_stack, d]
  · rw [hs, hp]
    dsimp only
    rw [note_stack, look_stack]
    exact f m hm
  · rw [hs]
    exact g.succ b d

/-- **The way back**, to the node of round `t + τ`, where `τ` is the number of the noted label, or `0`. -/
theorem back_part {i : R.Ag} (hi : i ∉ R.F) {t τ : ℕ} (hen : R.enter i ≤ t)
    (hL : R.Live (t + (2 * P.X + 2)) i) (hw : (R.st t i).mode = .walk 0)
    (hτ : target (R.st (t + (P.X + 1)) i) = τ) (hτX : τ ≤ P.X) : ∀ b ≤ P.X - τ,
    (R.st (t + (P.X + 1) + b) i).mode = .back ∧
    (R.st (t + (P.X + 1) + b) i).slot = (R.st t i).slot ∧
    (R.st (t + (P.X + 1) + b) i).stack.length = P.X - b ∧
    RetraceWalk.retrace R.w.G (R.pos (t + (P.X + 1) + b) i)
      ((R.st (t + (P.X + 1) + b) i).stack.take (P.X - b - τ)) = R.pos (t + τ) i ∧
    (R.st (t + (P.X + 1) + b) i).cand = (R.st (t + (P.X + 1)) i).cand ∧
    R.Noted t i (P.X + 1) (R.st (t + (P.X + 1) + b) i) := by
  obtain ⟨a0, b0, c0, d0, g0⟩ := turn_part hi hen hL hw
  intro b
  induction b with
  | zero => intro _; exact ⟨a0, b0, c0, d0 τ hτX, rfl, g0⟩
  | succ b ih =>
    intro hb
    obtain ⟨a, b1, c, d, f, g⟩ := ih (by omega)
    have hl : R.Live (t + (P.X + 1) + b + 1) i := hL.mono (by omega) (by omega)
    have hs := R.st_succ hi hl (by omega)
    have hp := R.pos_succ hi hl (by omega) (fun k hk => by rw [a] at hk; cases hk)
    have ht : target (R.st (t + (P.X + 1) + b) i) < (R.st (t + (P.X + 1) + b) i).stack.length := by
      unfold target at hτ ⊢
      rw [f, hτ, c]; omega
    rw [rule_back a, ite_eq_left ht] at hs hp
    dsimp only at hs hp
    rw [← Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs]; dsimp only
      rw [← a]; unfold WeakKnown.look; split <;> (try split_ifs) <;> rfl
    · rw [hs]; dsimp only; rw [look_slot, b1]
    · rw [hs]; dsimp only; rw [List.length_tail, c]; omega
    · rw [hs, hp]
      dsimp only
      rw [← d]
      rcases hst : (R.st (t + (P.X + 1) + b) i).stack with _ | ⟨x, st⟩
      · rw [hst] at c; simp at c; omega
      · rw [List.headD_cons, List.tail_cons, retrace_pop,
          show P.X - b - τ = (P.X - (b + 1) - τ) + 1 by omega, List.take_succ_cons]
    · rw [hs]; exact look_cand.trans f
    · rw [hs]; exact g.look

/-- **The end of the trip**: after `2X + 2 - τ` rounds the agent is idle on its node of round `t + τ`; it
has taken the noted label, if any. -/
theorem settle_part {i : R.Ag} (hi : i ∉ R.F) {t τ : ℕ} (hen : R.enter i ≤ t)
    (hL : R.Live (t + (2 * P.X + 2)) i) (hw : (R.st t i).mode = .walk 0)
    (hτ : target (R.st (t + (P.X + 1)) i) = τ) (hτX : τ ≤ P.X) :
    (R.st (t + (2 * P.X + 2 - τ)) i).mode = .idle ∧
    (R.st (t + (2 * P.X + 2 - τ)) i).slot = (R.st t i).slot ∧
    R.pos (t + (2 * P.X + 2 - τ)) i = R.pos (t + τ) i ∧
    (∀ x, (R.st (t + (P.X + 1)) i).cand = some x →
      (R.st (t + (2 * P.X + 2 - τ)) i).host = some x.1) ∧
    ((R.st (t + (P.X + 1)) i).cand = none → (R.st t i).host = none →
      (R.st (t + (2 * P.X + 2 - τ)) i).host = none) := by
  obtain ⟨a, b, c, d, f, g⟩ := back_part hi hen hL hw hτ hτX (P.X - τ) le_rfl
  have hl : R.Live (t + (P.X + 1) + (P.X - τ) + 1) i := hL.mono (by omega) (by omega)
  have hs := R.st_succ hi hl (by omega)
  have hp := R.pos_succ hi hl (by omega) (fun k hk => by rw [a] at hk; cases hk)
  have ht : ¬ target (R.st (t + (P.X + 1) + (P.X - τ)) i) <
      (R.st (t + (P.X + 1) + (P.X - τ)) i).stack.length := by
    unfold target at hτ ⊢
    rw [f, hτ, c]; omega
  rw [rule_back a, ite_eq_right ht] at hs hp
  dsimp only at hs hp
  rw [show t + (2 * P.X + 2 - τ) = t + (P.X + 1) + (P.X - τ) + 1 by omega]
  refine ⟨by rw [hs, settle_mode], by rw [hs, settle_slot, look_slot, b], ?_, ?_, ?_⟩
  · rw [hp]
    rw [show P.X - (P.X - τ) - τ = 0 by omega] at d
    exact d
  · intro x hx
    rw [hs]
    unfold settle
    rw [look_cand, f, hx]
  · intro hx h0
    rw [hs]
    unfold settle
    rw [look_cand, f, hx]
    exact look_host_none (g.2 h0).1

end Setting

/-- **P2.3, the trip.** -/
theorem tripStatement : TripStatement := by
  intro P R i hi t hen hL hw
  have hW := Setting.walk_part hi hen hL hw
  obtain ⟨-, -, -, -, hN⟩ := Setting.turn_part hi hen hL hw
  -- the number of the noted label
  have hτX : target (R.st (t + (P.X + 1)) i) ≤ P.X := by
    unfold target
    rcases hN.1 with h | ⟨m, hm, x, -, h⟩ <;> rw [h]
    · exact Nat.zero_le _
    · exact Nat.lt_succ_iff.1 hm
  have hB := Setting.back_part hi hen hL hw rfl hτX
  obtain ⟨s1, s2, s3, s4, s5⟩ := Setting.settle_part hi hen hL hw rfl hτX
  refine ⟨fun j hj => ⟨(hW j hj).1, (hW j hj).2.2.1⟩, fun v => ?_,
    2 * P.X + 2 - target (R.st (t + (P.X + 1)) i), Nat.sub_le _ _, s1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, hv⟩ := exploSeq_isUXS.2.2 P.N R.w.G R.w.H R.w.compat R.connected
      (by simpa using R.size) (R.pos t i) v
    rw [← R.explo] at hj hv
    exact ⟨j, hj, ((hW j hj).2.2.1).trans hv⟩
  · intro j hj h
    rcases Nat.lt_or_ge P.X j with h1 | h1
    · have := (hB (j - (P.X + 1)) (by omega)).1
      rw [show t + (P.X + 1) + (j - (P.X + 1)) = t + j by omega, h] at this
      cases this
    · rw [(hW j h1).1] at h; cases h
  · intro j hj
    rcases Nat.lt_or_ge P.X j with h1 | h1
    · rcases hj.eq_or_lt with rfl | h2
      · exact s2
      · have := (hB (j - (P.X + 1)) (by omega)).2.1
        rwa [show t + (P.X + 1) + (j - (P.X + 1)) = t + j by omega] at this
    · exact (hW j h1).2.1
  · rcases hN.1 with h | ⟨m, hm, x, hx, h⟩
    · left
      rw [s3]; unfold target; rw [h]; rfl
    · right
      refine ⟨m, Nat.lt_succ_iff.1 hm, x, hx, s4 _ h, ?_⟩
      rw [s3]; unfold target; rw [h]; rfl
  · intro h0
    dsimp only
    rcases (hN.2 h0).2.2 with ⟨h, hall⟩ | ⟨m, hm, hne, hb, h⟩
    · refine ⟨fun j hj hq _ => absurd (hall j (Nat.lt_succ_of_le hj)) hq.ne_empty, fun _ => ⟨s5 h h0, ?_⟩⟩
      rw [s3]; unfold target; rw [h]; rfl
    · refine ⟨fun j hj hq hb' => ?_, fun hall => absurd (hall m (Nat.lt_succ_iff.1 hm)) hne.ne_empty⟩
      have e : j = m := by
        rcases Nat.lt_trichotomy j m with h1 | h1 | h1
        · exact absurd (hb j h1) hq.ne_empty
        · exact h1
        · exact absurd (hb' m h1) hne.ne_empty
      subst e
      refine ⟨s4 _ h, ?_⟩
      rw [s3]; unfold target; rw [h]; rfl

/-! ## F. The wake-up, known size (P2.4) -/

theorem lenX_lt_horizon (n l : ℕ) : lenX n < horizon n (lenX n) l := by
  have := lt_horizon (n := n) (X := lenX n) (l := l) (i := 0) (Nat.zero_le _)
  omega

namespace KnownRun
variable {n k f : ℕ} {w : GraphAgentInstance}
  {h : ((prog n).runAlgorithm k).program.agents = w.team} {e : Run n k w} {F : Set (Ag n k)}

/-- **The first EXPLO**: in the `j`-th round after its wake-up a nonfaulty agent has made `j` steps. -/
theorem first_walk (K : KnownRun f h e F) {i : Ag n k} (hi : i ∉ F) {r : ℕ} (hr : i ∈ e.sched r)
    (hlt : ∀ s < r, i ∉ e.sched s) : ∀ j ≤ lenX n, (shown e (r + j) i).2.mode = .walk j ∧
      (shown e (r + j) i).2.agree = false ∧ (shown e (r + j) i).2.clock = j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 : e.conf r i = e.conf 0 i := dormant_conf (fun s _ => K.run.follows s i hi) hlt
    have h2 : (shown e (r + 0) i).2 = St.init := by
      have : shown e r i = shown e 0 i := by unfold shown reportedLabel; rw [h1]
      rw [Nat.add_zero, this, (K.run.start_facts i).2]
    rw [h2]; exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, b, c⟩ := ih (by omega)
    have h1 := (step_awake (K.run.follows (r + j) i hi)
      (K.run.wake.1.mono (Nat.le_add_right r j) hr)).2
    rw [← Nat.add_assoc, h1]
    unfold decision
    dsimp only
    rw [capped_eq b (by rw [c]; exact lt_trans hj (lenX_lt_horizon n _)),
      rule_walk_lt a (show j < (known n).U.length from hj)]
    dsimp only
    exact ⟨rfl, by rw [note_agree, look_agree, b], by rw [note_clock, look_clock, c]⟩

/-- `X` rounds after the wake-up of a nonfaulty agent every nonfaulty agent is active. -/
theorem all_active (K : KnownRun f h e F) {i j : Ag n k} (hi : i ∉ F) (hj : j ∉ F) {r : ℕ}
    (hr : i ∈ e.sched r) (hlt : ∀ s < r, i ∉ e.sched s) : j ∈ e.sched (r + lenX n) := by
  refine K.run.all_awake hr (fun v => ?_) hj
  refine explo_visits K.connected K.size.le (fun t => K.run.follows t i hi)
    (fun m _ => K.run.wake.1.mono (Nat.le_add_right r m) hr) (fun m hm => ?_) v
  obtain ⟨a, b, c⟩ := K.first_walk hi hr hlt m hm.le
  unfold decision
  rw [capped_eq b (by rw [c]; exact lt_trans hm (lenX_lt_horizon n _)),
    rule_walk_lt a (show m < (known n).U.length from hm)]
  rfl

end KnownRun

/-- **P2.4, the wake-up, known size.** -/
theorem wakeStatement : WakeStatement := by
  classical
  intro n k f w h e F K i hi j hj t
  by_cases hx : ∃ s, i ∈ e.sched s
  · have hr := Nat.find_spec hx
    have hlt : ∀ s < Nat.find hx, i ∉ e.sched s := fun s hs => Nat.find_min hx hs
    have hall := K.all_active hi hj hr hlt
    have hy : ∃ s, j ∈ e.sched s := ⟨_, hall⟩
    refine ⟨fun ht => K.run.wake.1.mono (Nat.add_le_add_right (Nat.find_min' hx ht) _) hall, ?_⟩
    rw [age_eq_sub K.run.wake.1 hr hlt,
      age_eq_sub K.run.wake.1 (Nat.find_spec hy) fun s hs => Nat.find_min hy hs]
    have := Nat.find_min' hy hall
    omega
  · refine ⟨fun ht => absurd ⟨t, ht⟩ hx, ?_⟩
    have h0 : age e t i = 0 := by
      unfold age
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ hs => hx ⟨s, hs⟩
    rw [h0]; exact Nat.zero_le _

/-! ## G. The bounded register, known size (P2.5, L6) -/

/-- The next state as a function of the set of labels at the node and the two decisions. -/
def ruleOf (P : Par) (l D d : ℕ) (arr : Fin D → Fin D) (s : St) (L : Finset ℕ) (a b : Bool) : St :=
  let s₁ := look l (P.coord s.slot) L s
  match s.mode with
  | .idle =>
    if a then
      if P.Tailed (s.slot + 1) then { s₁ with mode := .tail 0, agree := b }
      else enter l (P.coord (s.slot + 1)) s₁
    else s₁
  | .walk k =>
    let s₂ := note P.N (P.coord s.slot) L s₁
    if hk : k < P.U.length then
      { s₂ with
          mode := .walk (k + 1)
          stack := pushOf d arr (portAct D d P.U[k]) :: s₂.stack }
    else { s₂ with mode := .back }
  | .back =>
    if target s < s.stack.length then { s₁ with stack := s.stack.tail }
    else settle (P.coord s.slot) s₁
  | .tail k =>
    if k < P.E then { s with clock := s.clock + 1, mode := .tail (k + 1) }
    else enter l (P.coord (s.slot + 1)) { s with clock := s.clock + 1 }

/-- **What the rule reads of the view**: the labels at the node and the decisions `Starts` and `Stops`.
The clocks and window numbers that the others show, which Byzantine agents choose freely, enter only
through these two bits. -/
theorem rule_view (P : Par) (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St) :
    (rule P l D d arr o s).1 =
      ruleOf P l D d arr s (labelsOf o) (decide (Starts P s o)) (decide (Stops P.N s o)) := by
  unfold ruleOf
  rcases hm : s.mode with _ | k | _ | k
  · rw [rule_idle hm]
    dsimp only
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl
  · by_cases hk : k < P.U.length
    · rw [rule_walk_lt hm hk]; dsimp only; rw [dite_eq_left hk]
    · rw [rule_walk_end hm hk]; dsimp only; rw [dite_eq_right hk]
  · rw [rule_back hm]; dsimp only; split_ifs <;> rfl
  · rw [rule_tail hm]; dsimp only; split_ifs <;> rfl

/-- **The cap**: under weak faults one decision of the capped rule has finitely many next states over all
views, since all labels shown are labels of the instance. -/
theorem capped_capped (P : Par) (g : ℕ → ℕ) (w : GraphAgentInstance) :
    Capped (capped P g) True w := by
  classical
  intro j d arr s
  have hL : (labelsOf '' Views St True w).Finite := by
    refine ((Finset.univ.image w.labels).powerset.finite_toSet).subset ?_
    rintro _ ⟨o, ho, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    unfold labelsOf at hx
    obtain ⟨y, hy, hyx⟩ := (Multiset.mem_filterMap _ _).1 (Multiset.mem_toFinset.1 hx)
    obtain ⟨m, hm⟩ := ho.2 trivial y hy
    rw [hm] at hyx
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ m, Option.some.inj hyx⟩
  refine ((Set.finite_singleton s).union (hL.biUnion fun L _ =>
    Set.finite_range fun x : Bool × Bool => ruleOf P (w.labels j) w.D d arr s L x.1 x.2)).subset ?_
  rintro _ ⟨o, ho, rfl⟩
  dsimp only
  by_cases h : s.agree = true ∨ g (w.labels j) ≤ s.clock
  · rw [capped_frozen h]; exact Or.inl rfl
  · right
    rw [not_or, not_le] at h
    rw [capped_eq (by simpa using h.1) h.2, rule_view]
    exact Set.mem_biUnion (Set.mem_image_of_mem _ ho) ⟨(_, _), rfl⟩

/-- **The freeze in a run**, for any instance: the clock of a nonfaulty agent is its age until it freezes,
and its state at any time is one that it had at an age of at most its horizon. -/
theorem known_frozen {n k f : ℕ} {w : GraphAgentInstance}
    {h : ((prog n).runAlgorithm k).program.agents = w.team} {e : Run n k w} {F : Set (Ag n k)}
    (R : ByzRun True f h e F) {i : Ag n k} (hi : i ∉ F) (t : ℕ) :
    ((shown e t i).2.agree = false →
      (shown e t i).2.clock < horizon n (lenX n) (w.labels (Fin.cast h i)) →
      (shown e t i).2.clock = age e t i) ∧
    ∃ s ≤ t, age e s i ≤ horizon n (lenX n) (w.labels (Fin.cast h i)) ∧
      (shown e t i).2 = (shown e s i).2 := by
  induction t with
  | zero =>
    have h0 : age e 0 i = 0 := by simp [age]
    refine ⟨fun _ _ => ?_, 0, le_rfl, by rw [h0]; exact Nat.zero_le _, rfl⟩
    rw [h0, (R.start_facts i).2]; rfl
  | succ t ih =>
    obtain ⟨h1, s, hs, h2, h3⟩ := ih
    by_cases ha : i ∈ e.sched t
    · have hst : (shown e (t + 1) i).2 = (decision e t i).1 :=
        congrArg Prod.snd (step_awake (R.follows t i hi) ha).2
      unfold decision at hst
      rw [R.label_true t hi, Option.getD_some] at hst
      by_cases hz : (shown e t i).2.agree = true ∨
          horizon n (lenX n) (w.labels (Fin.cast h i)) ≤ (shown e t i).2.clock
      · replace hst := hst.trans (congrArg Prod.fst (capped_frozen hz))
        rw [hst]
        refine ⟨fun q1 q2 => ?_, s, by omega, h2, h3⟩
        rcases hz with hz | hz
        · rw [hz] at q1; cases q1
        · exact absurd q2 (not_lt.2 hz)
      · rw [not_or, not_le, Bool.not_eq_true] at hz
        have hage := (age_succ (e := e) t i).1 ha
        have hc := h1 hz.1 hz.2
        replace hst := hst.trans (congrArg Prod.fst (capped_eq hz.1 hz.2))
        refine ⟨fun _ _ => ?_, t + 1, le_rfl, ?_, rfl⟩
        · rw [hst, rule_clock, hage, hc]
        · rw [hage, ← hc]; exact hz.2
    · have hst : (shown e (t + 1) i).2 = (shown e t i).2 := by
        unfold shown; rw [step_dormant (R.follows t i hi) ha]
      rw [hst, (age_succ (e := e) t i).2 ha]
      exact ⟨h1, s, by omega, h2, h3⟩

/-- **P2.5, the bounded register (L6), known size.** -/
theorem registerStatement : RegisterStatement := by
  intro n k f w
  refine regBounded_weak St.init (capped (known n) (horizon n (lenX n))) St.agree w f k
    (Finset.univ.sup fun j => horizon n (lenX n) (w.labels j)) (capped_capped _ _ w) ?_
  intro h e F R i hi t
  obtain ⟨-, s, hs, h2, h3⟩ := known_frozen (n := n) (h := h) R hi t
  exact ⟨s, hs, h2.trans (Finset.le_sup (f := fun j => horizon n (lenX n) (w.labels j))
    (Finset.mem_univ (Fin.cast h i))), h3⟩

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
