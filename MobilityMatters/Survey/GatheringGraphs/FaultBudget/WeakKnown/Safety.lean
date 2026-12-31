module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown.Agent

@[expose] public section

/-!
# Weak Byzantine gathering: lockstep and safety of the replacement rule (hub task #7078)

Part P3 of #7072, whose target is `dieudonne36StrictTime` of
`Survey/GatheringGraphs/FaultBudgetRows.lean`. This file proves the three statements on lockstep and safety
that `WeakKnown/Rule.lean` (#7076) states, with the one-agent facts of `WeakKnown/Agent.lean` (#7077).

**The algorithm is ours, not the source's.** [Dieudonne2014Mischief] (D14), Theorem 3.6 (p. 1:10), has
another algorithm, whose printed proof rests on a false lemma (Lemma 3.4, p. 1:9; #7079). The printed
algorithm is NOT FORMALISED. The model is that of D14, p. 1:3.

**Setting.** `Setting P` (`Rule.lean`): an admitted wake run under weak faults on a connected graph with at
most `P.N` nodes, distinct labels, at most `P.N` agents, and a program that plays the rule with the
parameters `P = (N, D, E, T, s₀, U)`. `R.Close`: two nonfaulty agents start the schedule at most `D` rounds
apart. The Byzantine agents move along edges and show any clock and any state, but their true label.

**L3** (`safetyStatement`). If more than `4N` windows have begun since the window `w = last` of a nonfaulty
agent `b`, every nonfaulty agent `y` is in lockstep with `b`, and its `last` is at most `w + 4N`. The proof is
(i) to (iv) of the notes 34217 and 34218 on #7076. In every window after `w` the view of `b` is calm: its
host `h` is present and no other matching label is (`Setting.quiet_back`, `Scene.calm`).
* Common rounds. In round `mid σ` both agents are idle in slot `σ` (`Scene.mid_idle`), as a slot has room for
  the start delay, the trip and the clock difference `D` (`Par.home_lt`).
* (i) `y` does not have a host `x ≠ h` through a slot in which hosts `x` wait and hosts `h` explore: `b`
  walks past `y` and would see `x` (`Scene.no_hold`).
* (ii) If `y` has `h` in round `mid σ` for one more round, or takes `h` in a walk, it is on the node of `b`,
  so in lockstep (`Scene.lock_of_held`, `Scene.acquire`). Otherwise it drops `h` in windows `≤ w + 1` only
  (`Scene.avoid`).
* (iii) Without lockstep, `y` has a host other than `h` in each window from `w + 2N + 2` to `w + 4N`
  (`Scene.touch`), and each label in at most two of them (`Scene.two_windows`, by the cooldown). These are
  `2N - 1` windows and at most `N - 2` labels (`Scene.exists_lock`).
* (iv) Lockstep lasts, and `y` is as calm as `b` (`Scene.lock_to_end`).

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| the slots of a phase (ours) | `Phase`, `exists_phase`, `coord_succ` | `Phase` DEFINED; PROVED; `N ≥ 1`, slot `≥ 1` |
| one round of the rule (ours) | `Calm`, `Cooling`, `Core`, `rule_core`, `Core.calm`, `Core.noisy`, `Core.cooling`, `Core.hold` | DEFINED; PROVED; mode not `tail`; the next slot, if it begins, does not begin a phase |
| labels of host, noted label, drops (ours) | `Inv`, `Inv.step`, `Setting.inv` | `Inv` DEFINED; PROVED; `Setting.inv`: nonfaulty, `Live` |
| P3.1, common ends of slots (A1, ours) | `commonStartStatement : CommonStartStatement` | PROVED; `Close`, both nonfaulty, `Live (t + 1)`, one node, one slot, both idle |
| P3.2, lockstep is kept (ours) | `keepStatement : KeepStatement` | PROVED; `Close`, both nonfaulty, `Live (t + 1)`, lockstep with a host, not in a tail |
| P3.3 = L3, safety (ours) | `safetyStatement : SafetyStatement` | PROVED; `Close`, every nonfaulty agent `Live t`, `b` nonfaulty and not in a tail, more than `4N` windows since `last` of `b` |
| the last slot of a phase (ours) | `win_of_last`, `Phase.next_first` | PROVED; `N ≥ 1`; `win_of_last`: slot `≥ 1`, a phase begins after it |
| entering a slot (ours) | `enter_mode_ne` | PROVED; no hypothesis |
| L2, first half (ours) | `Setting.own_last` | PROVED; nonfaulty `g`, `Live`, a phase in which only the label of `g` matches; in the phase |
| D14 Thm 3.6, p. 1:10 | none here | NOT STATED here; the target of #7072 |

No P2 statement is left as a hypothesis: they are proved in `Agent.lean`. `Close` is a hypothesis; for known
size `KnownRun.close wakeStatement` proves it.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

/-! ## A. The slots of a phase -/

/-- A slot `I ≥ 1` lies in a stage `s ≥ 1`, between the starts of the stages `s` and `s + 1`. -/
theorem stageOf_bounds {n I : ℕ} (hn : 1 ≤ n) (hI : 1 ≤ I) :
    1 ≤ stageOf n I ∧ stageStart n (stageOf n I) ≤ I ∧ I < stageStart n (stageOf n I + 1) := by
  have h1 : stageStart n 1 ≤ I := by rw [stageStart_one]; exact hI
  refine ⟨Nat.le_findGreatest hI h1, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun s => stageStart n s ≤ I) hI h1
  · by_contra h
    have h2 := not_lt.1 h
    have : stageOf n I + 1 ≤ stageOf n I :=
      Nat.le_findGreatest (P := fun s => stageStart n s ≤ I) ((le_stageStart hn _).trans h2) h2
    omega

/-- **A phase**: the slots `σ₀, …, σ₀ + 2sK - 1` with their coordinates. -/
structure Phase (P : Par) (σ₀ s q r : ℕ) : Prop where
  one : 1 ≤ σ₀
  s1 : 1 ≤ s
  coord : ∀ o < 2 * s * windows P.N, P.coord (σ₀ + o) =
    ⟨s, q, r, o / (2 * s), o % (2 * s) / 2, decide (o % (2 * s) % 2 = 1), decide (o = 0)⟩

/-- Every slot from slot `1` on lies in a phase. -/
theorem exists_phase {P : Par} (hN : 1 ≤ P.N) {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ σ₀ s q r, Phase P σ₀ s q r ∧ σ₀ ≤ σ ∧ σ < σ₀ + 2 * s * windows P.N := by
  have hI0 : 1 ≤ stageStart P.N P.s₀ := Nat.le_add_right _ _
  set I := stageStart P.N P.s₀ + (σ - 1) with hI
  obtain ⟨h1, h2, h3⟩ := stageOf_bounds hN (show 1 ≤ I by omega)
  set s := stageOf P.N I with hs
  have hK := windows_pos P.N
  set B := 2 * s * windows P.N with hB
  have hB0 : 0 < B := by positivity
  have hs0 : P.s₀ ≤ s := Nat.le_findGreatest (P := fun s => stageStart P.N s ≤ I)
    ((le_stageStart hN _).trans (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have h4 := stageStart_mono P.N hs0
  rw [stageStart_succ] at h3
  set off := I - stageStart P.N s with hoff
  have h5 := Nat.div_add_mod off B
  have h6 := Nat.mod_lt off hB0
  set m := off / B with hm
  have hml : m < (2 * s * P.N) ^ 2 := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm]
    show off < stageLen P.N s
    omega
  refine ⟨σ - off % B, s, m / (2 * s * P.N) + 1, m % (2 * s * P.N), ⟨by omega, h1, fun o ho => ?_⟩,
    by omega, by omega⟩
  have h7 : B * m + B ≤ stageLen P.N s := by
    have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hml)
    rw [Nat.mul_succ] at this
    exact this.trans (by unfold stageLen; rw [Nat.mul_comm])
  have h8 : P.coord (σ - off % B + o) = WeakKnown.coord P.N (stageStart P.N s + (o + B * m)) := by
    unfold Par.coord
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  have h9 : stageOf P.N (stageStart P.N s + (o + B * m)) = s :=
    stageOf_eq hN (Nat.le_add_right _ _) (by rw [stageStart_succ]; omega)
  have hA : 0 < 2 * s := by omega
  have e0 : o + B * m = o + 2 * s * (windows P.N * m) := by rw [hB]; ring
  have e1 : (o + B * m) / (2 * s) = o / (2 * s) + windows P.N * m := by
    rw [e0, Nat.add_mul_div_left _ _ hA]
  have e2 : (o + B * m) % (2 * s) = o % (2 * s) := by rw [e0, Nat.add_mul_mod_self_left]
  have e3 : o / (2 * s) < windows P.N := Nat.div_lt_of_lt_mul ho
  have e4 : (o / (2 * s) + windows P.N * m) / windows P.N = m := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt e3, Nat.zero_add]
  have e5 : (o / (2 * s) + windows P.N * m) % windows P.N = o / (2 * s) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e3]
  have e6 : (o + B * m) % B = o := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
  rw [h8]
  unfold WeakKnown.coord
  dsimp only
  rw [h9, Nat.add_sub_cancel_left, e1, e2, e4, e5, ← hB, e6]
  simp [h1]

namespace Phase
variable {P : Par} {σ₀ s q r σ σ' : ℕ} (H : Phase P σ₀ s q r)
include H

theorem coord_eq (h1 : σ₀ ≤ σ) (h2 : σ < σ₀ + 2 * s * windows P.N) : P.coord σ =
    ⟨s, q, r, (σ - σ₀) / (2 * s), (σ - σ₀) % (2 * s) / 2, decide ((σ - σ₀) % (2 * s) % 2 = 1),
      decide (σ - σ₀ = 0)⟩ := by
  have := H.coord (σ - σ₀) (by omega)
  rwa [show σ₀ + (σ - σ₀) = σ by omega] at this

theorem win_eq (h1 : σ₀ ≤ σ) (h2 : σ < σ₀ + 2 * s * windows P.N) :
    (P.coord σ).win = (σ - σ₀) / (2 * s) := by rw [H.coord_eq h1 h2]

theorem win_mono (h1 : σ₀ ≤ σ) (h : σ ≤ σ') (h2 : σ' < σ₀ + 2 * s * windows P.N) :
    (P.coord σ).win ≤ (P.coord σ').win := by
  rw [H.win_eq h1 (by omega), H.win_eq (by omega) h2]
  exact Nat.div_le_div_right (by omega)

theorem lt_of_win (h1 : σ₀ ≤ σ') (h2 : σ < σ₀ + 2 * s * windows P.N)
    (h : (P.coord σ).win < (P.coord σ').win) : σ < σ' := by
  by_contra hn
  exact absurd (H.win_mono h1 (not_lt.1 hn) h2) (not_le.2 h)

theorem matches_iff (h1 : σ₀ ≤ σ) (h2 : σ < σ₀ + 2 * s * windows P.N) {x : ℕ} :
    (P.coord σ).Matches x ↔ (1 ≤ s ∧ Nat.size x ≤ s ∧ x % q = r) := by
  rw [H.coord_eq h1 h2]; rfl

/-- Inside a phase no phase begins. -/
theorem nf (h1 : σ₀ ≤ σ) (h2 : σ + 1 < σ₀ + 2 * s * windows P.N) : (P.coord (σ + 1)).first = false := by
  rw [H.coord_eq (by omega) h2]
  exact decide_eq_false (by omega)

/-- The slot of a window for a bit and a value of it. -/
theorem exists_slot {v k : ℕ} (hv : v < windows P.N) (hk : k < s) (β : Bool) :
    ∃ σ, σ₀ + 2 * s * v ≤ σ ∧ σ < σ₀ + 2 * s * windows P.N ∧ (P.coord σ).win = v ∧
      ∀ x, (P.coord σ).waits (some x) = (x.testBit k == β) := by
  have hb : β.toNat ≤ 1 := Bool.toNat_le β
  have h1 : 2 * s * v + 2 * s ≤ 2 * s * windows P.N := by
    have := Nat.mul_le_mul_left (2 * s) (Nat.succ_le_of_lt hv); rwa [Nat.mul_succ] at this
  have hlt : 2 * k + β.toNat < 2 * s := by omega
  have e1 : (2 * k + β.toNat + 2 * s * v) / (2 * s) = v := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have e2 : (2 * k + β.toNat + 2 * s * v) % (2 * s) = 2 * k + β.toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have e := H.coord (2 * k + β.toNat + 2 * s * v) (by omega)
  rw [e1, e2] at e
  refine ⟨σ₀ + (2 * k + β.toNat + 2 * s * v), by omega, by omega, by rw [e], fun x => ?_⟩
  rw [e]
  have e3 : (2 * k + β.toNat) / 2 = k := by omega
  have e4 : decide ((2 * k + β.toNat) % 2 = 1) = β := by cases β <;> simp [Nat.add_mod]
  show (x.testBit ((2 * k + β.toNat) / 2) == decide ((2 * k + β.toNat) % 2 = 1)) = _
  rw [e3, e4]

end Phase

/-- Two consecutive slots of one phase have the same matching labels; the window does not go back. -/
theorem coord_succ {P : Par} (hN : 1 ≤ P.N) {σ : ℕ} (h : (P.coord (σ + 1)).first = false) :
    (∀ x, (P.coord (σ + 1)).Matches x ↔ (P.coord σ).Matches x) ∧
      (P.coord σ).win ≤ (P.coord (σ + 1)).win := by
  obtain ⟨σ₀, s, q, r, H, h1, h2⟩ := exists_phase hN (Nat.le_add_left 1 σ)
  have h3 : σ₀ ≤ σ := by
    by_contra hn
    have e : σ + 1 - σ₀ = 0 := by omega
    rw [H.coord_eq h1 h2] at h
    simp [e] at h
  exact ⟨fun x => (H.matches_iff h1 h2).trans (H.matches_iff h3 (by omega)).symm,
    H.win_mono h3 (by omega) h2⟩

namespace Par
variable (P : Par)

theorem due_le_due {σ σ' : ℕ} (h : σ < σ') : P.start σ + P.L ≤ P.due σ' := by
  induction σ', h using Nat.le_induction with
  | base => exact (P.due_succ σ).ge
  | succ m _ ih => have := P.due_succ m; have := P.due_le_start m; omega

theorem start_le_start {σ σ' : ℕ} (h : σ ≤ σ') : P.start σ ≤ P.start σ' := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := P.due_le_due h; have := P.due_le_start σ'; omega

theorem T_le_start (σ : ℕ) : P.T ≤ P.start σ := by unfold start due; omega

/-- the own clock from which on an agent in slot `σ` is back at a base -/
def home (σ : ℕ) : ℕ := P.start σ + P.N * (P.D + 1) + 2 * P.X + 4

theorem home_lt (σ : ℕ) : P.home σ + P.D + 1 < P.due (σ + 1) := by
  have := P.slot_fits; have := P.due_succ σ; unfold home; omega

theorem T_le_home (σ : ℕ) : P.T ≤ P.home σ := by have := P.T_le_start σ; unfold home; omega

end Par

/-! ## B. One round of the rule: hosts, drops and `last` -/

section core
variable {P : Par} {l N : ℕ} {c : Coord} {L : Finset ℕ} {s s' : St}

theorem look_mode : (look l c L s).mode = s.mode := by
  unfold look; split <;> (try split_ifs) <;> rfl

/-- **A calm view**: the agent has a host, the host is present, and no other matching label is. -/
def Calm (l : ℕ) (c : Coord) (L : Finset ℕ) (s : St) : Prop :=
  ∃ h, s.host = some h ∧ (h = l ∨ h ∈ L) ∧ ∀ x ∈ L, c.Matches x → x = h

theorem look_kept {x : ℕ} (h : s.host = some x) (hx : x = l ∨ x ∈ L) :
    (look l c L s).host = some x ∧ (look l c L s).drops = s.drops := by
  unfold look; rw [h]; dsimp only
  split_ifs with h1
  · exact absurd hx (not_or.2 h1)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem look_dropped {x : ℕ} (h : s.host = some x) (hx : ¬ (x = l ∨ x ∈ L)) :
    (look l c L s).host = none ∧
      (look l c L s).drops = (x, c.win) :: s.drops.filter fun p => p.1 ≠ x := by
  unfold look; rw [h]; dsimp only
  rw [ite_eq_left (not_or.1 hx)]
  exact ⟨rfl, rfl⟩

/-- Looking never brings a host. -/
theorem look_host_sub {x : ℕ} (h : (look l c L s).host = some x) : s.host = some x := by
  rcases hs : s.host with _ | z
  · rw [look_host_none hs] at h; cases h
  · by_cases hz : z = l ∨ z ∈ L
    · rw [(look_kept hs hz).1] at h; exact h
    · rw [(look_dropped hs hz).1] at h; cases h

theorem look_calm (h : Calm l c L s) : (look l c L s).last = s.last := by
  obtain ⟨x, h1, h2, h3⟩ := h
  unfold look; rw [h1]; dsimp only
  split_ifs with h4 h5
  · exact absurd h2 (not_or.2 h4)
  · obtain ⟨z, hz, hne, hm⟩ := h5; exact absurd (h3 z hz hm) hne
  · rfl

theorem look_noisy (h : ¬ Calm l c L s) : (look l c L s).last = c.win := by
  rcases hs : s.host with _ | x
  · rw [look_none hs]
  · unfold look; rw [hs]; dsimp only
    split_ifs with h4 h5
    · rfl
    · rfl
    · refine absurd ⟨x, hs, ?_, fun z hz hm => ?_⟩ h
      · by_contra hn; exact h4 (not_or.1 hn)
      · by_contra hn; exact h5 ⟨z, hz, hn, hm⟩

theorem note_last : (note N c L s).last = s.last := by unfold note; split_ifs <;> rfl

/-- A label that is noted was noted before or is on offer. -/
theorem note_cand {x n : ℕ} (h : (note N c L s).cand = some (x, n)) :
    s.cand = some (x, n) ∨ x ∈ offer N c s.drops L := by
  by_cases q : s.host = none ∧ s.cand = none ∧ (offer N c s.drops L).Nonempty
  · rw [note_pos rfl q.1 q.2.1 q.2.2] at h
    have := (Prod.mk.inj (Option.some.inj h)).1
    exact Or.inr (this ▸ Finset.min'_mem _ _)
  · rw [note_neg q] at h; exact Or.inl h

theorem enter_nf (h : c.first = false) : (enter l c s).host = s.host ∧ (enter l c s).last = s.last ∧
    (enter l c s).drops = s.drops ∧
    (enter l c s).mode = if c.waits s.host then .idle else .walk 0 := by
  unfold enter; simp [h]

/-- **What one round outside a tail does** to host, drops, `last` and the noted label: the slot goes on, or
an idle agent begins the next slot. `s₁` is the state after `look`. -/
def Core (P : Par) (l : ℕ) (L : Finset ℕ) (s s₁ s' : St) : Prop :=
  (s'.slot = s.slot ∧ s'.drops = s₁.drops ∧
    (s.mode = .idle → s'.mode = .idle ∨ s'.mode = .tail 0) ∧
    ((s'.host = s₁.host ∧ s'.last = s₁.last ∧ ∀ x n, s'.cand = some (x, n) →
        s.cand = some (x, n) ∨ x ∈ offer P.N (P.coord s.slot) s₁.drops L) ∨
      ∃ x n, s.mode = .back ∧ s.cand = some (x, n) ∧ s'.mode = .idle ∧ s'.host = some x ∧
        s'.last = (P.coord s.slot).win ∧ s'.cand = none)) ∨
  (s.mode = .idle ∧ P.due (s.slot + 1) ≤ s.clock ∧ s' = enter l (P.coord (s.slot + 1)) s₁)

theorem rule_core {D d : ℕ} {arr : Fin D → Fin D} {o : Multiset (Option ℕ × St)}
    (hm : ∀ k, s.mode ≠ .tail k) :
    Core P l (labelsOf o) s (look l (P.coord s.slot) (labelsOf o) s) (rule P l D d arr o s).1 := by
  rcases h : s.mode with _ | k | _ | k
  · rw [rule_idle h]
    split_ifs with h1 h2
    · exact Or.inl ⟨look_slot, rfl, fun _ => Or.inr rfl,
        Or.inl ⟨rfl, rfl, fun x n hx => Or.inl (look_cand.symm.trans hx)⟩⟩
    · exact Or.inr ⟨h, h1.due_le, rfl⟩
    · exact Or.inl ⟨look_slot, rfl, fun _ => Or.inl (look_mode.trans h),
        Or.inl ⟨rfl, rfl, fun x n hx => Or.inl (look_cand.symm.trans hx)⟩⟩
  · have key : ∀ x n, (note P.N (P.coord s.slot) (labelsOf o)
        (look l (P.coord s.slot) (labelsOf o) s)).cand = some (x, n) → s.cand = some (x, n) ∨
        x ∈ offer P.N (P.coord s.slot) (look l (P.coord s.slot) (labelsOf o) s).drops (labelsOf o) :=
      fun x n hx => (note_cand hx).imp_left fun h => look_cand.symm.trans h
    by_cases hk : k < P.U.length
    · rw [rule_walk_lt h hk]
      exact Or.inl ⟨note_slot.trans look_slot, note_drops, fun q => (by rw [h] at q; cases q),
        Or.inl ⟨note_host, note_last, key⟩⟩
    · rw [rule_walk_end h hk]
      exact Or.inl ⟨note_slot.trans look_slot, note_drops, fun q => (by rw [h] at q; cases q),
        Or.inl ⟨note_host, note_last, key⟩⟩
  · rw [rule_back h]
    split_ifs with h1
    · exact Or.inl ⟨look_slot, rfl, fun q => (by rw [h] at q; cases q),
        Or.inl ⟨rfl, rfl, fun x n hx => Or.inl (look_cand.symm.trans hx)⟩⟩
    · refine Or.inl ⟨(settle_slot _).trans look_slot, ?_, fun q => (by rw [h] at q; cases q), ?_⟩
      · unfold settle; split <;> rfl
      · rcases hc : s.cand with _ | ⟨x, n⟩
        · left
          have hc' : (look l (P.coord s.slot) (labelsOf o) s).cand = none := look_cand.trans hc
          refine ⟨by unfold settle; rw [hc'], by unfold settle; rw [hc'], fun x n hx => ?_⟩
          rw [settle_cand] at hx; cases hx
        · right
          have hc' : (look l (P.coord s.slot) (labelsOf o) s).cand = some (x, n) := look_cand.trans hc
          exact ⟨x, n, h, rfl, settle_mode _, by unfold settle; rw [hc'],
            by unfold settle; rw [hc'], settle_cand _⟩
  · exact absurd h (hm k)

/-- In a calm round nothing happens to host, drops and `last`. -/
theorem Core.calm (h : Core P l L s (look l (P.coord s.slot) L s) s') (hc : Calm l (P.coord s.slot) L s)
    (hx : s.host = none ∨ s.cand = none)
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false) :
    s'.last = s.last ∧ s'.host = s.host := by
  have h1 := look_calm hc
  obtain ⟨x, h2, h3, -⟩ := hc
  have h4 := look_kept (c := P.coord s.slot) h2 h3
  rcases h with ⟨-, -, -, ⟨a, b, -⟩ | ⟨z, n, -, hz, -⟩⟩ | ⟨-, -, rfl⟩
  · exact ⟨b.trans h1, a.trans (h4.1.trans h2.symm)⟩
  · rcases hx with hx | hx
    · rw [hx] at h2; cases h2
    · rw [hx] at hz; cases hz
  · have := enter_nf (l := l) (s := look l (P.coord s.slot) L s)
      (hf (by show (look _ _ _ _).slot + 1 ≠ _; rw [look_slot]; omega))
    exact ⟨this.2.1.trans h1, this.1.trans (h4.1.trans h2.symm)⟩

/-- In every other round `last` becomes the present window. -/
theorem Core.noisy (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hc : ¬ Calm l (P.coord s.slot) L s)
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false) :
    s'.last = (P.coord s.slot).win := by
  have h1 := look_noisy hc
  rcases h with ⟨-, -, -, ⟨a, b, -⟩ | ⟨z, n, -, hz, -, -, h, -⟩⟩ | ⟨-, -, rfl⟩
  · exact b.trans h1
  · exact h
  · have := enter_nf (l := l) (s := look l (P.coord s.slot) L s)
      (hf (by show (look _ _ _ _).slot + 1 ≠ _; rw [look_slot]; omega))
    exact this.2.1.trans h1

/-- Where a host comes from inside a phase: it is the old one and was present, or it was noted. -/
theorem Core.host_some (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false) {x : ℕ} (hx : s'.host = some x) :
    (s.host = some x ∧ (x = l ∨ x ∈ L)) ∨
      (s.mode = .back ∧ s'.mode = .idle ∧ s'.slot = s.slot ∧ ∃ n, s.cand = some (x, n)) := by
  have key : (look l (P.coord s.slot) L s).host = some x → s.host = some x ∧ (x = l ∨ x ∈ L) := by
    intro q
    have q1 := look_host_sub q
    refine ⟨q1, ?_⟩
    by_contra hn
    rw [(look_dropped q1 hn).1] at q; cases q
  rcases h with ⟨e, -, -, ⟨a, b, -⟩ | ⟨z, n, h1, hz, h2, h3, -, -⟩⟩ | ⟨-, -, rfl⟩
  · exact Or.inl (key (a.symm.trans hx))
  · rw [h3] at hx; obtain rfl := Option.some.inj hx; exact Or.inr ⟨h1, h2, e, n, hz⟩
  · have := enter_nf (l := l) (s := look l (P.coord s.slot) L s)
      (hf (by show (look _ _ _ _).slot + 1 ≠ _; rw [look_slot]; omega))
    exact Or.inl (key (this.1.symm.trans hx))

/-- The drops inside a phase: those after `look`. -/
theorem Core.drops_eq (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false) :
    s'.drops = (look l (P.coord s.slot) L s).drops := by
  rcases h with ⟨-, h, -⟩ | ⟨-, -, rfl⟩
  · exact h
  · exact (enter_nf (l := l) (s := look l (P.coord s.slot) L s)
      (hf (by show (look _ _ _ _).slot + 1 ≠ _; rw [look_slot]; omega))).2.2.1

/-- A present host is kept. -/
theorem Core.host_kept (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false)
    (hx : s.host = none ∨ s.cand = none) {x : ℕ} (h1 : s.host = some x) (h2 : x = l ∨ x ∈ L) :
    s'.host = some x := by
  have h4 := look_kept (c := P.coord s.slot) h1 h2
  rcases h with ⟨-, -, -, ⟨a, b, -⟩ | ⟨z, n, -, hz, -⟩⟩ | ⟨-, -, rfl⟩
  · exact a.trans h4.1
  · rcases hx with hx | hx
    · rw [hx] at h1; cases h1
    · rw [hx] at hz; cases hz
  · exact (enter_nf (l := l) (s := look l (P.coord s.slot) L s)
      (hf (by show (look _ _ _ _).slot + 1 ≠ _; rw [look_slot]; omega))).1.trans h4.1

/-- **The cooldown**: `x` was dropped in a window `≥ v`, is not the host and is not noted. -/
def Cooling (x v : ℕ) (s : St) : Prop :=
  (∃ v₀, v ≤ v₀ ∧ (x, v₀) ∈ s.drops) ∧ s.host ≠ some x ∧ ∀ n, s.cand ≠ some (x, n)

theorem not_offer {x v : ℕ} {dr : List (ℕ × ℕ)} (h : ∃ v₀, v ≤ v₀ ∧ (x, v₀) ∈ dr)
    (hw : c.win ≤ v + cool N) : x ∉ offer N c dr L := by
  intro hx
  obtain ⟨v₀, h1, h2⟩ := h
  have := (Finset.mem_filter.1 hx).2.2.2 (x, v₀) h2 rfl
  dsimp only at this
  omega

/-- Up to window `v + 2N` a label dropped in a window `≥ v` is not taken again. -/
theorem Core.cooling (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false) {x v : ℕ}
    (hw : (P.coord s.slot).win ≤ v + cool P.N) (hc : Cooling x v s) : Cooling x v s' := by
  obtain ⟨⟨v₀, h1, h2⟩, h3, h4⟩ := hc
  have hd : ∃ v₀, v ≤ v₀ ∧ (x, v₀) ∈ (look l (P.coord s.slot) L s).drops := by
    refine ⟨v₀, h1, ?_⟩
    rcases hs : s.host with _ | z
    · rw [look_drops hs]; exact h2
    · by_cases hz : z = l ∨ z ∈ L
      · rw [(look_kept hs hz).2]; exact h2
      · rw [(look_dropped hs hz).2]
        refine List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h2, ?_⟩)
        have : x ≠ z := fun e => h3 (e ▸ hs)
        simpa using this
  refine ⟨by rw [h.drops_eq hf]; exact hd, fun q => ?_, fun n q => ?_⟩
  · rcases h.host_some hf q with h | ⟨-, -, -, n, h⟩
    · exact h3 h.1
    · exact h4 n h
  · rcases h with ⟨-, -, -, ⟨-, -, h⟩ | ⟨z, m, -, -, -, -, -, h⟩⟩ | ⟨-, -, rfl⟩
    · rcases h x n q with h | h
      · exact h4 n h
      · exact not_offer hd hw h
    · rw [h] at q; cases q
    · cases q

/-- A host is kept, or it is dropped and cools down. -/
theorem Core.hold (h : Core P l L s (look l (P.coord s.slot) L s) s')
    (hf : s'.slot ≠ s.slot → (P.coord (s.slot + 1)).first = false)
    (hx : s.host = none ∨ s.cand = none) {x v : ℕ} (h1 : s.host = some x)
    (hv : v ≤ (P.coord s.slot).win) : s'.host = some x ∨ Cooling x v s' := by
  by_cases h2 : x = l ∨ x ∈ L
  · exact Or.inl (h.host_kept hf hx h1 h2)
  · right
    have hcn : s.cand = none := hx.resolve_left (by rw [h1]; simp)
    have h3 := look_dropped (c := P.coord s.slot) h1 h2
    have hd : ∃ v₀, v ≤ v₀ ∧ (x, v₀) ∈ (look l (P.coord s.slot) L s).drops :=
      ⟨_, hv, by rw [h3.2]; exact List.mem_cons_self⟩
    have hd' : ∃ v₀, (P.coord s.slot).win ≤ v₀ ∧ (x, v₀) ∈ (look l (P.coord s.slot) L s).drops :=
      ⟨_, le_rfl, by rw [h3.2]; exact List.mem_cons_self⟩
    refine ⟨by rw [h.drops_eq hf]; exact hd, fun q => ?_, fun n q => ?_⟩
    · rcases h.host_some hf q with h | ⟨-, -, -, n, h⟩
      · exact h2 h.2
      · rw [hcn] at h; cases h
    · rcases h with ⟨-, -, -, ⟨-, -, h⟩ | ⟨z, m, -, -, -, -, -, h⟩⟩ | ⟨-, -, rfl⟩
      · rcases h x n q with h | h
        · rw [hcn] at h; cases h
        · exact not_offer hd' (Nat.le_add_right _ _) h
      · rw [h] at q; cases q
      · cases q

/-! ## C. What host, noted label, drops and `last` say about the slot -/

/-- **The invariant of the labels**: host and noted label match in the phase and are labels of the world
(`Λ`); the noted label waits in this slot; an agent whose own label matches is its own host; `last` and
the windows of the drops are not later than the present window. -/
structure Inv (P : Par) (l : ℕ) (Λ : ℕ → Prop) (s : St) : Prop where
  host : ∀ x, s.host = some x → (P.coord s.slot).Matches x ∧ Λ x
  cand : ∀ x n, s.cand = some (x, n) → (P.coord s.slot).Matches x ∧ Λ x ∧
    (P.coord s.slot).waits (some x) = true
  own : (P.coord s.slot).Matches l → s.host = some l
  last : s.last ≤ (P.coord s.slot).win
  drops : ∀ p ∈ s.drops, p.2 ≤ (P.coord s.slot).win

variable {Λ : ℕ → Prop}

theorem Inv.look (h : Inv P l Λ s) : Inv P l Λ (look l (P.coord s.slot) L s) := by
  have e : (WeakKnown.look l (P.coord s.slot) L s).slot = s.slot := look_slot
  constructor <;> rw [e]
  · exact fun x hx => h.host x (look_host_sub hx)
  · exact fun x n hx => h.cand x n (look_cand.symm.trans hx)
  · exact fun hl => (look_kept (h.own hl) (Or.inl rfl)).1
  · by_cases hc : Calm l (P.coord s.slot) L s
    · rw [look_calm hc]; exact h.last
    · rw [look_noisy hc]
  · rcases hs : s.host with _ | z
    · rw [look_drops hs]; exact h.drops
    · by_cases hz : z = l ∨ z ∈ L
      · rw [(look_kept hs hz).2]; exact h.drops
      · rw [(look_dropped hs hz).2]
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact le_rfl
        · exact h.drops p (List.mem_filter.1 hp).1

theorem Inv.enter (hN : 1 ≤ P.N) (hl : Λ l) (h : Inv P l Λ s) :
    Inv P l Λ (enter l (P.coord (s.slot + 1)) s) := by
  have e : (WeakKnown.enter l (P.coord (s.slot + 1)) s).slot = s.slot + 1 := rfl
  rcases hf : (P.coord (s.slot + 1)).first with _ | _
  · obtain ⟨h1, h2, h3, -⟩ := enter_nf (l := l) (s := s) hf
    obtain ⟨h4, h5⟩ := coord_succ hN hf
    constructor <;> rw [e]
    · intro x hx; rw [h1] at hx; rw [h4]; exact h.host x hx
    · intro x n hx; cases hx
    · intro q; rw [h1]; exact h.own ((h4 l).1 q)
    · rw [h2]; exact h.last.trans h5
    · rw [h3]; exact fun p hp => (h.drops p hp).trans h5
  · have h1 : (WeakKnown.enter l (P.coord (s.slot + 1)) s).host =
        if (P.coord (s.slot + 1)).Matches l then some l else none := by
      unfold WeakKnown.enter; simp [hf]
    constructor <;> rw [e]
    · intro x hx
      rw [h1] at hx
      split_ifs at hx with q
      obtain rfl := Option.some.inj hx
      exact ⟨q, hl⟩
    · intro x n hx; cases hx
    · intro q; rw [h1, ite_eq_left q]
    · unfold WeakKnown.enter; simp [hf]
    · unfold WeakKnown.enter; simp [hf]

/-- One round keeps the invariant. -/
theorem Inv.step {D d : ℕ} {arr : Fin D → Fin D} {o : Multiset (Option ℕ × St)} (hN : 1 ≤ P.N)
    (hl : Λ l) (ho : ∀ x ∈ labelsOf o, Λ x) (hx : s.host = none ∨ s.cand = none) (h : Inv P l Λ s) :
    Inv P l Λ (rule P l D d arr o s).1 := by
  by_cases ht : ∃ k, s.mode = .tail k
  · obtain ⟨k, hk⟩ := ht
    have h0 : Inv P l Λ { s with clock := s.clock + 1 } := ⟨h.host, h.cand, h.own, h.last, h.drops⟩
    rw [rule_tail hk]
    split_ifs
    · exact ⟨h.host, h.cand, h.own, h.last, h.drops⟩
    · exact h0.enter hN hl
  · rw [not_exists] at ht
    have hc := rule_core (P := P) (l := l) (d := d) (arr := arr) (o := o) ht
    have h1 := h.look (L := labelsOf o)
    have e : (WeakKnown.look l (P.coord s.slot) (labelsOf o) s).slot = s.slot := look_slot
    have h2 := h1.host
    have h3 := h1.own
    have h4 := h1.last
    have h5 := h1.drops
    rw [e] at h2 h3 h4 h5
    rcases hc with ⟨a, b, -, ⟨c1, c2, c3⟩ | ⟨x, n, -, c1, -, c2, c3, c4⟩⟩ | ⟨-, -, c⟩
    · constructor <;> rw [a]
      · rw [c1]; exact h2
      · intro x n q
        rcases c3 x n q with q | q
        · exact h.cand x n q
        · obtain ⟨q1, q2, q3, -⟩ := Finset.mem_filter.1 q
          exact ⟨q2, ho x q1, q3⟩
      · rw [c1]; exact h3
      · rw [c2]; exact h4
      · rw [b]; exact h5
    · constructor <;> rw [a]
      · intro z q; rw [c2] at q; obtain rfl := Option.some.inj q
        exact ⟨(h.cand _ n c1).1, (h.cand _ n c1).2.1⟩
      · intro z m q; rw [c4] at q; cases q
      · intro q
        rcases hx with hx | hx
        · rw [h.own q] at hx; cases hx
        · rw [hx] at c1; cases c1
      · rw [c3]
      · rw [b]; exact h5
    · rw [c]
      have := h1.enter hN hl
      rwa [e] at this

theorem inv_start : Inv P l Λ (St.start P.T) := by
  refine ⟨fun x hx => (by cases hx), fun x n hx => (by cases hx), fun h => ?_, Nat.zero_le _,
    fun p hp => (by cases hp)⟩
  have h0 : P.coord 0 = WeakKnown.coord P.N 0 := by unfold Par.coord; rfl
  have h' : (P.coord 0).Matches l := h
  rw [h0] at h'
  exact absurd h' (not_matches_slot_zero _ _)

end core

/-! ## D. One round of a nonfaulty agent in a run -/

namespace Setting
variable {P : Par} {R : Setting P} {i j : R.Ag} {u u' t σ x : ℕ}

theorem lab_inj {a a' : R.Ag} (h : R.lab a = R.lab a') : a = a' :=
  Fin.cast_injective R.agents (R.labels h)

theorem N_pos (i : R.Ag) : 1 ≤ P.N := (R.pos 0 i).pos.trans_le R.size

theorem mem_near : x ∈ R.near u i ↔ ∃ a, a ≠ i ∧ R.pos u a = R.pos u i ∧ R.lab a = x := by
  have hl : ∀ a, (shown R.e u a).1 = some (R.lab a) := fun a => R.run.labels trivial u a
  unfold near labelsOf others
  simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, h3⟩
    rw [hl] at h3
    exact ⟨a, h1, h2, Option.some.inj h3⟩
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, by rw [hl, h3]⟩

/-- A label is the own one or seen iff its agent is at the node: under weak faults labels are true. -/
theorem present_iff : (x = R.lab i ∨ x ∈ R.near u i) ↔ ∃ a, R.lab a = x ∧ R.pos u a = R.pos u i := by
  rw [mem_near]
  constructor
  · rintro (h | ⟨a, -, h1, h2⟩)
    · exact ⟨i, h.symm, rfl⟩
    · exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩
    by_cases ha : a = i
    · exact Or.inl (by rw [← h1, ha])
    · exact Or.inr ⟨a, ha, h2, h1⟩

theorem present_congr (h : R.pos u i = R.pos u j) :
    (x = R.lab i ∨ x ∈ R.near u i) ↔ (x = R.lab j ∨ x ∈ R.near u j) := by
  rw [present_iff, present_iff, h]

theorem clock_eq (hi : i ∉ R.F) (h : R.Live u i) : (R.st u i).clock = P.T + (u - R.enter i) :=
  (R.sound hi h).2

theorem excl (hi : i ∉ R.F) (h : R.Live u i) : (R.st u i).host = none ∨ (R.st u i).cand = none :=
  (R.sound hi h).1.2.1

/-- The next state, with the labels at the node written as `near`. -/
theorem step_core (hi : i ∉ R.F) (hl : R.Live (u + 1) i) (hu : R.enter i ≤ u)
    (hm : ∀ k, (R.st u i).mode ≠ .tail k) :
    Core P (R.lab i) (R.near u i) (R.st u i)
      (look (R.lab i) (P.coord (R.st u i).slot) (R.near u i) (R.st u i)) (R.st (u + 1) i) := by
  have h := rule_core (P := P) (l := R.lab i) (d := R.w.G.degree (R.pos u i))
    (arr := (PortGraph.mask R.w.G).rev (R.pos u i)) (o := lift R.π (others R.e u i)) hm
  rw [← R.st_succ hi hl hu, labelsOf_lift] at h
  exact h

/-- The invariant of the labels holds in every round. -/
theorem inv (hi : i ∉ R.F) (h : R.Live u i) :
    Inv P (R.lab i) (fun x => ∃ a, R.lab a = x) (R.st u i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
  induction d with
  | zero =>
    have e : R.st (R.enter i + 0) i = St.start P.T := R.fresh i hi
    rw [e]; exact inv_start
  | succ d ih =>
    have h0 := h.mono (u := R.enter i + d) (Nat.le_add_right _ _) (by omega)
    rw [← Nat.add_assoc] at h ⊢
    rw [R.st_succ hi h (Nat.le_add_right _ _)]
    refine (ih h0).step (N_pos i) ⟨i, rfl⟩ (fun x hx => ?_) (excl hi h0)
    rw [labelsOf_lift] at hx
    obtain ⟨a, -, -, h3⟩ := mem_near.1 hx
    exact ⟨a, h3⟩

/-- One round in any mode. -/
theorem step_any (hi : i ∉ R.F) (hl : R.Live (u + 1) i) (hu : R.enter i ≤ u) :
    ((∀ k, (R.st u i).mode ≠ .tail k) ∧ Core P (R.lab i) (R.near u i) (R.st u i)
      (look (R.lab i) (P.coord (R.st u i).slot) (R.near u i) (R.st u i)) (R.st (u + 1) i)) ∨
    (∃ k, (R.st u i).mode = .tail k ∧ (P.coord ((R.st u i).slot + 1)).first = true ∧
      (((R.st (u + 1) i).slot = (R.st u i).slot ∧ (R.st (u + 1) i).mode = .tail (k + 1)) ∨
        (R.st (u + 1) i).slot = (R.st u i).slot + 1)) := by
  by_cases ht : ∃ k, (R.st u i).mode = .tail k
  · right
    obtain ⟨k, hk⟩ := ht
    have h3 := (R.sound hi (hl.mono hu (Nat.le_succ u))).1.2.2
    rw [hk] at h3
    refine ⟨k, hk, h3.2.2.2.1.2, ?_⟩
    rw [R.st_succ hi hl hu, rule_tail hk]
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr rfl
  · rw [not_exists] at ht
    exact Or.inl ⟨ht, step_core hi hl hu ht⟩

theorem slot_step (hi : i ∉ R.F) (hl : R.Live (u + 1) i) (hu : R.enter i ≤ u) :
    (R.st (u + 1) i).slot = (R.st u i).slot ∨ (R.st (u + 1) i).slot = (R.st u i).slot + 1 := by
  rcases step_any hi hl hu with ⟨-, h⟩ | ⟨k, -, -, h | h⟩
  · rcases h with h | ⟨-, -, h⟩
    · exact Or.inl h.1
    · right; rw [h]; show (look _ _ _ _).slot + 1 = _; rw [look_slot]
  · exact Or.inl h.1
  · exact Or.inr h

theorem slot_mono (hi : i ∉ R.F) (hl : R.Live u' i) (hu : R.enter i ≤ u) (h : u ≤ u') :
    (R.st u i).slot ≤ (R.st u' i).slot := by
  induction u', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have := ih (hl.mono (hu.trans hm) (Nat.le_succ m))
    rcases slot_step hi hl (hu.trans hm) with h | h <;> omega

theorem lt_of_slot (hi : i ∉ R.F) (hl : R.Live u i) (hu : R.enter i ≤ u')
    (h : (R.st u i).slot < (R.st u' i).slot) : u < u' := by
  by_contra hn
  exact absurd (slot_mono hi hl hu (not_lt.1 hn)) (not_le.2 h)

/-- No tail in a slot that is not the last one of its phase. -/
theorem no_tail (hi : i ∉ R.F) (hl : R.Live u i) (h : (P.coord ((R.st u i).slot + 1)).first = false)
    (k : ℕ) : (R.st u i).mode ≠ .tail k := by
  intro hk
  have h3 := (R.sound hi hl).1.2.2
  rw [hk] at h3
  have := h3.2.2.2.1.2
  rw [h] at this; cases this

/-- In one slot, a tail goes on. -/
theorem tail_range (hi : i ∉ R.F) (hl : R.Live u' i) (hu : R.enter i ≤ u) (h : u ≤ u')
    (hm : ∃ k, (R.st u i).mode = .tail k) (hs : (R.st u' i).slot = (R.st u i).slot) :
    ∃ k, (R.st u' i).mode = .tail k := by
  induction u', h using Nat.le_induction with
  | base => exact hm
  | succ m h1 ih =>
    have hlm := hl.mono (hu.trans h1) (Nat.le_succ m)
    have a := slot_mono hi hlm hu h1
    have b := slot_mono hi hl (hu.trans h1) (Nat.le_succ m)
    obtain ⟨k, hk⟩ := ih hlm (by omega)
    rcases step_any hi hl (hu.trans h1) with ⟨h, -⟩ | ⟨k, -, -, h | h⟩
    · exact absurd hk (h k)
    · exact ⟨_, h.2⟩
    · omega

/-- In one slot, an idle agent stays idle on its node, and it gets no host. -/
theorem idle_range (hi : i ∉ R.F) (hl : R.Live u' i) (hu : R.enter i ≤ u) (h : u ≤ u')
    (hm : (R.st u i).mode = .idle) (hs : (R.st u' i).slot = (R.st u i).slot)
    (hf : (P.coord ((R.st u i).slot + 1)).first = false) :
    (R.st u' i).mode = .idle ∧ ∀ x, (R.st u' i).host = some x → (R.st u i).host = some x := by
  induction u', h using Nat.le_induction with
  | base => exact ⟨hm, fun x hx => hx⟩
  | succ m h1 ih =>
    have hlm := hl.mono (hu.trans h1) (Nat.le_succ m)
    have a := slot_mono hi hlm hu h1
    have b := slot_mono hi hl (hu.trans h1) (Nat.le_succ m)
    have e : (R.st m i).slot = (R.st u i).slot := by omega
    obtain ⟨h2, h3⟩ := ih hlm e
    have hc := step_core hi hl (hu.trans h1) (no_tail hi hlm (by rw [e]; exact hf))
    refine ⟨?_, fun x hx => h3 x ?_⟩
    · rcases hc with ⟨-, -, h, -⟩ | ⟨-, -, h⟩
      · rcases h h2 with h | h
        · exact h
        · exact absurd h (no_tail hi hl (by rw [hs]; exact hf) 0)
      · have : (R.st (m + 1) i).slot = (R.st m i).slot + 1 := by
          rw [h]; show (look _ _ _ _).slot + 1 = _; rw [look_slot]
        omega
    · rcases hc.host_some (fun q => absurd (hs.trans e.symm) q) hx with h | ⟨h, -⟩
      · exact h.1
      · rw [h2] at h; cases h

/-- **Entry into a slot** that does not begin a phase. -/
theorem entry (hi : i ∉ R.F) (hl : R.Live t i) (hσ : σ + 1 ≤ (R.st t i).slot)
    (hf : (P.coord (σ + 1)).first = false) :
    ∃ v, R.enter i ≤ v ∧ v < t ∧ (R.st v i).slot = σ ∧ P.due (σ + 1) ≤ (R.st v i).clock ∧
      (R.st v i).clock ≤ P.due (σ + 1) + P.N * (P.D + 1) ∧ (R.st (v + 1) i).slot = σ + 1 ∧
      (R.st (v + 1) i).mode =
        if (P.coord (σ + 1)).waits (R.st (v + 1) i).host then .idle else .walk 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl.1
  induction d with
  | zero =>
    have e : R.st (R.enter i + 0) i = St.start P.T := R.fresh i hi
    rw [e] at hσ
    exact absurd (show σ + 1 ≤ 0 from hσ) (by omega)
  | succ d ih =>
    have h0 := hl.mono (u := R.enter i + d) (Nat.le_add_right _ _) (by omega)
    by_cases h1 : σ + 1 ≤ (R.st (R.enter i + d) i).slot
    · obtain ⟨v, a, b, c⟩ := ih h0 h1
      exact ⟨v, a, by omega, c⟩
    · rw [← Nat.add_assoc] at hl hσ ⊢
      have h2 := slot_step hi hl (Nat.le_add_right _ _)
      have h3 : (R.st (R.enter i + d) i).slot = σ := by omega
      refine ⟨R.enter i + d, Nat.le_add_right _ _, Nat.lt_succ_self _, h3, ?_⟩
      have hc := step_core hi hl (Nat.le_add_right _ _) (no_tail hi h0 (by rw [h3]; exact hf))
      rcases hc with ⟨h, -⟩ | ⟨h4, h5, h6⟩
      · omega
      · have hs := (R.sound hi h0).1.2.2
        rw [h4] at hs
        rw [h3] at h5 h6
        have h7 := hs.2.2
        rw [h3] at h7
        have h8 := enter_nf (l := R.lab i)
          (s := look (R.lab i) (P.coord σ) (R.near (R.enter i + d) i) (R.st (R.enter i + d) i)) hf
        refine ⟨h5, h7, by omega, ?_⟩
        rw [h6, h8.1, h8.2.2.2]

/-! ## E. The clock tells the slot -/

theorem slot_ge (hi : i ∉ R.F) (hl : R.Live u i) (h : P.home σ ≤ (R.st u i).clock) :
    σ ≤ (R.st u i).slot := by
  by_contra hn
  obtain ⟨⟨h1, -, h3⟩, -⟩ := R.sound hi hl
  have a : P.start ((R.st u i).slot + 1) ≤ P.start σ := P.start_le_start (by omega)
  have b := P.due_le_start ((R.st u i).slot + 1)
  have c := P.slot_fits
  have d := P.due_succ (R.st u i).slot
  unfold Par.home at h
  rcases hm : (R.st u i).mode with _ | k | _ | k <;> rw [hm] at h3
  · have := h3.2.2; omega
  · obtain ⟨h4, -, h5, -⟩ := h3; omega
  · have h4 : (R.st u i).clock + (R.st u i).stack.length ≤
      P.start (R.st u i).slot + P.N * (P.D + 1) + 2 + (2 * P.X + 1) := h3
    omega
  · obtain ⟨-, -, h4, h5, -, h6⟩ := h3
    have e : P.start ((R.st u i).slot + 1) = P.due ((R.st u i).slot + 1) + P.E := by
      unfold Par.start; rw [ite_eq_left h5]
    omega

theorem slot_le (hi : i ∉ R.F) (hl : R.Live u i) (h : (R.st u i).clock < P.due (σ + 1)) :
    (R.st u i).slot ≤ σ := by
  by_contra hn
  have h1 := (R.sound hi hl).1.1
  have a := P.start_le_start (show σ + 1 ≤ (R.st u i).slot by omega)
  have b := P.due_le_start (σ + 1)
  omega

/-- From clock `home σ` on an agent in slot `σ` is idle (or the phase is over). -/
theorem idle_of_home (hi : i ∉ R.F) (hl : R.Live u i) (hs : (R.st u i).slot = σ)
    (h : P.home σ ≤ (R.st u i).clock) (hf : (P.coord (σ + 1)).first = false) :
    (R.st u i).mode = .idle := by
  have h3 := (R.sound hi hl).1.2.2
  unfold Par.home at h
  rcases hm : (R.st u i).mode with _ | k | _ | k
  · rfl
  · rw [hm] at h3; obtain ⟨h4, -, h5, -⟩ := h3; rw [hs] at h5; omega
  · rw [hm] at h3
    have h4 : (R.st u i).clock + (R.st u i).stack.length ≤
      P.start (R.st u i).slot + P.N * (P.D + 1) + 2 + (2 * P.X + 1) := h3
    rw [hs] at h4; omega
  · exact absurd hm (no_tail hi hl (by rw [hs]; exact hf) k)

/-- **An agent at rest**: from clock `home σ` on, through a slot `σ + 1` in which it waits, an agent stays
on one node. -/
theorem rest (hi : i ∉ R.F) (hl : R.Live u' i) (hu : R.enter i ≤ u) (h : u ≤ u')
    (hc : P.home σ ≤ (R.st u i).clock) (hs : (R.st u' i).slot ≤ σ + 1)
    (hf : (P.coord (σ + 1)).first = false)
    (hw : ∀ r, u ≤ r → r ≤ u' → (R.st r i).slot = σ + 1 → (R.st r i).mode = .idle) :
    R.pos u' i = R.pos u i := by
  induction u', h using Nat.le_induction with
  | base => rfl
  | succ m h1 ih =>
    have hlm := hl.mono (hu.trans h1) (Nat.le_succ m)
    have b := slot_mono hi hl (hu.trans h1) (Nat.le_succ m)
    have c1 := clock_eq hi hlm
    have c2 := clock_eq hi (hl.mono hu (by omega))
    have a := slot_ge (σ := σ) hi hlm (by omega)
    have hm : (R.st m i).mode = .idle := by
      rcases Nat.lt_or_ge σ (R.st m i).slot with q | q
      · exact hw m h1 (Nat.le_succ m) (by omega)
      · exact idle_of_home hi hlm (le_antisymm q a) (by omega) hf
    rw [((baseStatement P R i hi m hlm).1 hm hl)]
    exact ih hlm (by omega) fun r h2 h3 => hw r h2 (h3.trans (Nat.le_succ m))

/-- A present host is kept. -/
theorem keep_host (hi : i ∉ R.F) (hl : R.Live (u + 1) i) (hu : R.enter i ≤ u)
    (hf : (P.coord ((R.st u i).slot + 1)).first = false) (h1 : (R.st u i).host = some x)
    (h2 : x = R.lab i ∨ x ∈ R.near u i) : (R.st (u + 1) i).host = some x := by
  have hlu := hl.mono hu (Nat.le_succ u)
  exact (step_core hi hl hu (no_tail hi hlu hf)).host_kept (fun _ => hf) (excl hi hlu) h1 h2

/-- A host that is kept was present. -/
theorem held (hi : i ∉ R.F) (hl : R.Live (u + 1) i) (hu : R.enter i ≤ u)
    (hf : (P.coord ((R.st u i).slot + 1)).first = false) (h1 : (R.st u i).host = some x)
    (h2 : (R.st (u + 1) i).host = some x) : x = R.lab i ∨ x ∈ R.near u i := by
  have hlu := hl.mono hu (Nat.le_succ u)
  rcases (step_core hi hl hu (no_tail hi hlu hf)).host_some (fun _ => hf) h2 with h | ⟨-, -, -, n, h⟩
  · exact h.2
  · rcases excl hi hlu with q | q
    · rw [q] at h1; cases h1
    · rw [q] at h; cases h

/-- **Quiet windows, read backwards** (R4 and the definition of `last`). If `last` of an agent at time `t` is
smaller than the window of an earlier round `u` of the same phase, then its view in round `u` was calm,
and it has had the same host since. -/
theorem quiet_back {σ₀ s q r : ℕ} (H : Phase P σ₀ s q r) (hi : i ∉ R.F) (hl : R.Live t i)
    (ht : (R.st t i).slot < σ₀ + 2 * s * windows P.N) (hnt : ∀ k, (R.st t i).mode ≠ .tail k)
    (hu : R.enter i ≤ u) (h : u ≤ t) (h0 : σ₀ ≤ (R.st u i).slot) :
    (R.st u i).last ≤ (R.st t i).last ∧
      ((R.st t i).last < (P.coord (R.st u i).slot).win → (R.st u i).host = (R.st t i).host ∧
        (u < t → Calm (R.lab i) (P.coord (R.st u i).slot) (R.near u i) (R.st u i))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d generalizing u with
  | zero => exact ⟨le_rfl, fun _ => ⟨rfl, fun h => absurd h (lt_irrefl _)⟩⟩
  | succ d ih =>
    have e : u + (d + 1) = u + 1 + d := by omega
    rw [e] at hl ht hnt ⊢
    have hlu := hl.mono hu (by omega)
    have hl1 : R.Live (u + 1) i := hl.mono (by omega) (by omega)
    have a := slot_mono hi hl1 hu (Nat.le_succ u)
    have b := slot_mono hi hl (by omega : R.enter i ≤ u + 1) (Nat.le_add_right _ d)
    obtain ⟨h1, h2⟩ := ih (by omega) (h0.trans a) hl ht hnt
    have hm : ∀ k, (R.st u i).mode ≠ .tail k := by
      intro k hk
      by_cases hq : (R.st (u + 1 + d) i).slot = (R.st u i).slot
      · obtain ⟨k', hk'⟩ := tail_range hi hl hu (by omega) ⟨k, hk⟩ hq
        exact hnt k' hk'
      · exact no_tail hi hlu (H.nf h0 (by omega)) k hk
    have hf : (R.st (u + 1) i).slot ≠ (R.st u i).slot → (P.coord ((R.st u i).slot + 1)).first = false :=
      fun hq => H.nf h0 (by omega)
    have hc := step_core hi hl1 hu hm
    have hw := H.win_mono h0 a (b.trans_lt ht)
    by_cases hq : Calm (R.lab i) (P.coord (R.st u i).slot) (R.near u i) (R.st u i)
    · obtain ⟨c1, c2⟩ := hc.calm hq (excl hi hlu) hf
      rw [c1] at h1
      exact ⟨h1, fun h => ⟨c2.symm.trans (h2 (h.trans_le hw)).1, fun _ => hq⟩⟩
    · have c1 := hc.noisy hq hf
      rw [c1] at h1
      exact ⟨((inv hi hlu).last).trans h1, fun h => absurd h1 (not_le.2 h)⟩

end Setting

/-! ## F. Common ends of slots and lockstep (P3.1, P3.2) -/

namespace Setting
variable {P : Par} {R : Setting P} {i j : R.Ag} {t : ℕ}

/-- Two nonfaulty agents on one node in one slot have the same condition for the end of the slot. -/
theorem starts_iff (hC : R.Close) (hi : i ∉ R.F) (hj : j ∉ R.F) (hli : R.Live t i) (hlj : R.Live t j)
    (hp : R.pos t i = R.pos t j) (hs : (R.st t i).slot = (R.st t j).slot) :
    Starts P (R.st t i) (lift R.π (others R.e t i)) ↔ Starts P (R.st t j) (lift R.π (others R.e t j)) := by
  have h := congrArg (Multiset.map fun x : Option ℕ × R.S => (x.1, R.π x.2)) (others_of_same_node (e := R.e) hp)
  rw [Multiset.map_cons, Multiset.map_cons] at h
  have c1 := clock_eq hi hli
  have c2 := clock_eq hj hlj
  have c3 := hC i hi j hj
  have c4 := hC j hj i hi
  have c5 := hli.1
  have c6 := hlj.1
  exact starts_congr h hs (by omega) (by omega)

/-- An idle agent ends its slot iff the end condition holds. -/
theorem endsSlot_iff (hi : i ∉ R.F) (hl : R.Live (t + 1) i) (hu : R.enter i ≤ t)
    (hm : (R.st t i).mode = .idle) :
    R.EndsSlot t i ↔ Starts P (R.st t i) (lift R.π (others R.e t i)) := by
  unfold EndsSlot
  rw [R.st_succ hi hl hu, rule_idle hm]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => Or.inr rfl⟩
  · refine ⟨fun _ => h1, fun _ => Or.inl ?_⟩
    show (look _ _ _ _).slot + 1 = _
    rw [look_slot]
  · refine ⟨fun h => ?_, fun h => absurd h h1⟩
    dsimp only at h
    rw [look_slot, look_mode, hm] at h
    rcases h with h | h
    · omega
    · cases h

end Setting

/-- **P3.1, common ends of slots.** -/
theorem commonStartStatement : CommonStartStatement := by
  intro P R hC i hi j hj t hu hv hli hlj hp hs hm hm'
  rw [Setting.endsSlot_iff hi hli hu hm, Setting.endsSlot_iff hj hlj hv hm']
  exact Setting.starts_iff hC hi hj (hli.mono hu (Nat.le_succ t)) (hlj.mono hv (Nat.le_succ t)) hp hs

/-- Two agents on one node with one host keep it or drop it together. -/
theorem look_host_congr {l l' : ℕ} {c : Coord} {L L' : Finset ℕ} {s s' : St} (h : s.host = s'.host)
    (hL : ∀ x, (x = l ∨ x ∈ L) ↔ (x = l' ∨ x ∈ L')) : (look l c L s).host = (look l' c L' s').host := by
  rcases hs : s.host with _ | x
  · rw [look_host_none hs, look_host_none (h ▸ hs)]
  · have hs' : s'.host = some x := h ▸ hs
    by_cases hx : x = l ∨ x ∈ L
    · rw [(look_kept hs hx).1, (look_kept hs' ((hL x).1 hx)).1]
    · rw [(look_dropped hs hx).1, (look_dropped hs' (fun q => hx ((hL x).2 q))).1]

/-- **P3.2, lockstep is kept.** -/
theorem keepStatement : KeepStatement := by
  intro P R hC i hi j hj t hu hv hli hlj ⟨hp, hs, hm, hh, hst⟩ hne hnt
  have hli0 := hli.mono hu (Nat.le_succ t)
  have hlj0 := hlj.mono hv (Nat.le_succ t)
  have hnt' : ∀ k, (R.st t j).mode ≠ .tail k := by rw [← hm]; exact hnt
  have ci : (R.st t i).cand = none := (Setting.excl hi hli0).resolve_left hne
  have cj : (R.st t j).cand = none := (Setting.excl hj hlj0).resolve_left (hh ▸ hne)
  have hH : (look (R.lab i) (P.coord (R.st t i).slot) (R.near t i) (R.st t i)).host =
      (look (R.lab j) (P.coord (R.st t j).slot) (R.near t j) (R.st t j)).host := by
    rw [hs]; exact look_host_congr hh fun x => Setting.present_congr hp
  have si := R.st_succ hi hli hu
  have sj := R.st_succ hj hlj hv
  have pi := R.pos_succ hi hli hu hnt
  have pj := R.pos_succ hj hlj hv hnt'
  have eL : ∀ a, labelsOf (lift R.π (others R.e t a)) = R.near t a := fun a => labelsOf_lift _ _
  unfold Setting.Lockstep
  rcases h : (R.st t i).mode with _ | k | _ | k
  · have h' := hm.symm.trans h
    have hS := Setting.starts_iff hC hi hj hli0 hlj0 hp hs
    rw [rule_idle h] at si pi
    rw [rule_idle h'] at sj pj
    rw [eL] at si sj
    by_cases h1 : Starts P (R.st t i) (lift R.π (others R.e t i))
    · rw [ite_eq_left h1] at si pi
      rw [ite_eq_left (hS.1 h1)] at sj pj
      rw [← hs] at sj pj
      by_cases h2 : P.Tailed ((R.st t i).slot + 1)
      · rw [ite_eq_left h2] at si pi sj pj
        rw [si, sj, pi, pj]
        refine ⟨hp, ?_, rfl, ?_, ?_⟩
        · dsimp only; rw [look_slot, look_slot, hs]
        · dsimp only; rw [hs] at hH ⊢; exact hH
        · dsimp only; rw [look_stack, look_stack, hst]
      · rw [ite_eq_right h2] at si pi sj pj
        have hf : (P.coord ((R.st t i).slot + 1)).first = false := by
          rcases hq : (P.coord ((R.st t i).slot + 1)).first with _ | _
          · rfl
          · have h0 : (R.st t i).slot = 0 := by
              by_contra h0; exact h2 ⟨by omega, hq⟩
            obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
            have := ((Setting.inv hi hli0).host x hx).1
            rw [h0] at this
            exact absurd this (not_matches_slot_zero P.N x)
        have a := enter_nf (l := R.lab i)
          (s := look (R.lab i) (P.coord (R.st t i).slot) (R.near t i) (R.st t i)) hf
        have b := enter_nf (l := R.lab j)
          (s := look (R.lab j) (P.coord (R.st t i).slot) (R.near t j) (R.st t j)) hf
        rw [← hs] at hH
        rw [si, sj, pi, pj]
        dsimp only
        refine ⟨hp, ?_, by rw [a.2.2.2, b.2.2.2, hH], by rw [a.1, b.1, hH], rfl⟩
        show (look _ _ _ _).slot + 1 = (look _ _ _ _).slot + 1
        rw [look_slot, look_slot, hs]
    · rw [ite_eq_right h1] at si pi
      rw [ite_eq_right fun q => h1 (hS.2 q)] at sj pj
      rw [si, sj, pi, pj]
      dsimp only
      exact ⟨hp, by rw [look_slot, look_slot, hs], by rw [look_mode, look_mode, hm], hH,
        by rw [look_stack, look_stack, hst]⟩
  · have h' := hm.symm.trans h
    by_cases hk : k < P.U.length
    · rw [rule_walk_lt h hk] at si pi
      rw [rule_walk_lt h' hk] at sj pj
      rw [eL] at si sj
      rw [si, sj, pi, pj]
      dsimp only
      refine ⟨by rw [hp], ?_, rfl, ?_, ?_⟩
      · rw [note_slot, note_slot, look_slot, look_slot, hs]
      · rw [note_host, note_host, hH]
      · rw [note_stack, note_stack, look_stack, look_stack, hst, hp]
    · rw [rule_walk_end h hk] at si pi
      rw [rule_walk_end h' hk] at sj pj
      rw [eL] at si sj
      rw [si, sj, pi, pj]
      dsimp only
      refine ⟨hp, ?_, rfl, ?_, ?_⟩
      · rw [note_slot, note_slot, look_slot, look_slot, hs]
      · rw [note_host, note_host, hH]
      · rw [note_stack, note_stack, look_stack, look_stack, hst]
  · have h' := hm.symm.trans h
    have e : ∀ a, (R.st t a).cand = none → target (R.st t a) = 0 := fun a ha => by
      unfold target; rw [ha]; rfl
    rw [rule_back h, e i ci] at si pi
    rw [rule_back h', e j cj, ← hst] at sj pj
    rw [eL] at si sj
    by_cases hk : 0 < (R.st t i).stack.length
    · rw [ite_eq_left hk] at si pi sj pj
      rw [si, sj, pi, pj]
      dsimp only
      exact ⟨by rw [hp], by rw [look_slot, look_slot, hs], by rw [look_mode, look_mode, hm], hH, rfl⟩
    · rw [ite_eq_right hk] at si pi sj pj
      rw [si, sj, pi, pj]
      dsimp only
      refine ⟨hp, ?_, by rw [settle_mode, settle_mode], ?_, by rw [settle_stack, settle_stack]⟩
      · rw [settle_slot, settle_slot, look_slot, look_slot, hs]
      · unfold settle
        rw [look_cand, look_cand, ci, cj]
        exact hH
  · exact absurd h (hnt k)


/-! ## G. Safety (L3, P3.3) -/

/-- **The scene of L3**: two nonfaulty agents `b` and `y` in the phase `(σ₀, s, q, r)`, up to round `t`. Agent
`b` has host `h` and `last = w`, and more than `4N` windows have begun since window `w`. -/
structure Scene {P : Par} (R : Setting P) (b y : R.Ag) (t σ₀ s q r w h : ℕ) : Prop where
  hb : b ∉ R.F
  hy : y ∉ R.F
  c1 : R.enter b ≤ R.enter y + P.D
  c2 : R.enter y ≤ R.enter b + P.D
  lb : R.Live t b
  ly : R.Live t y
  ph : Phase P σ₀ s q r
  hi : (R.st t b).slot < σ₀ + 2 * s * windows P.N
  nt : ∀ k, (R.st t b).mode ≠ .tail k
  last : (R.st t b).last = w
  host : (R.st t b).host = some h
  far : w + 4 * P.N < (P.coord (R.st t b).slot).win

namespace Scene
variable {P : Par} {R : Setting P} {b y : R.Ag} {t σ₀ s q r w h σ u u' x : ℕ}
  (S : Scene R b y t σ₀ s q r w h)
include S

/-- `b` is calm, with host `h`, in every window after `w`. -/
theorem calm (hu : R.enter b ≤ u) (hut : u < t) (h0 : σ₀ ≤ (R.st u b).slot)
    (hw : w < (P.coord (R.st u b).slot).win) : (R.st u b).host = some h ∧
      (h = R.lab b ∨ h ∈ R.near u b) ∧
      ∀ x ∈ R.near u b, (P.coord (R.st u b).slot).Matches x → x = h := by
  obtain ⟨-, h2⟩ := Setting.quiet_back S.ph S.hb S.lb S.hi S.nt hu hut.le h0
  obtain ⟨h3, h4⟩ := h2 (by rw [S.last]; exact hw)
  rw [S.host] at h3
  obtain ⟨x, h5, h6, h7⟩ := h4 hut
  rw [h3] at h5
  obtain rfl := Option.some.inj h5
  exact ⟨h3, h6, h7⟩

/-- Agent `h` is with `b` in these rounds. -/
theorem agent_h (hu : R.enter b ≤ u) (hut : u < t) (h0 : σ₀ ≤ (R.st u b).slot)
    (hw : w < (P.coord (R.st u b).slot).win) : ∃ a, R.lab a = h ∧ R.pos u a = R.pos u b :=
  Setting.present_iff.1 (S.calm hu hut h0 hw).2.1

/-- So whoever sees `h` in such a round is with `b`. -/
theorem with_b {i : R.Ag} (hu : R.enter b ≤ u) (hut : u < t) (h0 : σ₀ ≤ (R.st u b).slot)
    (hw : w < (P.coord (R.st u b).slot).win) (hp : h = R.lab i ∨ h ∈ R.near u i) :
    R.pos u i = R.pos u b := by
  obtain ⟨a, h1, h2⟩ := S.agent_h hu hut h0 hw
  obtain ⟨a', h3, h4⟩ := Setting.present_iff.1 hp
  obtain rfl := Setting.lab_inj (h1.trans h3.symm)
  exact h4.symm.trans h2

/-- Every matching label at the node of `b` in such a round is `h`, the label of `b` included. -/
theorem only_h (hu : R.enter b ≤ u) (hut : u < t) (h0 : σ₀ ≤ (R.st u b).slot)
    (hw : w < (P.coord (R.st u b).slot).win) (hx : (P.coord (R.st u b).slot).Matches x)
    (hp : x = R.lab b ∨ x ∈ R.near u b) : x = h := by
  obtain ⟨h1, -, h3⟩ := S.calm hu hut h0 hw
  rcases hp with rfl | hp
  · have := (Setting.inv S.hb (S.lb.mono hu hut.le)).own hx
    rw [h1] at this; exact (Option.some.inj this).symm
  · exact h3 x hp hx

theorem nf (h0 : σ₀ ≤ σ) (h1 : σ < (R.st t b).slot) : (P.coord (σ + 1)).first = false :=
  S.ph.nf h0 (by have := S.hi; omega)

omit S in
/-- the round in which both agents have reached clock `home σ` -/
noncomputable def mid (R : Setting P) (b y : R.Ag) (σ : ℕ) : ℕ :=
  max (R.enter b) (R.enter y) + (P.home σ - P.T)

theorem mid_spec (h1 : σ < (R.st t b).slot) : R.enter b ≤ mid R b y σ ∧ R.enter y ≤ mid R b y σ ∧
    mid R b y σ < t ∧ P.home σ ≤ P.T + (mid R b y σ - R.enter b) ∧
    P.T + (mid R b y σ - R.enter b) ≤ P.home σ + P.D ∧
    P.home σ ≤ P.T + (mid R b y σ - R.enter y) ∧
    P.T + (mid R b y σ - R.enter y) ≤ P.home σ + P.D := by
  have a := P.T_le_home σ
  have c := P.home_lt σ
  have d := (R.sound S.hb S.lb).1.1
  have e := P.start_le_start (Nat.succ_le_of_lt h1)
  have f := P.due_le_start (σ + 1)
  have g := Setting.clock_eq S.hb S.lb
  have c1 := S.c1
  have c2 := S.c2
  have lb := S.lb.1
  have e' : P.start (σ + 1) ≤ P.start (R.st t b).slot := e
  have hm : mid R b y σ = max (R.enter b) (R.enter y) + (P.home σ - P.T) := rfl
  rcases Nat.le_total (R.enter b) (R.enter y) with q | q
  · rw [max_eq_right q] at hm; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [max_eq_left q] at hm; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- In round `mid σ`, and in the next one, both agents are idle in slot `σ`. -/
theorem mid_idle {i : R.Ag} (hib : i = b ∨ i = y) (h0 : σ₀ ≤ σ) (h1 : σ < (R.st t b).slot) :
    (R.st (mid R b y σ) i).slot = σ ∧ (R.st (mid R b y σ) i).mode = .idle ∧
      (R.st (mid R b y σ + 1) i).slot = σ := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := S.mid_spec h1
  have c := P.home_lt σ
  have key : i ∉ R.F ∧ R.enter i ≤ mid R b y σ ∧ R.Live t i ∧
      P.home σ ≤ P.T + (mid R b y σ - R.enter i) ∧
      P.T + (mid R b y σ - R.enter i) ≤ P.home σ + P.D := by
    rcases hib with rfl | rfl
    · exact ⟨S.hb, m1, S.lb, m4, m5⟩
    · exact ⟨S.hy, m2, S.ly, m6, m7⟩
  obtain ⟨hi, k1, k2, k3, k4⟩ := key
  have hl := k2.mono k1 m3.le
  have hl1 := k2.mono (u := mid R b y σ + 1) (by omega) m3
  have e := Setting.clock_eq hi hl
  have e1 := Setting.clock_eq hi hl1
  have a1 := le_antisymm (Setting.slot_le (σ := σ) hi hl (by omega)) (Setting.slot_ge hi hl (by omega))
  exact ⟨a1, Setting.idle_of_home hi hl a1 (by omega) (S.nf h0 h1),
    le_antisymm (Setting.slot_le hi hl1 (by omega)) (Setting.slot_ge hi hl1 (by omega))⟩

omit S in
/-- `y` is in lockstep with `b`, and the common host is `h`. -/
def Lock (R : Setting P) (b y : R.Ag) (h u : ℕ) : Prop :=
  R.Lockstep u b y ∧ (R.st u b).host = some h

/-- Two idle agents on one node with one host are in lockstep. -/
theorem lock_mid (h0 : σ₀ ≤ σ) (h1 : σ < (R.st t b).slot) (hw : w < (P.coord σ).win)
    (hh : (R.st (mid R b y σ) y).host = some h)
    (hp : R.pos (mid R b y σ) y = R.pos (mid R b y σ) b) : Lock R b y h (mid R b y σ) := by
  obtain ⟨m1, m2, m3, -⟩ := S.mid_spec h1
  obtain ⟨a1, a2, -⟩ := S.mid_idle (Or.inl rfl) h0 h1
  obtain ⟨b1, b2, -⟩ := S.mid_idle (Or.inr rfl) h0 h1
  have hb := (S.calm m1 m3 (by rw [a1]; exact h0) (by rw [a1]; exact hw)).1
  refine ⟨⟨hp.symm, a1.trans b1.symm, a2.trans b2.symm, hb.trans hh.symm, ?_⟩, hb⟩
  rw [((baseStatement P R b S.hb _ (S.lb.mono m1 m3.le)).2.1 (Or.inl a2)).2,
    ((baseStatement P R y S.hy _ (S.ly.mono m2 m3.le)).2.1 (Or.inl b2)).2]

/-- (ii) If `y` has host `h` in round `mid σ` and keeps it for a round, it is in lockstep with `b`. -/
theorem lock_of_held (h0 : σ₀ ≤ σ) (h1 : σ < (R.st t b).slot) (hw : w < (P.coord σ).win)
    (hh : (R.st (mid R b y σ) y).host = some h)
    (hh' : (R.st (mid R b y σ + 1) y).host = some h) : Lock R b y h (mid R b y σ) := by
  obtain ⟨m1, m2, m3, -⟩ := S.mid_spec h1
  obtain ⟨a1, -, -⟩ := S.mid_idle (Or.inl rfl) h0 h1
  obtain ⟨b1, -, -⟩ := S.mid_idle (Or.inr rfl) h0 h1
  refine S.lock_mid h0 h1 hw hh (S.with_b m1 m3 (by rw [a1]; exact h0) (by rw [a1]; exact hw) ?_)
  exact Setting.held S.hy (S.ly.mono (by omega) m3) m2 (by rw [b1]; exact S.nf h0 h1) hh hh'

omit S in
/-- An agent that begins slot `σ + 1` idle is idle in all rounds of this slot. -/
theorem waits_slot {i : R.Ag} {v : ℕ} (hi : i ∉ R.F) (hlv : R.Live v i) (hs : (R.st (v + 1) i).slot = σ + 1)
    (hsv : (R.st v i).slot = σ)
    (hm : (R.st (v + 1) i).mode = .idle) (hf : (P.coord (σ + 1 + 1)).first = false)
    (hl : R.Live u i) (hu : R.enter i ≤ u) (hsu : (R.st u i).slot = σ + 1) :
    (R.st u i).mode = .idle := by
  have hvu : v < u := Setting.lt_of_slot hi hlv hu (by omega)
  exact (Setting.idle_range hi hl (hlv.1.trans (Nat.le_succ v)) hvu hm (hsu.trans hs.symm) (by rw [hs]; exact hf)).1

end Scene

namespace Scene
variable {P : Par} {R : Setting P} {b y : R.Ag} {t σ₀ s q r w h σ σ₁ u u' x v v' : ℕ}
  (S : Scene R b y t σ₀ s q r w h)
include S

/-- the clock of `b` in round `t` is past the end of every earlier slot -/
theorem due_le (h1 : σ < (R.st t b).slot) : P.due (σ + 1) ≤ P.T + (t - R.enter b) := by
  have d := (R.sound S.hb S.lb).1.1
  have e := P.start_le_start (Nat.succ_le_of_lt h1)
  have f := P.due_le_start (σ + 1)
  have g := Setting.clock_eq S.hb S.lb
  have e' : P.start (σ + 1) ≤ P.start (R.st t b).slot := e
  omega

/-- A trip that begins slot `σ + 1` in time is over before round `mid (σ + 1)`. -/
theorem trip_le (h1 : σ + 1 < (R.st t b).slot) {i : R.Ag} (hib : i = b ∨ i = y)
    (hv : R.Live v i) (hc : (R.st v i).clock ≤ P.due (σ + 1) + P.N * (P.D + 1)) :
    v + 1 + (2 * P.X + 2) ≤ mid R b y (σ + 1) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := S.mid_spec h1
  have e := P.due_le_start (σ + 1)
  have f : P.home (σ + 1) = P.start (σ + 1) + P.N * (P.D + 1) + 2 * P.X + 4 := rfl
  have hv1 := hv.1
  rcases hib with rfl | rfl
  · rw [Setting.clock_eq S.hb hv] at hc; omega
  · rw [Setting.clock_eq S.hy hv] at hc; omega

/-- **Step (i) of L3.** Let `x ≠ h` match, and let slot `σ + 1` be one in which hosts `x` wait and hosts `h`
explore. Agent `y` does not have host `x` from a round in slot `σ` or before to a round after slot
`σ + 1`: `b` walks past the base of `y` and would see `x` there. -/
theorem no_hold (h0 : σ₀ ≤ σ) (h1 : σ + 1 < (R.st t b).slot) (hw : w < (P.coord (σ + 1)).win)
    (hx : (P.coord (σ + 1)).Matches x) (hxh : x ≠ h) (wx : (P.coord (σ + 1)).waits (some x) = true)
    (wh : (P.coord (σ + 1)).waits (some h) = false) (hu : R.enter y ≤ u) (huu : u ≤ u') (hut : u' ≤ t)
    (hsu : (R.st u y).slot ≤ σ) (hsu' : σ + 1 < (R.st u' y).slot)
    (hold : ∀ ρ, u ≤ ρ → ρ ≤ u' → (R.st ρ y).host = some x) : False := by
  have f1 := S.nf h0 (by omega : σ < _)
  have f2 := S.nf (σ := σ + 1) (by omega) h1
  have ly' := S.ly.mono (hu.trans huu) hut
  obtain ⟨vb, p1, p2, p3, p4, p5, p6, p7⟩ := Setting.entry S.hb S.lb h1.le f1
  obtain ⟨vy, q1, q2, q3, q4, q5, q6, q7⟩ := Setting.entry S.hy ly' hsu'.le f1
  have lvb := S.lb.mono p1 p2.le
  have lvy := S.ly.mono q1 (by omega)
  have vbt : vb + 1 < t := Setting.lt_of_slot S.hb (S.lb.mono (by omega) p2) S.lb.1 (by rw [p6]; exact h1)
  have hbh := (S.calm (u := vb + 1) (by omega) vbt (by rw [p6]; omega) (by rw [p6]; exact hw)).1
  rw [hbh, wh] at p7
  have huv : u < vy + 1 := Setting.lt_of_slot S.hy (S.ly.mono hu (by omega)) (by omega) (by omega)
  have hy1 := hold (vy + 1) huv.le q2
  rw [hy1, wx] at q7
  have hT := S.trip_le h1 (Or.inl rfl) lvb p5
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := S.mid_spec h1
  have hL : R.Live (vb + 1 + (2 * P.X + 2)) b := S.lb.mono (by omega) (by omega)
  have p7' : (R.st (vb + 1) b).mode = .walk 0 := p7
  have q7' : (R.st (vy + 1) y).mode = .idle := q7
  set r1 := R.enter y + (P.home σ - P.T) with hr1
  obtain ⟨m, hm, hpm⟩ := (tripStatement P R b S.hb (vb + 1) (by omega) hL p7').2.1 (R.pos r1 y)
  have wp := (Setting.walk_part S.hb (by omega) hL p7' m hm).2.1
  set ρ := vb + 1 + m with hρ
  rw [Setting.clock_eq S.hb lvb] at p4 p5
  have g1 := P.home_lt σ
  have g2 := P.T_le_home σ
  have g3 := P.home_lt (σ + 1)
  have c1 := S.c1
  have c2 := S.c2
  have hρy : R.enter y ≤ ρ := by omega
  have k1 : P.home σ ≤ P.T + (ρ - R.enter y) := by omega
  have k2 : P.T + (ρ + 1 - R.enter y) < P.due (σ + 1 + 1) := by omega
  have k3 : ρ + 1 < t := by omega
  have lρ := S.ly.mono hρy (by omega : ρ ≤ t)
  have lρ1 := S.ly.mono (by omega : R.enter y ≤ ρ + 1) k3.le
  have s1 := Setting.slot_le (σ := σ + 1) S.hy lρ1 (by rw [Setting.clock_eq S.hy lρ1]; exact k2)
  have s0 := (Setting.slot_mono S.hy lρ1 hρy (Nat.le_succ ρ)).trans s1
  have hρu : ρ + 1 < u' := Setting.lt_of_slot S.hy lρ1 (by omega) (by omega)
  have hr : R.pos ρ y = R.pos r1 y := by
    refine Setting.rest S.hy lρ (by omega) (by omega) ?_ s0 f1 fun a ha1 ha2 ha3 => ?_
    · rw [Setting.clock_eq S.hy (S.ly.mono (by omega) (by omega))]; omega
    · exact waits_slot S.hy lvy q6 q3 q7' f2 (S.ly.mono (by omega) (by omega)) (by omega) ha3
  have hH : ∀ a, ρ ≤ a → a ≤ ρ + 1 → (R.st a y).host = some x := by
    intro a ha1 ha2
    rcases Nat.le_total u a with hq | hq
    · exact hold a hq (by omega)
    · have la := S.ly.mono (by omega : R.enter y ≤ a) (by omega)
      have lu := S.ly.mono hu (by omega)
      have ca : P.home σ ≤ (R.st a y).clock := by rw [Setting.clock_eq S.hy la]; omega
      have e1 := Setting.slot_ge S.hy la ca
      have e2 := Setting.slot_mono S.hy lu la.1 hq
      have e3 : (R.st a y).slot = σ := by omega
      exact (Setting.idle_range S.hy lu la.1 hq (Setting.idle_of_home S.hy la e3 ca f1) (by omega)
        (by rw [e3]; exact f1)).2 x (hold u le_rfl huu)
  have hfρ : (P.coord ((R.st ρ y).slot + 1)).first = false := by
    have e1 := Setting.slot_ge S.hy lρ (by rw [Setting.clock_eq S.hy lρ]; exact k1)
    exact S.nf (by omega) (by omega)
  have hp := Setting.held S.hy lρ1 hρy hfρ (hH ρ le_rfl (Nat.le_succ ρ)) (hH (ρ + 1) (Nat.le_succ ρ) le_rfl)
  have hs := wp.trans p6
  refine hxh (S.only_h (u := ρ) (by omega) (by omega) (by rw [hs]; omega) (by rw [hs]; exact hw)
    (by rw [hs]; exact hx) ?_)
  exact (Setting.present_congr (hr.trans hpm.symm)).1 hp

/-- In a slot `σ + 1` in which `b` waits, `b` is on one node from its clock `home σ` to round
`mid (σ + 1)`, and `h` is with it. -/
theorem b_rest (h0 : σ₀ ≤ σ) (h1 : σ + 1 < (R.st t b).slot) (hw : w < (P.coord σ).win)
    (wh : (P.coord (σ + 1)).waits (some h) = true) (hu : R.enter b ≤ u)
    (hc : P.home σ ≤ P.T + (u - R.enter b)) (hum : u ≤ mid R b y (σ + 1)) :
    R.pos u b = R.pos (R.enter b + (P.home σ - P.T)) b ∧ u < t ∧ σ₀ ≤ (R.st u b).slot ∧
      w < (P.coord (R.st u b).slot).win := by
  have f1 := S.nf h0 (by omega : σ < _)
  have f2 := S.nf (σ := σ + 1) (by omega) h1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := S.mid_spec h1
  have hS := S.hi
  obtain ⟨vb, p1, p2, p3, p4, p5, p6, p7⟩ := Setting.entry S.hb S.lb h1.le f1
  have lvb := S.lb.mono p1 p2.le
  have vbt : vb + 1 < t := Setting.lt_of_slot S.hb (S.lb.mono (by omega) p2) S.lb.1 (by rw [p6]; exact h1)
  have hw' : w < (P.coord (σ + 1)).win := hw.trans_le (S.ph.win_mono h0 (Nat.le_succ σ) (by omega))
  have hbh := (S.calm (u := vb + 1) (by omega) vbt (by rw [p6]; omega) (by rw [p6]; exact hw')).1
  rw [hbh, wh] at p7
  have p7' : (R.st (vb + 1) b).mode = .idle := p7
  have lu := S.lb.mono hu (by omega : u ≤ t)
  have g2 := P.T_le_home σ
  have g3 := P.home_lt (σ + 1)
  have e1 := Setting.slot_ge (σ := σ) S.hb lu (by rw [Setting.clock_eq S.hb lu]; exact hc)
  have e2 := Setting.slot_le (σ := σ + 1) S.hb lu (by rw [Setting.clock_eq S.hb lu]; omega)
  refine ⟨?_, by omega, h0.trans e1, hw.trans_le (S.ph.win_mono h0 e1 (by omega))⟩
  refine Setting.rest S.hb lu (by omega) (by omega) ?_ e2 f1 fun a ha1 ha2 ha3 => ?_
  · rw [Setting.clock_eq S.hb (S.lb.mono (by omega) (by omega))]; omega
  · exact waits_slot S.hb lvb p6 p3 p7' f2 (S.lb.mono (by omega) (by omega)) (by omega) ha3

/-- **`y` takes `h`**: if `y` notes `h` in its walk in slot `σ + 1`, it settles on the node of `b`, and both
are in lockstep in round `mid (σ + 1)`. -/
theorem acquire (h0 : σ₀ ≤ σ) (h1 : σ + 1 < (R.st t b).slot) (hw : w < (P.coord σ).win)
    (hv : R.Live v y) (hc : P.due (σ + 1) ≤ (R.st v y).clock)
    (hc' : (R.st v y).clock ≤ P.due (σ + 1) + P.N * (P.D + 1)) (hs : (R.st (v + 1) y).slot = σ + 1)
    (hm : (R.st (v + 1) y).mode = .walk 0) {m : ℕ}
    (hcand : (R.st (v + 1 + (P.X + 1)) y).cand = some (h, m)) : Lock R b y h (mid R b y (σ + 1)) := by
  have hT := S.trip_le h1 (Or.inr rfl) hv hc'
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := S.mid_spec h1
  have hv1 := hv.1
  have hL : R.Live (v + 1 + (2 * P.X + 2)) y := S.ly.mono (by omega) (by omega)
  have hen : R.enter y ≤ v + 1 := by omega
  obtain ⟨-, tp, -, -, tN⟩ := Setting.turn_part S.hy hen hL hm
  have wh := ((Setting.inv S.hy (hL.mono (by omega) (by omega))).cand h m hcand).2.2
  rw [tp, hs] at wh
  obtain ⟨hmX, hnear⟩ : m ≤ P.X ∧ h ∈ R.near (v + 1 + m) y := by
    rcases tN.1 with q | ⟨m', hm', x', hx', q⟩
    · rw [hcand] at q; cases q
    · rw [hcand] at q
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
      exact ⟨Nat.lt_succ_iff.1 hm', hx'⟩
  have hτ : target (R.st (v + 1 + (P.X + 1)) y) = m := by unfold target; rw [hcand]; rfl
  obtain ⟨s1, s2, s3, s4, -⟩ := Setting.settle_part S.hy hen hL hm hτ hmX
  have s4 := s4 _ hcand
  rw [Setting.clock_eq S.hy hv] at hc hc'
  have g1 := P.home_lt σ
  have c1 := S.c1
  have c2 := S.c2
  have B : ∀ ρ, v + 1 ≤ ρ → ρ ≤ mid R b y (σ + 1) →
      R.enter b ≤ ρ ∧ R.pos ρ b = R.pos (R.enter b + (P.home σ - P.T)) b ∧ ρ < t ∧
      σ₀ ≤ (R.st ρ b).slot ∧ w < (P.coord (R.st ρ b).slot).win := fun ρ k1 k2 => by
    have g2 := P.T_le_home σ
    have hb : R.enter b ≤ ρ := by omega
    exact ⟨hb, S.b_rest h0 h1 hw wh hb (by omega) k2⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := B (v + 1 + m) (by omega) (by omega)
  have hpm := S.with_b d1 d3 d4 d5 (Or.inr hnear)
  set f := v + 1 + (2 * P.X + 2 - m) with hf
  have hsm := (S.mid_idle (σ := σ + 1) (Or.inr rfl) (by omega) h1).1
  have lm := S.ly.mono m2 m3.le
  have key : ∀ ρ, f ≤ ρ → ρ ≤ mid R b y (σ + 1) →
      (R.st ρ y).host = some h ∧ R.pos ρ y = R.pos ρ b := by
    intro ρ hρ
    induction ρ, hρ using Nat.le_induction with
    | base =>
      intro k
      exact ⟨s4, s3.trans (hpm.trans (d2.trans (B f (by omega) k).2.1.symm))⟩
    | succ ρ k1 ih =>
      intro k2
      obtain ⟨i1, i2⟩ := ih (by omega)
      have lρ := S.ly.mono (by omega : R.enter y ≤ ρ) (by omega)
      have lρ1 := S.ly.mono (by omega : R.enter y ≤ ρ + 1) (by omega)
      have e1 := Setting.slot_mono S.hy lρ (by omega : R.enter y ≤ f) k1
      have e2 := Setting.slot_mono S.hy lm lρ.1 (by omega : ρ ≤ mid R b y (σ + 1))
      have e3 : (R.st ρ y).slot = σ + 1 := by omega
      have hidle := (Setting.idle_range S.hy lρ (by omega : R.enter y ≤ f) k1 s1 (by omega)
        (by rw [s2, hs]; exact S.nf (by omega) h1)).1
      obtain ⟨b1, b2, b3, b4, b5⟩ := B ρ (by omega) (by omega)
      have b6 := (B (ρ + 1) (by omega) k2).2.1
      refine ⟨Setting.keep_host S.hy lρ1 lρ.1 (by rw [e3]; exact S.nf (by omega) h1) i1 ?_, ?_⟩
      · exact (Setting.present_congr i2).2 (S.calm b1 b3 b4 b5).2.1
      · rw [(baseStatement P R y S.hy ρ lρ).1 hidle lρ1, i2, b2, b6]
  have hfm : f ≤ mid R b y (σ + 1) := by omega
  obtain ⟨k1, k2⟩ := key _ hfm le_rfl
  have hS := S.hi
  exact S.lock_mid (by omega) h1 (hw.trans_le (S.ph.win_mono h0 (Nat.le_succ σ) (by omega))) k1 k2

/-- `h` matches in the whole phase. -/
theorem match_h (h0 : σ₀ ≤ σ) (h1 : σ < σ₀ + 2 * s * windows P.N) (hS : σ₀ ≤ (R.st t b).slot) :
    (P.coord σ).Matches h :=
  (S.ph.matches_iff h0 h1).2 ((S.ph.matches_iff hS S.hi).1
    ((Setting.inv S.hb S.lb).host h S.host).1)

/-- **Step (ii) of L3.** Let `σ₁` be a slot of window `w + 1`. As long as `y` does not get into lockstep with
`b`, from slot `σ₁` on `y` does not have host `h`, and it dropped `h` in windows `≤ w + 1` only. -/
theorem avoid (h0 : σ₀ ≤ σ₁) (h1 : σ₁ < (R.st t b).slot) (hW : (P.coord σ₁).win = w + 1)
    (hN : ∀ σ, σ₁ ≤ σ → σ < (R.st t b).slot → (P.coord σ).win ≤ w + 4 * P.N →
      ¬ Lock R b y h (mid R b y σ))
    (hu : mid R b y σ₁ + 1 ≤ u) (hut : u ≤ t) (hsu : (R.st u y).slot < (R.st t b).slot)
    (hwu : (P.coord (R.st u y).slot).win ≤ w + 4 * P.N) :
    (R.st u y).host ≠ some h ∧ ∀ p ∈ (R.st u y).drops, p.1 = h → p.2 ≤ w + 1 := by
  obtain ⟨m1, m2, m3, -⟩ := S.mid_spec h1
  obtain ⟨a1, a2, a3⟩ := S.mid_idle (Or.inr rfl) h0 h1
  have hS := S.hi
  have hN1 := Setting.N_pos b
  induction u, hu using Nat.le_induction with
  | base =>
    have l0 := S.ly.mono m2 m3.le
    have l1 := S.ly.mono (by omega : R.enter y ≤ mid R b y σ₁ + 1) m3
    have hf : (P.coord ((R.st (mid R b y σ₁) y).slot + 1)).first = false := by rw [a1]; exact S.nf h0 h1
    refine ⟨fun hh => ?_, fun p hp _ => ?_⟩
    · rcases (Setting.step_core S.hy l1 m2 (Setting.no_tail S.hy l0 hf)).host_some (fun _ => hf) hh
        with k | ⟨k, -⟩
      · exact hN σ₁ le_rfl h1 (by omega) (S.lock_of_held h0 h1 (by omega) k.1 hh)
      · rw [a2] at k; cases k
    · have := (Setting.inv S.hy l1).drops p hp
      rw [a3, hW] at this; exact this
  | succ u hu ih =>
    have l0 := S.ly.mono (by omega : R.enter y ≤ u) (by omega)
    have l1 := S.ly.mono (by omega : R.enter y ≤ u + 1) hut
    have n1 := Setting.slot_mono S.hy l1 l0.1 (Nat.le_succ u)
    have n2 := Setting.slot_mono S.hy l0 m2 (by omega : mid R b y σ₁ ≤ u)
    rw [a1] at n2
    have n3 := S.ph.win_mono (h0.trans n2) n1 (by omega)
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega) (n3.trans hwu)
    have hf : (P.coord ((R.st u y).slot + 1)).first = false := S.nf (h0.trans n2) (by omega)
    have hc := Setting.step_core S.hy l1 l0.1 (Setting.no_tail S.hy l0 hf)
    refine ⟨fun hh => ?_, ?_⟩
    · rcases hc.host_some (fun _ => hf) hh with k | ⟨k1, k2, k3, n, k4⟩
      · exact i1 k.1
      · have hne : (R.st u y).slot ≠ σ₁ := by
          intro e
          have := (Setting.idle_range S.hy l0 m2 (by omega) a2 (e.trans a1.symm)
            (by rw [a1]; exact S.nf h0 h1)).1
          rw [k1] at this; cases this
        obtain ⟨σ, hσ⟩ : ∃ σ, (R.st u y).slot = σ + 1 := ⟨(R.st u y).slot - 1, by omega⟩
        have hσ1 : σ₁ ≤ σ := by omega
        have hσt : σ + 1 < (R.st t b).slot := by omega
        obtain ⟨v, q1, q2, q3, q4, q5, q6, q7⟩ := Setting.entry S.hy l0 hσ.ge
          (S.nf (by omega) (by omega))
        have lv := S.ly.mono q1 (by omega)
        have hen : R.enter y ≤ v + 1 := by omega
        have hf2 : (P.coord (σ + 1 + 1)).first = false := S.nf (by omega) hσt
        have hwalk : (R.st (v + 1) y).mode = .walk 0 := by
          split_ifs at q7
          · have := (Setting.idle_range S.hy l0 hen q2 q7 (by omega) (by rw [q6]; exact hf2)).1
            rw [k1] at this; cases this
          · exact q7
        have hT := S.trip_le hσt (Or.inr rfl) lv q5
        have m3' := (S.mid_spec hσt).2.2.1
        have hL : R.Live (v + 1 + (2 * P.X + 2)) y := S.ly.mono (by omega) (by omega)
        have j1 : v + 1 + (P.X + 1) ≤ u := by
          by_contra hn
          have := (Setting.walk_part S.hy hen hL hwalk (u - (v + 1)) (by omega)).1
          rw [show v + 1 + (u - (v + 1)) = u by omega, k1] at this; cases this
        have tN := (Setting.turn_part S.hy hen hL hwalk).2.2.2.2
        have hτX : target (R.st (v + 1 + (P.X + 1)) y) ≤ P.X := by
          unfold target
          rcases tN.1 with h | ⟨m, hm, x, -, h⟩ <;> rw [h]
          · exact Nat.zero_le _
          · exact Nat.lt_succ_iff.1 hm
        have j2 : u ≤ v + 1 + (P.X + 1) + (P.X - target (R.st (v + 1 + (P.X + 1)) y)) := by
          by_contra hn
          obtain ⟨s1, s2, -⟩ := Setting.settle_part S.hy hen hL hwalk rfl hτX
          have := (Setting.idle_range S.hy l0 (by omega) (by omega) s1 (by omega)
            (by rw [s2, q6]; exact hf2)).1
          rw [k1] at this; cases this
        have j3 := (Setting.back_part S.hy hen hL hwalk rfl hτX (u - (v + 1 + (P.X + 1))) (by omega)).2.2.2.2.1
        rw [show v + 1 + (P.X + 1) + (u - (v + 1 + (P.X + 1))) = u by omega, k4] at j3
        have hWσ := S.ph.win_mono h0 hσ1 (by omega)
        exact hN (σ + 1) (by omega) hσt (by rw [← hσ]; exact n3.trans hwu)
          (S.acquire (h0.trans hσ1) hσt (by omega) lv q4 q5 q6 hwalk j3.symm)
    · rw [hc.drops_eq fun _ => hf]
      rcases hs : (R.st u y).host with _ | z
      · rw [look_drops hs]; exact i2
      · by_cases hz : z = R.lab y ∨ z ∈ R.near u y
        · rw [(look_kept hs hz).2]; exact i2
        · rw [(look_dropped hs hz).2]
          intro p hp hph
          rcases List.mem_cons.1 hp with rfl | hp
          · exact absurd (hph ▸ hs) i1
          · exact i2 p (List.mem_filter.1 hp).1 hph

/-- **Step (iii) of L3, first half.** As long as `y` does not get into lockstep with `b`, it has a host in
every window from `w + 2N + 2` to `w + 4N`. -/
theorem touch (h0 : σ₀ ≤ σ₁) (h1 : σ₁ < (R.st t b).slot) (hW : (P.coord σ₁).win = w + 1)
    (hN : ∀ σ, σ₁ ≤ σ → σ < (R.st t b).slot → (P.coord σ).win ≤ w + 4 * P.N →
      ¬ Lock R b y h (mid R b y σ))
    (hv : w + 2 * P.N + 2 ≤ v) (hv' : v ≤ w + 4 * P.N) :
    ∃ u, mid R b y σ₁ + 1 ≤ u ∧ u ≤ t ∧ (R.st u y).slot < (R.st t b).slot ∧
      (P.coord (R.st u y).slot).win = v ∧ ∃ x, (R.st u y).host = some x := by
  have hS := S.hi
  have hfar := S.far
  have hSb : σ₀ ≤ (R.st t b).slot := h0.trans h1.le
  have hvK : v < windows P.N := by
    have := S.ph.win_eq hSb hS
    have h2 : ((R.st t b).slot - σ₀) / (2 * s) < windows P.N := Nat.div_lt_of_lt_mul (by omega)
    omega
  obtain ⟨σ', a1, a2, a3, a4⟩ := S.ph.exists_slot hvK S.ph.s1 (h.testBit 0)
  have h01 := S.ph.one
  obtain ⟨σ, rfl⟩ : ∃ σ, σ' = σ + 1 := ⟨σ' - 1, by omega⟩
  have hσ1 : σ₁ ≤ σ := by
    have : σ₁ < σ + 1 := S.ph.lt_of_win (by omega) (by omega) (by omega)
    omega
  have hσt : σ + 1 < (R.st t b).slot := S.ph.lt_of_win hSb a2 (by omega)
  have wh : (P.coord (σ + 1)).waits (some h) = true := by rw [a4]; simp
  have hWσ := S.ph.win_mono h0 hσ1 (by omega)
  obtain ⟨m1, m2, m3, -⟩ := S.mid_spec hσt
  obtain ⟨b1, -, -⟩ := S.mid_idle (σ := σ + 1) (Or.inr rfl) (by omega) hσt
  have lm := S.ly.mono m2 m3.le
  obtain ⟨vy, q1, q2, q3, q4, q5, q6, q7⟩ := Setting.entry S.hy lm b1.ge (S.nf (by omega) (by omega))
  have lv := S.ly.mono q1 (by omega)
  have hen : R.enter y ≤ vy + 1 := by omega
  have n1 := S.mid_spec h1
  have hlt : mid R b y σ₁ < vy + 1 := by
    refine Setting.lt_of_slot S.hy (S.ly.mono n1.2.1 n1.2.2.1.le) hen ?_
    rw [(S.mid_idle (Or.inr rfl) h0 h1).1, q6]; omega
  rcases hh : (R.st (vy + 1) y).host with _ | x
  · have hwalk : (R.st (vy + 1) y).mode = .walk 0 := by rw [q7, hh]; rfl
    have hT := S.trip_le hσt (Or.inr rfl) lv q5
    have hL : R.Live (vy + 1 + (2 * P.X + 2)) y := S.ly.mono (by omega) (by omega)
    have tN := (Setting.turn_part S.hy hen hL hwalk).2.2.2.2
    rcases (tN.2 hh).2.2 with ⟨-, hoff⟩ | ⟨m, hm, hne, -, hcand⟩
    · exfalso
      obtain ⟨m, hm, hpm⟩ := (tripStatement P R y S.hy (vy + 1) hen hL hwalk).2.1
        (R.pos (R.enter b + (P.home σ - P.T)) b)
      rw [Setting.clock_eq S.hy lv] at q4 q5
      have g1 := P.home_lt σ
      have g2 := P.T_le_home σ
      have c1 := S.c1
      have c2 := S.c2
      have hρb : R.enter b ≤ vy + 1 + m := by omega
      obtain ⟨d1, d2, d3, d4⟩ := S.b_rest (h0.trans hσ1) hσt (by omega) wh hρb (by omega) (by omega)
      have hmat : (P.coord (σ + 1)).Matches h := S.match_h (by omega) (by omega) hSb
      rcases (Setting.present_congr (hpm.trans d1.symm)).2 (S.calm hρb d2 d3 d4).2.1 with k | k
      · have := (Setting.inv S.hy (S.ly.mono hen (by omega))).own (by rw [q6, ← k]; exact hmat)
        rw [hh] at this; cases this
      · have hin : h ∈ R.off (vy + 1) y m := by
          refine Finset.mem_filter.2 ⟨k, by rw [q6]; exact hmat, by rw [q6]; exact wh, fun p hp hph => ?_⟩
          have := (S.avoid h0 h1 hW hN hlt (by omega) (by rw [q6]; exact hσt)
            (by rw [q6, a3]; exact hv')).2 p hp hph
          rw [q6, a3]; unfold cool; omega
        rw [hoff m (Nat.lt_succ_of_le hm)] at hin
        exact absurd hin (Finset.notMem_empty h)
    · have hτ : target (R.st (vy + 1 + (P.X + 1)) y) = m := by unfold target; rw [hcand]; rfl
      obtain ⟨-, s2, -, s4, -⟩ := Setting.settle_part S.hy hen hL hwalk hτ (Nat.lt_succ_iff.1 hm)
      exact ⟨_, by omega, by omega, by rw [s2, q6]; exact hσt, by rw [s2, q6, a3], _, s4 _ hcand⟩
  · exact ⟨vy + 1, hlt, by omega, by rw [q6]; exact hσt, by rw [q6, a3], x, hh⟩

/-- **Step (iii) of L3, second half.** `y` does not have one host `x ≠ h` in two windows `v` and `v' ≥ v + 2`
that are at most `2N` apart: by the cooldown it would have kept `x` in between, against step (i). -/
theorem two_windows (hu0 : R.enter y ≤ u) (hu0' : R.enter y ≤ u') (hut : u ≤ t) (hut' : u' ≤ t)
    (hsu : σ₀ ≤ (R.st u y).slot) (hsu0 : σ₀ ≤ (R.st u' y).slot) (hsu' : (R.st u' y).slot < (R.st t b).slot)
    (hvt : (R.st u y).slot < (R.st t b).slot)
    (hwu : (P.coord (R.st u y).slot).win = v) (hwu' : (P.coord (R.st u' y).slot).win = v') (hv : w ≤ v)
    (hvv : v + 2 ≤ v') (hvv' : v' ≤ v + 2 * P.N) (hx : (R.st u y).host = some x)
    (hx' : (R.st u' y).host = some x) (hxh : x ≠ h) : False := by
  have hS := S.hi
  have lu := S.ly.mono hu0 hut
  have lu' := S.ly.mono hu0' hut'
  have hsl : (R.st u y).slot < (R.st u' y).slot := S.ph.lt_of_win hsu0 (by omega) (by omega)
  have huu := Setting.lt_of_slot S.hy lu hu0' hsl
  have hstep : ∀ ρ, u ≤ ρ → ρ < u' → R.Live ρ y ∧ R.Live (ρ + 1) y ∧
      (P.coord ((R.st ρ y).slot + 1)).first = false ∧ v ≤ (P.coord (R.st ρ y).slot).win ∧
      (P.coord (R.st ρ y).slot).win ≤ v + cool P.N := by
    intro ρ k1 k2
    have l0 := S.ly.mono (hu0.trans k1) (by omega)
    have l1 := S.ly.mono (by omega : R.enter y ≤ ρ + 1) (by omega)
    have e1 := Setting.slot_mono S.hy l0 hu0 k1
    have e2 := Setting.slot_mono S.hy lu' l0.1 k2.le
    refine ⟨l0, l1, S.nf (hsu.trans e1) (by omega), ?_, ?_⟩
    · rw [← hwu]; exact S.ph.win_mono hsu e1 (by omega)
    · have := S.ph.win_mono (hsu.trans e1) e2 (by omega)
      unfold cool; omega
  have hcool : ∀ ρ, u ≤ ρ → ρ ≤ u' → ¬ Cooling x v (R.st ρ y) := by
    intro ρ k1 k2 hc
    have : ∀ a, ρ ≤ a → a ≤ u' → Cooling x v (R.st a y) := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => exact fun _ => hc
      | succ a ha ih =>
        intro k3
        obtain ⟨l0, l1, hf, -, h5⟩ := hstep a (k1.trans ha) k3
        exact (Setting.step_core S.hy l1 l0.1 (Setting.no_tail S.hy l0 hf)).cooling (fun _ => hf) h5
          (ih (by omega))
    exact (this u' k2 le_rfl).2.1 hx'
  have hold : ∀ ρ, u ≤ ρ → ρ ≤ u' → (R.st ρ y).host = some x := by
    intro ρ k1
    induction ρ, k1 using Nat.le_induction with
    | base => exact fun _ => hx
    | succ ρ k1 ih =>
      intro k2
      obtain ⟨l0, l1, hf, h4, -⟩ := hstep ρ k1 k2
      exact ((Setting.step_core S.hy l1 l0.1 (Setting.no_tail S.hy l0 hf)).hold (fun _ => hf)
        (Setting.excl S.hy l0) (ih (by omega)) h4).resolve_right (hcool (ρ + 1) (by omega) k2)
  have hSb : σ₀ ≤ (R.st t b).slot := by omega
  have mx := (S.ph.matches_iff hsu (by omega)).1 ((Setting.inv S.hy lu).host x hx).1
  have mh := (S.ph.matches_iff hsu (by omega)).1 (S.match_h hsu (by omega) hSb)
  obtain ⟨k, hk, hkb⟩ := exists_bit_ne mx.2.1 mh.2.1 hxh
  have hvK : v + 1 < windows P.N := by
    have := S.ph.win_eq (σ := (R.st u' y).slot) (by omega) (by omega)
    have h2 : ((R.st u' y).slot - σ₀) / (2 * s) < windows P.N := Nat.div_lt_of_lt_mul (by omega)
    omega
  obtain ⟨σ', a1, a2, a3, a4⟩ := S.ph.exists_slot hvK hk (x.testBit k)
  have h01 := S.ph.one
  obtain ⟨σ, rfl⟩ : ∃ σ, σ' = σ + 1 := ⟨σ' - 1, by omega⟩
  have e1 : (R.st u y).slot < σ + 1 := S.ph.lt_of_win (by omega) (by omega) (by omega)
  have e2 : σ + 1 < (R.st u' y).slot := S.ph.lt_of_win (by omega) a2 (by omega)
  refine S.no_hold (σ := σ) (x := x) (by omega) (by omega) (by omega)
    ((S.ph.matches_iff (by omega) a2).2 mx) hxh (by rw [a4]; simp) ?_ hu0 huu.le hut' (by omega) e2 hold
  rw [a4]
  simpa using fun e => hkb e.symm

/-- **Steps (iii) and (iv) of L3, the count.** `y ≠ b` gets into lockstep with `b` in a window from `w + 1` to
`w + 4N`: otherwise it has a host other than `h` and its own label in each of `2N - 1` windows, each label
in at most two of them, and there are at most `N - 2` such labels. -/
theorem exists_lock (hby : b ≠ y) (h0 : σ₀ ≤ σ₁) (h1 : σ₁ < (R.st t b).slot)
    (hW : (P.coord σ₁).win = w + 1) :
    ∃ σ, σ₁ ≤ σ ∧ σ < (R.st t b).slot ∧ (P.coord σ).win ≤ w + 4 * P.N ∧
      Lock R b y h (mid R b y σ) := by
  classical
  by_contra hn
  have hN : ∀ σ, σ₁ ≤ σ → σ < (R.st t b).slot → (P.coord σ).win ≤ w + 4 * P.N →
      ¬ Lock R b y h (mid R b y σ) := fun σ a1 a2 a3 a4 => hn ⟨σ, a1, a2, a3, a4⟩
  have hS := S.hi
  have hSb : σ₀ ≤ (R.st t b).slot := h0.trans h1.le
  have hcard : (Finset.univ : Finset R.Ag).card ≤ P.N :=
    (Finset.card_fin _).le.trans (R.agents.le.trans R.team)
  have hN2 : 2 ≤ P.N := by
    refine le_trans ?_ hcard
    exact (Finset.card_pair hby).ge.trans (Finset.card_le_card (Finset.subset_univ _))
  have n1 := S.mid_spec h1
  -- one round with a host in each window
  have T : ∀ v, w + 2 * P.N + 2 ≤ v → v ≤ w + 4 * P.N → ∃ x u, R.enter y ≤ u ∧ u ≤ t ∧
      σ₀ ≤ (R.st u y).slot ∧ (R.st u y).slot < (R.st t b).slot ∧ (P.coord (R.st u y).slot).win = v ∧
      (R.st u y).host = some x ∧ x ≠ h ∧ ∃ a, R.lab a = x := by
    intro v a1 a2
    obtain ⟨u, b1, b2, b3, b4, x, b5⟩ := S.touch h0 h1 hW hN a1 a2
    have hu : R.enter y ≤ u := by omega
    have lu := S.ly.mono hu b2
    have c1 := Setting.slot_mono S.hy lu n1.2.1 (by omega : mid R b y σ₁ ≤ u)
    rw [(S.mid_idle (Or.inr rfl) h0 h1).1] at c1
    exact ⟨x, u, hu, b2, h0.trans c1, b3, b4, b5,
      fun e => (S.avoid h0 h1 hW hN b1 b2 b3 (by omega)).1 (e ▸ b5), ((Setting.inv S.hy lu).host x b5).2⟩
  -- the own label of `y` does not match
  have hyM : ∀ σ, σ₀ ≤ σ → σ < (R.st t b).slot → ¬ (P.coord σ).Matches (R.lab y) := by
    intro σ a1 a2 a3
    have M := (S.ph.matches_iff a1 (by omega)).1 a3
    obtain ⟨x, u, b1, b2, b3, b4, b5, b6, b7, -⟩ := T (w + 2 * P.N + 2) le_rfl (by omega)
    obtain ⟨x', u', c1, c2, c3, c4, c5, c6, c7, -⟩ := T (w + 2 * P.N + 4) (by omega) (by omega)
    have e1 := (Setting.inv S.hy (S.ly.mono b1 b2)).own ((S.ph.matches_iff b3 (by omega)).2 M)
    have e2 := (Setting.inv S.hy (S.ly.mono c1 c2)).own ((S.ph.matches_iff c3 (by omega)).2 M)
    rw [b6] at e1
    exact S.two_windows b1 c1 b2 c2 b3 c3 c4 b4 b5 c5 (by omega) (by omega) (by omega) b6
      (e2.trans e1.symm) b7
  have hhy : h ≠ R.lab y := fun e => hyM σ₁ h0 h1 (e ▸ S.match_h h0 (by omega) hSb)
  have hhl : ∃ a, R.lab a = h := ((Setting.inv S.hb S.lb).host h S.host).2
  choose! f g T using T
  set I := Finset.Icc (w + 2 * P.N + 2) (w + 4 * P.N) with hI
  have hIc : I.card = 2 * P.N - 1 := by rw [hI, Nat.card_Icc]; omega
  have hsub : I.image f ⊆ ((Finset.univ.image R.lab).erase h).erase (R.lab y) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v1, v2⟩ := Finset.mem_Icc.1 hv
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, a, b8⟩ := T v v1 v2
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_erase.2 ⟨b7, Finset.mem_image.2 ⟨a, Finset.mem_univ a, b8⟩⟩⟩
    exact hyM _ b3 b4 (e ▸ ((Setting.inv S.hy (S.ly.mono b1 b2)).host _ b6).1)
  have hc1 : (I.image f).card ≤ P.N - 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    obtain ⟨a, ha⟩ := hhl
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hhy.symm, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩),
      Finset.card_erase_of_mem (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)]
    have := (Finset.card_image_le (s := Finset.univ) (f := R.lab)).trans hcard
    omega
  have hc2 : I.card ≤ 2 * (I.image f).card := by
    refine Finset.card_le_mul_card_image I 2 fun x hx => ?_
    set A := I.filter fun v => f v = x with hA
    rcases A.eq_empty_or_nonempty with e | e
    · rw [e]; exact Nat.zero_le _
    · refine (Finset.card_le_card (t := {A.min' e, A.min' e + 1}) fun v hv => ?_).trans Finset.card_le_two
      have k1 := A.min'_le v hv
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (A.min'_mem e)
      obtain ⟨p3, p4⟩ := Finset.mem_filter.1 hv
      obtain ⟨r1, r2⟩ := Finset.mem_Icc.1 p1
      obtain ⟨r3, r4⟩ := Finset.mem_Icc.1 p3
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := T _ r1 r2
      obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := T _ r3 r4
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hq
      rw [not_or] at hq
      exact S.two_windows b1 c1 b2 c2 b3 c3 c4 b4 b5 c5 (by omega) (by omega) (by omega) b6
        (by rw [c6, p4, p2]) b7
  omega

/-- `b` is not in a tail in the rounds of the phase before `t`. -/
theorem nontail (hu : R.enter b ≤ u) (hut : u ≤ t) (h0 : σ₀ ≤ (R.st u b).slot) (k : ℕ) :
    (R.st u b).mode ≠ .tail k := by
  intro hk
  have hS := S.hi
  have a := Setting.slot_mono S.hb S.lb hu hut
  by_cases hq : (R.st t b).slot = (R.st u b).slot
  · obtain ⟨k', hk'⟩ := Setting.tail_range S.hb S.lb hu hut ⟨k, hk⟩ hq
    exact S.nt k' hk'
  · exact Setting.no_tail S.hb (S.lb.mono hu hut) (S.nf h0 (by omega)) k hk

/-- **Lockstep lasts to round `t`**, and `last` of `y` does not change on the way. -/
theorem lock_to_end (hC : R.Close) (h0 : σ₀ ≤ σ) (h1 : σ < (R.st t b).slot) (hw : w < (P.coord σ).win)
    (hw' : (P.coord σ).win ≤ w + 4 * P.N) (hL : Lock R b y h (mid R b y σ)) :
    R.Lockstep t b y ∧ (R.st t y).last ≤ w + 4 * P.N := by
  have hS := S.hi
  obtain ⟨m1, m2, m3, -⟩ := S.mid_spec h1
  have ab := (S.mid_idle (Or.inl rfl) h0 h1).1
  have key : ∀ ρ, mid R b y σ ≤ ρ → ρ ≤ t →
      Lock R b y h ρ ∧ (R.st ρ y).last ≤ w + 4 * P.N := by
    intro ρ hρ
    induction ρ, hρ using Nat.le_induction with
    | base =>
      intro _
      refine ⟨hL, ?_⟩
      have := (Setting.inv S.hy (S.ly.mono m2 m3.le)).last
      rw [(S.mid_idle (Or.inr rfl) h0 h1).1] at this
      exact this.trans hw'
    | succ ρ hρ ih =>
      intro k
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      have b0 : R.enter b ≤ ρ := m1.trans hρ
      have y0 : R.enter y ≤ ρ := m2.trans hρ
      have lb0 := S.lb.mono b0 (by omega)
      have lb1 := S.lb.mono (by omega : R.enter b ≤ ρ + 1) k
      have ly0 := S.ly.mono y0 (by omega)
      have ly1 := S.ly.mono (by omega : R.enter y ≤ ρ + 1) k
      have e1 := Setting.slot_mono S.hb lb0 m1 hρ
      rw [ab] at e1
      have e2 := Setting.slot_mono S.hb S.lb b0 (by omega : ρ ≤ t)
      have e3 := Setting.slot_mono S.hb S.lb lb1.1 k
      have hwρ : w < (P.coord (R.st ρ b).slot).win := hw.trans_le (S.ph.win_mono h0 e1 (by omega))
      have hcb := S.calm b0 k (h0.trans e1) hwρ
      have nt := S.nontail b0 (by omega) (h0.trans e1)
      have j1 := keepStatement P R hC b S.hb y S.hy ρ b0 y0 lb1 ly1 i1 (by rw [i2]; simp) nt
      obtain ⟨z1, z2, z3, z4, z5⟩ := i1
      have hfb : (R.st (ρ + 1) b).slot ≠ (R.st ρ b).slot → (P.coord ((R.st ρ b).slot + 1)).first = false := by
        intro hq
        have := Setting.slot_mono S.hb lb1 b0 (Nat.le_succ ρ)
        exact S.ph.nf (h0.trans e1) (by omega)
      have hhy : (R.st ρ y).host = some h := z4.symm.trans i2
      have hcy : Calm (R.lab y) (P.coord (R.st ρ y).slot) (R.near ρ y) (R.st ρ y) := by
        refine ⟨h, hhy, (Setting.present_congr z1).1 hcb.2.1, fun x hx hxm => ?_⟩
        exact S.only_h b0 k (h0.trans e1) hwρ (by rw [z2]; exact hxm)
          ((Setting.present_congr z1).2 (Or.inr hx))
      have hy1 := (Setting.step_core S.hy ly1 y0 (by rw [← z3]; exact nt)).calm hcy
        (Setting.excl S.hy ly0) (by rw [← z2, ← j1.2.1]; exact hfb)
      have hb1 := (Setting.step_core S.hb lb1 b0 nt).calm ⟨h, hcb⟩ (Setting.excl S.hb lb0) hfb
      exact ⟨⟨j1, hb1.2.trans i2⟩, hy1.1.le.trans i3⟩
  obtain ⟨a, c⟩ := key t m3.le le_rfl
  exact ⟨a.1, c⟩

end Scene

/-- **P3.3, safety (L3).** -/
theorem safetyStatement : SafetyStatement := by
  intro P R hC b hb t hl hnt hfar y hy
  have lb := hl b hb
  have hN := Setting.N_pos b
  by_cases hby : b = y
  · subst hby; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.le_add_right _ _⟩
  have h1 : 1 ≤ (R.st t b).slot := by
    by_contra h0
    have e : (R.st t b).slot = 0 := by omega
    have e' : (P.coord 0).win = 0 := by
      show (0 - stageStart P.N (stageOf P.N 0)) / _ % _ = 0
      simp
    rw [e, e'] at hfar; omega
  obtain ⟨σ₀, s, q, r, H, a1, a2⟩ := exists_phase hN h1
  set w := (R.st t b).last with hw
  have hK : w + 1 < windows P.N := by
    have := H.win_eq a1 a2
    have h2 : ((R.st t b).slot - σ₀) / (2 * s) < windows P.N := Nat.div_lt_of_lt_mul (by omega)
    omega
  obtain ⟨σ₁, b1, b2, b3, -⟩ := H.exists_slot hK H.s1 false
  have b4 : σ₁ < (R.st t b).slot := H.lt_of_win a1 b2 (by omega)
  have h01 := H.one
  have h0 : σ₀ < σ₁ := by
    have : 0 < 2 * s * (w + 1) := by have := H.s1; positivity
    omega
  -- the host of `b`
  obtain ⟨h, hh⟩ : ∃ h, (R.st t b).host = some h := by
    obtain ⟨σ, rfl⟩ : ∃ σ, σ₁ = σ + 1 := ⟨σ₁ - 1, by omega⟩
    obtain ⟨v, p1, p2, -, -, -, p6, -⟩ := Setting.entry hb lb b4.le (H.nf (by omega) b2)
    have hv : v + 1 < t := Setting.lt_of_slot hb (lb.mono (by omega) p2) lb.1 (by rw [p6]; exact b4)
    obtain ⟨-, k⟩ := Setting.quiet_back (u := v + 1) H hb lb a2 hnt (by omega) p2 (by rw [p6]; omega)
    obtain ⟨k1, k2⟩ := k (by rw [p6, b3]; omega)
    obtain ⟨h, k3, -⟩ := k2 hv
    exact ⟨h, k1.symm.trans k3⟩
  have S : Scene R b y t σ₀ s q r w h :=
    ⟨hb, hy, hC b hb y hy, hC y hy b hb, lb, hl y hy, H, a2, hnt, rfl, hh, hfar⟩
  obtain ⟨σ, c1, c2, c3, c4⟩ := S.exists_lock hby h0.le b4 b3
  refine S.lock_to_end hC (h0.le.trans c1) c2 ?_ c3 c4
  have := H.win_mono h0.le c1 (by omega)
  omega

/-! ## E. The end of a phase, and `last = 0` in an isolating phase

These four lemmas are shared by `WeakKnown.lean` (#7072) and `WeakUnknown.lean` (#7075), which both
import this file; previously `WeakUnknown.lean` repeated them as private copies. -/

/-- The slot before the first slot of a phase is in the last window of its own phase. -/
theorem win_of_last {P : Par} (hN : 1 ≤ P.N) {σ : ℕ} (hσ : 1 ≤ σ)
    (hf : (P.coord (σ + 1)).first = true) : (P.coord σ).win = windows P.N - 1 := by
  obtain ⟨σ₀, s, q, r, H, h1, h2⟩ := exists_phase hN hσ
  have he : σ + 1 = σ₀ + 2 * s * windows P.N := by
    by_contra hn
    have := H.nf h1 (by omega)
    rw [hf] at this; cases this
  have hs := H.s1
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (windows_pos P.N).ne'
  rw [H.win_eq h1 h2, show σ - σ₀ = 2 * s * windows P.N - 1 by omega, hK, Nat.mul_succ,
    show 2 * s * K + 2 * s - 1 = 2 * s * K + (2 * s - 1) by omega, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega)]
  rfl

/-- After the last slot of a phase the next phase begins. -/
theorem Phase.next_first {P : Par} {σ₀ s q r : ℕ} (H : Phase P σ₀ s q r) (hN : 1 ≤ P.N) :
    (P.coord (σ₀ + 2 * s * windows P.N)).first = true := by
  have h0 := H.one
  have hs := H.s1
  have hB : 0 < 2 * s * windows P.N := by have := windows_pos P.N; positivity
  obtain ⟨σ₁, s', q', r', H', h1, h2⟩ := exists_phase hN
    (show 1 ≤ σ₀ + 2 * s * windows P.N by omega)
  by_cases h : σ₁ = σ₀ + 2 * s * windows P.N
  · rw [H'.coord_eq h1 h2]
    exact decide_eq_true (by omega)
  · exfalso
    have e1 := H.coord_eq (σ := σ₀ + 2 * s * windows P.N - 1) (by omega) (by omega)
    have e2 := H'.coord_eq (σ := σ₀ + 2 * s * windows P.N - 1) (by omega) (by omega)
    rw [e1] at e2
    simp only [Coord.mk.injEq] at e2
    obtain ⟨rfl, -, -, a1, a2, a3, -⟩ := e2
    have a4 := decide_eq_decide.1 a3
    have b1 := Nat.div_add_mod (σ₀ + 2 * s * windows P.N - 1 - σ₀) (2 * s)
    have b2 := Nat.div_add_mod (σ₀ + 2 * s * windows P.N - 1 - σ₁) (2 * s)
    rw [← a1] at b2
    omega

theorem enter_mode_ne {l : ℕ} {c : Coord} {s : St} (k : ℕ) : (enter l c s).mode ≠ .tail k := by
  unfold enter; dsimp only
  generalize c.waits _ = b
  cases b <;> (intro h; cases h)

namespace Setting
variable {P : Par} {R : Setting P} {g : R.Ag} {u : ℕ}

/-- **L2, first half.** In a phase in which the label of `g` is the only matching one, `g` is its own host
and never sees another matching label, so its `last` is `0`. -/
theorem own_last {σ₀ s q r : ℕ} (H : Phase P σ₀ s q r) (hg : g ∉ R.F)
    (honly : ∀ a, (P.coord σ₀).Matches (R.lab a) ↔ a = g) (hl : R.Live u g)
    (h1 : σ₀ ≤ (R.st u g).slot) (h2 : (R.st u g).slot < σ₀ + 2 * s * windows P.N) :
    (R.st u g).last = 0 := by
  have hK : 0 < 2 * s * windows P.N := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl.1
  induction d with
  | zero =>
    have e : R.st (R.enter g + 0) g = St.start P.T := R.fresh g hg
    rw [e]; rfl
  | succ d ih =>
    have hu : R.enter g ≤ R.enter g + d := Nat.le_add_right _ _
    have hl0 := hl.mono hu (by omega)
    rw [← Nat.add_assoc] at hl h1 h2 ⊢
    set u := R.enter g + d
    by_cases ht : ∃ k, (R.st u g).mode = .tail k
    · obtain ⟨k, hk⟩ := ht
      have h3 := (R.sound hg hl0).1.2.2
      rw [hk] at h3
      have hf := h3.2.2.2.1.2
      rw [R.st_succ hg hl hu, rule_tail hk] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢
      · exact ih hl0 h1 h2
      · unfold WeakKnown.enter; dsimp only; rw [ite_eq_left hf]
    · rw [not_exists] at ht
      have hc := step_core hg hl hu ht
      by_cases h3 : σ₀ ≤ (R.st u g).slot
      · have hss := slot_step hg hl hu
        have h4 : (R.st u g).slot < σ₀ + 2 * s * windows P.N := by omega
        have hM : ∀ a, (P.coord (R.st u g).slot).Matches (R.lab a) ↔ a = g := fun a =>
          (H.matches_iff h3 h4).trans ((H.matches_iff le_rfl (by omega)).symm.trans (honly a))
        refine (hc.calm ⟨R.lab g, (inv hg hl0).own ((hM g).2 rfl), Or.inl rfl, fun x hx hm => ?_⟩
          (excl hg hl0) fun hne => H.nf h3 (by omega)).1.trans (ih hl0 h3 h4)
        obtain ⟨a, h5, -, rfl⟩ := mem_near.1 hx
        exact absurd ((hM a).1 hm) h5
      · rcases hc with ⟨h4, -⟩ | ⟨-, -, h4⟩
        · omega
        · have h5 : (R.st (u + 1) g).slot = (R.st u g).slot + 1 := by
            rw [h4]; show (look _ _ _ _).slot + 1 = _; rw [look_slot]
          have h6 : (R.st u g).slot + 1 = σ₀ := by omega
          rw [h4, h6]
          unfold WeakKnown.enter; dsimp only
          rw [H.coord_eq le_rfl (by omega)]
          simp

end Setting

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
