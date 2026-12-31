module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown.Safety
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

@[expose] public section

/-!
# Weak Byzantine gathering with known size: Theorem 3.6 of [Dieudonne2014Mischief] (hub task #7072)

This file proves `dieudonne36StrictTime` of `Survey/GatheringGraphs/FaultBudgetRows.lean` as stated there. It
is part P4 of #7072: progress (L2), the common stop (L4) and the assembly.

**Source.** [Dieudonne2014Mischief] (D14), Theorem 3.6 (p. 1:10): in a graph of known size `n` with weakly
Byzantine agents, any number of them and any number of good agents, all good agents gather, declare and
stop in one round, at most `4 n^4 P(n, |λ|)` rounds after the first wake-up of a good agent; `λ` is the
largest label of a good agent and `P` a polynomial. The model is that of p. 1:3.

**The algorithm is ours, not the source's.** The printed proof of Theorem 3.6 rests on Lemma 3.4 (p. 1:9),
which is false for the blacklist of Definition 3.1 (p. 1:8; `BlacklistCounterexample.lean`, #7079). The theorem
only asks for some algorithm, and `prog n` of `WeakKnown/Rule.lean` (#7076) is one. The printed algorithm
is NOT FORMALISED. Our polynomial is `timeP` of `Rule.lean`; the factor `4 n^4` is only padding for it.

**Proof.** `g` is the nonfaulty agent with the smallest label, `s = max 1 |g|`.
* L2. Some phase of stage `s` has the label of `g` as its only matching one (`known_phase`, from L1). There `g`
  is its own host and sees no other matching label, so its `last` stays `0` (`Setting.own_last`) and its
  stop decision at the end of the phase is true (`Setting.own_decides`). So some nonfaulty agent decides
  before its horizon.
* L4. Take the first round in which the decision of a nonfaulty agent `b` becomes true. This is the end of a
  phase, and `b` has at least `4N + 2` quiet windows (`Setting.decided`, `win_of_last`). By L3
  (`safetyStatement`) every nonfaulty agent is in lockstep with `b` and the numbers `last` differ by at most
  `4N`; by A1 (`stops_congr`, `starts_iff`) all of them decide in this round (`Setting.agree_together`).
* Time. The decision comes more than `X` rounds before the horizon of `g`, and `g` wakes up at most `X`
  rounds after the first good agent (`wakeStatement`). The horizon of `g` is at most `4 n^4 timeP n |λ|`.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| D14 Thm 3.6 (p. 1:10), simultaneous stop, time `4 n^4 P(n, \|λ\|)` | `dieudonne36_strictTime : dieudonne36StrictTime` | PROVED by another algorithm; no hypothesis |
| D14 Thm 3.6 (p. 1:10), time of the model | `dieudonne36_time : dieudonne36Time` | PROVED, from `dieudonne36_strictTime` |
| D14 Thm 3.6 (p. 1:10), simultaneous stop, no time | `dieudonne36_strict : dieudonne36Strict` | PROVED, from `dieudonne36_strictTime` |
| D14 Thm 3.6 (p. 1:10), gathering | `dieudonne36_holds : dieudonne36` | PROVED, from `dieudonne36_strict` |
| the last slot of a phase (ours) | `win_of_last`, `Phase.next_first` | PROVED in `WeakKnown/Safety.lean`; `N ≥ 1`; `win_of_last`: slot `≥ 1`, a phase begins after it |
| when a decision becomes true (ours) | `Setting.decided` | PROVED; nonfaulty, started, `Live (t + 1)`, decision false in round `t` and true in round `t + 1` |
| L4, common decision (ours) | `Setting.agree_together` | PROVED; `Close`, every nonfaulty agent started and `Live (t + 1)`, the decision of the nonfaulty `b` becomes true in round `t` |
| L2, progress (ours) | `Setting.own_last` (in `WeakKnown/Safety.lean`), `Setting.own_decides` | PROVED; nonfaulty `g`, `Live`, a phase in which only the label of `g` matches; `own_last`: in the phase; `own_decides`: past its last window |
| the phase of a label (ours) | `known_phase` | PROVED; distinct labels, team `≤ n`, label length `≤ s`, `s ≥ 1` |
| L2 and L4 with the time (ours) | `KnownRun.common_stop` | PROVED; `KnownRun`, `g` nonfaulty with the smallest label of the nonfaulty agents |
| D14 Def. 3.1, Lemmas 3.2 and 3.3 (pp. 1:8-1:9), printed algorithm (p. 1:10) | none | NOT FORMALISED |
| D14 Lemma 3.4 (p. 1:9) | none here | false; refuted in `BlacklistCounterexample.lean` |

**Deviations** of the statement from the source are V2 to V5 of `FaultBudgetRows.lean`: the register has to be
bounded (stronger), one algorithm for each `f` (weaker; `prog n` does not depend on `f`), label `0` is
admitted (stronger), the agents know the port bound and see the arrival ports (weaker), and `f = 0` is outside.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

/-! ## A. The end of a phase -/

theorem enter_agree {l : ℕ} {c : Coord} {s : St} (h : s.agree = false) : (enter l c s).agree = false := by
  unfold enter; dsimp only; split_ifs
  · rfl
  · exact h

theorem settle_agree (c : Coord) (s : St) : (settle c s).agree = s.agree := by
  unfold settle; split <;> rfl

namespace Setting
variable {P : Par} {R : Setting P} {i b g : R.Ag} {t u : ℕ}

/-- **When the decision becomes true**: at the end of the last slot of a phase, by the stop condition. -/
theorem decided (hi : i ∉ R.F) (hl : R.Live (t + 1) i) (hu : R.enter i ≤ t)
    (h0 : (R.st t i).agree = false) (h1 : (R.st (t + 1) i).agree = true) :
    (R.st t i).mode = .idle ∧ Starts P (R.st t i) (lift R.π (others R.e t i)) ∧
      P.Tailed ((R.st t i).slot + 1) ∧ Stops P.N (R.st t i) (lift R.π (others R.e t i)) := by
  rw [R.st_succ hi hl hu] at h1
  rcases hm : (R.st t i).mode with _ | k | _ | k
  · rw [rule_idle hm] at h1
    split_ifs at h1 with h2 h3
    · exact ⟨rfl, h2, h3, of_decide_eq_true h1⟩
    · rw [enter_agree (look_agree.trans h0)] at h1; cases h1
    · rw [look_agree, h0] at h1; cases h1
  · by_cases hk : k < P.U.length
    · rw [rule_walk_lt hm hk] at h1
      have h2 := h1.symm.trans (note_agree.trans (look_agree.trans h0)); cases h2
    · rw [rule_walk_end hm hk] at h1
      have h2 := h1.symm.trans (note_agree.trans (look_agree.trans h0)); cases h2
  · rw [rule_back hm] at h1
    split_ifs at h1
    · have h2 := h1.symm.trans (look_agree.trans h0); cases h2
    · rw [settle_agree, look_agree, h0] at h1; cases h1
  · rw [rule_tail hm] at h1
    split_ifs at h1
    · have h2 := h1.symm.trans h0; cases h2
    · rw [enter_agree (s := { R.st t i with clock := (R.st t i).clock + 1 }) h0] at h1; cases h1

/-- **L4, the common stop.** If the decision of a nonfaulty agent `b` becomes true in round `t`, that of
every nonfaulty agent does, and they are all on the node of `b`. -/
theorem agree_together (hC : R.Close) (hl : ∀ y ∉ R.F, R.Live (t + 1) y)
    (hu : ∀ y ∉ R.F, R.enter y ≤ t) (hb : b ∉ R.F) (h0 : (R.st t b).agree = false)
    (h1 : (R.st (t + 1) b).agree = true) :
    ∀ y ∉ R.F, (R.st (t + 1) y).agree = true ∧ R.pos (t + 1) y = R.pos t b := by
  obtain ⟨m, hst, htl, hsp⟩ := decided hb (hl b hb) (hu b hb) h0 h1
  intro y hy
  have hl' : ∀ y ∉ R.F, R.Live t y := fun y hy => (hl y hy).mono (hu y hy) (Nat.le_succ t)
  have hw := win_of_last (N_pos b) (by have := htl.1; omega) htl.2
  have hq := safety_applies hsp.le
  obtain ⟨L, a1⟩ := safetyStatement P R hC b hb t hl' (fun k => by rw [m]; exact fun h => by cases h)
    (by rw [hw]; exact hq) y hy
  obtain ⟨p1, p2, p3, -, -⟩ := L
  have a2 : (R.st t b).last ≤ (R.st t y).last + 4 * P.N := by
    by_contra hn
    refine hn (safetyStatement P R hC y hy t hl' (fun k => ?_) ?_ b hb).2
    · rw [← p3, m]; exact fun h => by cases h
    · rw [← p2, hw]; omega
  have h := congrArg (Multiset.map fun x : Option ℕ × R.S => (x.1, R.π x.2))
    (others_of_same_node (e := R.e) p1)
  rw [Multiset.map_cons, Multiset.map_cons] at h
  have hsp' := (stops_congr (N := P.N) h (quiet_le_of_last_le a1) (quiet_le_of_last_le a2)).1 hsp
  have hst' := (starts_iff hC hb hy (hl' b hb) (hl' y hy) p1 p2).1 hst
  have m' := p3.symm.trans m
  have htl' : P.Tailed ((R.st t y).slot + 1) := by rw [← p2]; exact htl
  constructor
  · rw [R.st_succ hy (hl y hy) (hu y hy), rule_idle m', ite_eq_left hst', ite_eq_left htl']
    exact decide_eq_true hsp'
  · rw [R.pos_succ hy (hl y hy) (hu y hy) (fun k => by rw [m']; exact fun h => by cases h),
      rule_idle_stay m', p1]
    rfl

/-- **L2, second half.** After that phase the decision of `g` has been true. -/
theorem own_decides {σ₀ s q r : ℕ} (H : Phase P σ₀ s q r) (hg : g ∉ R.F)
    (honly : ∀ a, (P.coord σ₀).Matches (R.lab a) ↔ a = g) (hl : R.Live u g)
    (h : σ₀ + 2 * s * windows P.N ≤ (R.st u g).slot ∨
      ((R.st u g).slot + 1 = σ₀ + 2 * s * windows P.N ∧ ∃ k, (R.st u g).mode = .tail k)) :
    ∃ v, v < u ∧ (R.st (v + 1) g).agree = true := by
  have hN := N_pos g
  have h0 := H.one
  have hs := H.s1
  have hB : 2 ≤ 2 * s * windows P.N := by
    have := Nat.mul_le_mul (show 2 ≤ 2 * s by omega) (windows_pos P.N); omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl.1
  induction d with
  | zero =>
    have e : R.st (R.enter g + 0) g = St.start P.T := R.fresh g hg
    rw [e] at h
    have e2 : (St.start P.T).slot = 0 := rfl
    rw [e2] at h
    omega
  | succ d ih =>
    have hu : R.enter g ≤ R.enter g + d := Nat.le_add_right _ _
    have hl0 := hl.mono hu (by omega)
    rw [← Nat.add_assoc] at hl h ⊢
    set u := R.enter g + d
    by_cases hc : σ₀ + 2 * s * windows P.N ≤ (R.st u g).slot ∨
      ((R.st u g).slot + 1 = σ₀ + 2 * s * windows P.N ∧ ∃ k, (R.st u g).mode = .tail k)
    · obtain ⟨v, h1, h2⟩ := ih hl0 hc
      exact ⟨v, by omega, h2⟩
    rw [not_or, not_and, not_le] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hsame : ∀ s' : St, R.st (u + 1) g = s' → s'.slot = (R.st u g).slot →
        (∀ k, s'.mode ≠ .tail k) → False := by
      rintro s' rfl e1 e2
      rcases h with h | ⟨-, k, hk⟩
      · omega
      · exact e2 k hk
    have hst := R.st_succ hg hl hu
    rcases hm : (R.st u g).mode with _ | k | _ | k
    · rw [rule_idle hm] at hst
      split_ifs at hst with h2 h3
      · have hsl : (R.st (u + 1) g).slot = (R.st u g).slot := by rw [hst]; exact look_slot
        have h4 : (R.st u g).slot + 1 = σ₀ + 2 * s * windows P.N := by
          rcases h with h | ⟨h, -⟩ <;> omega
        refine ⟨u, Nat.lt_succ_self u, ?_⟩
        rw [hst]
        exact decide_eq_true (stops_of_last_zero (R.card_others _ _)
          (own_last H hg honly hl0 (by omega) (by omega)))
      · exfalso
        have hsl : (R.st (u + 1) g).slot = (R.st u g).slot + 1 := by
          rw [hst]; show (look _ _ _ _).slot + 1 = _; rw [look_slot]
        rcases h with h | ⟨-, k, hk⟩
        · have h4 : (R.st u g).slot + 1 = σ₀ + 2 * s * windows P.N := by omega
          exact h3 ⟨by omega, by rw [h4]; exact H.next_first hN⟩
        · rw [hst] at hk; exact enter_mode_ne k hk
      · exact (hsame _ hst look_slot fun k hk => by
          rw [look_mode, hm] at hk; cases hk).elim
    · by_cases hk : k < P.U.length
      · rw [rule_walk_lt hm hk] at hst
        exact (hsame _ hst (note_slot.trans look_slot) fun k hk => by cases hk).elim
      · rw [rule_walk_end hm hk] at hst
        exact (hsame _ hst (note_slot.trans look_slot) fun k hk => by cases hk).elim
    · rw [rule_back hm] at hst
      split_ifs at hst
      · exact (hsame _ hst look_slot fun k hk => by
          have := look_mode.symm.trans hk; rw [hm] at this; cases this).elim
      · exact (hsame _ hst ((settle_slot _).trans look_slot) fun k hk => by
          rw [settle_mode] at hk; cases hk).elim
    · exfalso
      have h3 := (R.sound hg hl0).1.2.2
      rw [hm] at h3
      have hf := h3.2.2.2.1.2
      have h4 : (R.st u g).slot + 1 ≠ σ₀ + 2 * s * windows P.N := fun h => hc2 h ⟨k, hm⟩
      have hss := slot_step hg hl hu
      have h5 : σ₀ ≤ (R.st u g).slot := by rcases h with h | ⟨h, -⟩ <;> omega
      have := H.nf h5 (by omega)
      rw [hf] at this; cases this

end Setting

/-! ## B. The phase of the smallest label, for known size -/

/-- For a label `labels i` of binary length at most `s ≥ 1` there is a phase of stage `s` in which it is
the only matching label of the team. -/
theorem known_phase {n s m : ℕ} (hs : 1 ≤ s) (labels : Fin m → ℕ)
    (hinj : Function.Injective labels) (hm : m ≤ n) (i : Fin m) (hi : Nat.size (labels i) ≤ s) :
    ∃ σ₀ q r, Phase (known n) σ₀ s q r ∧ (∀ a, ((known n).coord σ₀).Matches (labels a) ↔ a = i) ∧
      σ₀ + 2 * s * windows n ≤ stageStart n (s + 1) := by
  have hn : 1 ≤ n := by have := i.pos; omega
  obtain ⟨q, r, h1, h2, h3, h4⟩ := exists_isolating_phase hs labels hinj hm i hi
  have hK := windows_pos n
  have hc := coord_slotOf (side := false) hn h1 h2 h3 hK hs
  rw [← known_coord] at hc
  have h5 : 1 ≤ slotOf n s q r 0 0 false :=
    (show 1 ≤ stageStart n s from Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨σ₀, s', q', r', H, h6, h7⟩ := exists_phase (P := known n) hn h5
  have h8 := H.coord_eq h6 h7
  rw [hc] at h8
  simp only [Coord.mk.injEq] at h8
  obtain ⟨rfl, -, -, -, -, -, h9⟩ := h8
  have h10 : slotOf n s q r 0 0 false = σ₀ := by
    have : slotOf n s q r 0 0 false - σ₀ = 0 := by simpa using h9
    omega
  refine ⟨σ₀, q', r', H, fun a => ?_, ?_⟩
  · rw [← h10, known_coord]; exact h4 0 hK 0 hs false a
  · have h11 := slotOf_lt (n := n) (side := true) h1 h2 h3 (show windows n - 1 < windows n by omega)
      (show s - 1 < s by omega)
    have h12 : slotOf n s q r (windows n - 1) (s - 1) true + 1 =
        slotOf n s q r 0 0 false + 2 * s * windows n := by
      unfold slotOf
      obtain ⟨K, hK'⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [hK']
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Bool.toNat_true, Bool.toNat_false]
      ring
    omega

/-! ## C. The common stop, for known size -/

namespace KnownRun
variable {n k f : ℕ} {w : GraphAgentInstance}
  {h : ((prog n).runAlgorithm k).program.agents = w.team} {e : Run n k w} {F : Set (Ag n k)}

/-- An agent whose decision is true keeps its state and its node. -/
theorem stays (K : KnownRun f h e F) {i : Ag n k} (hi : i ∉ F) {s t : ℕ} (hst : s ≤ t)
    (h1 : (shown e s i).2.agree = true) :
    (shown e t i).2 = (shown e s i).2 ∧ agentPosition e t i = agentPosition e s i := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    by_cases hs : i ∈ e.sched t
    · obtain ⟨h3, h4⟩ := step_awake (K.run.follows t i hi) hs
      have h5 : decision e t i = ((shown e t i).2, .stay) :=
        capped_frozen (Or.inl (by rw [ih.1]; exact h1))
      rw [h5] at h3 h4
      exact ⟨(congrArg Prod.snd h4).trans ih.1, h3.trans ih.2⟩
    · have h3 := step_dormant (K.run.follows t i hi) hs
      have h4 : shown e (t + 1) i = shown e t i := by unfold shown reportedLabel; rw [h3]
      have h5 : agentPosition e (t + 1) i = agentPosition e t i := by unfold agentPosition; rw [h3]
      exact ⟨(congrArg Prod.snd h4).trans ih.1, h5.trans ih.2⟩

/-- Up to its wake-up an agent is in the first state. -/
theorem before_wake (K : KnownRun f h e F) {i : Ag n k} (hi : i ∉ F) {t : ℕ}
    (ht : t ≤ wakeRound e i) : (shown e t i).2 = St.init := by
  have h1 : e.conf t i = e.conf 0 i :=
    dormant_conf (fun s _ => K.run.follows s i hi) fun s hs hm =>
      absurd (Nat.sInf_le (s := {t | i ∈ e.sched t}) hm) (not_le.2 (hs.trans_le ht))
  have h2 : shown e t i = shown e 0 i := by unfold shown reportedLabel; rw [h1]
  rw [h2, (K.run.start_facts i).2]

/-- An agent plays the rule as long as its decision is false and its horizon is not reached. -/
theorem live_of (K : KnownRun f h e F) {i : Ag n k} (hi : i ∉ F) {T : ℕ} (h1 : wakeRound e i ≤ T)
    (h2 : ∀ t < T, (shown e t i).2.agree = false)
    (h3 : T ≤ wakeRound e i + horizon n (lenX n) (w.labels (Fin.cast h i))) :
    (K.setting wakeStatement).Live T i := by
  induction T, h1 using Nat.le_induction with
  | base => exact ⟨le_rfl, fun u h4 h5 => absurd h5 (not_lt.2 h4)⟩
  | succ T h4 ih =>
    have hl := ih (fun t ht => h2 t (by omega)) (by omega)
    refine ⟨h4.trans (Nat.le_succ T), fun u h5 h6 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h6 with h7 | rfl
    · exact hl.2 u h5 h7
    · have hc : (shown e u i).2.clock = 0 + (u - wakeRound e i) :=
        Setting.clock_eq (R := K.setting wakeStatement) hi hl
      exact ⟨h2 u h6, by
        show (shown e u i).2.clock < horizon n (lenX n) (w.labels (Fin.cast h i))
        rw [hc]; omega⟩

/-- **L2 and L4 with the time**: all nonfaulty agents take a true decision in one round `S`, on one node,
and none before. If `g` is the nonfaulty agent with the smallest label, `S` comes more than `X` rounds
before the horizon of `g`. -/
theorem common_stop (K : KnownRun f h e F) {g : Ag n k} (hg : g ∉ F)
    (hmin : ∀ y ∉ F, w.labels (Fin.cast h g) ≤ w.labels (Fin.cast h y)) :
    ∃ S v, S + lenX n ≤ wakeRound e g + horizon n (lenX n) (w.labels (Fin.cast h g)) ∧
      (∀ y ∉ F, y ∈ e.sched S ∧ (shown e S y).2.agree = true ∧ agentPosition e S y = v) ∧
      ∀ t < S, ∀ y ∉ F, (shown e t y).2.agree = false := by
  classical
  let R := K.setting wakeStatement
  have hC : R.Close := K.close wakeStatement
  have hC' : ∀ i ∉ F, ∀ j ∉ F, wakeRound e i ≤ wakeRound e j + lenX n := hC
  set l := w.labels (Fin.cast h g) with hl
  obtain ⟨σ₀, q, r, H, honly, hend⟩ := known_phase (n := n) (s := max 1 (Nat.size l)) (le_max_left _ _)
    w.labels K.labels K.team (Fin.cast h g) (le_max_right _ _)
  have honly' : ∀ a : R.Ag, ((known n).coord σ₀).Matches (R.lab a) ↔ a = g := fun a =>
    (honly _).trans ⟨fun q => Fin.cast_injective h q, fun q => by subst q; rfl⟩
  set σ := σ₀ + 2 * max 1 (Nat.size l) * windows n with hσ
  have hh := lt_horizon (X := lenX n) hend
  have hhome : (known n).home σ = σ * slotLen n (lenX n) (lenX n) + n * (lenX n + 1) + 2 * lenX n + 4 := by
    have h1 : (known n).start σ = (known n).due σ := by
      unfold Par.start; split_ifs <;> rfl
    show (known n).start σ + n * (lenX n + 1) + 2 * lenX n + 4 = _
    rw [h1, known_due]
  have hmono : ∀ y ∉ F, horizon n (lenX n) l ≤ horizon n (lenX n) (w.labels (Fin.cast h y)) :=
    fun y hy => horizonLen_mono _ _ (Nat.size_le_size (hmin y hy))
  set B := wakeRound e g + (known n).home σ with hB
  have hex : ∃ t, t ≤ B ∧ ∃ y ∉ F, (shown e t y).2.agree = true := by
    by_contra hn
    have ha : ∀ t ≤ B, (shown e t g).2.agree = false := fun t ht => by
      by_contra h1
      exact hn ⟨t, ht, g, hg, by simpa using h1⟩
    have hlB : R.Live B g := K.live_of hg (Nat.le_add_right _ _) (fun t ht => ha t ht.le)
      (show B ≤ wakeRound e g + horizon n (lenX n) l by omega)
    have hck : (R.st B g).clock = 0 + (B - wakeRound e g) := Setting.clock_eq (R := R) hg hlB
    have hsl : σ ≤ (R.st B g).slot := Setting.slot_ge (R := R) hg hlB (by rw [hck]; omega)
    obtain ⟨v, h1, h2⟩ := Setting.own_decides (R := R) H hg honly' hlB (Or.inl hsl)
    have h3 := ha (v + 1) h1
    have h4 : (shown e (v + 1) g).2.agree = true := h2
    rw [h3] at h4; cases h4
  obtain ⟨hSB, b, hb, hbS⟩ := Nat.find_spec hex
  have hbefore : ∀ t < Nat.find hex, ∀ y ∉ F, (shown e t y).2.agree = false := fun t ht y hy => by
    by_contra h1
    exact Nat.find_min hex ht ⟨by omega, y, hy, by simpa using h1⟩
  have hbw : wakeRound e b < Nat.find hex := by
    by_contra h1
    rw [K.before_wake hb (not_lt.1 h1)] at hbS; cases hbS
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hm] at hSB hbS hbefore hbw
  have hlive : ∀ y ∉ F, wakeRound e y ≤ m → R.Live (m + 1) y := fun y hy h1 =>
    K.live_of hy (by omega) (fun t ht => hbefore t ht y hy) (by
      have := hC' g hg y hy
      have := hmono y hy
      omega)
  have hbl := hlive b hb (by omega)
  have h0 := hbefore m (Nat.lt_succ_self m) b hb
  obtain ⟨-, hst, -, -⟩ := Setting.decided (R := R) hb hbl (show wakeRound e b ≤ m by omega) h0 hbS
  have hwk : ∀ y ∉ F, wakeRound e y ≤ m := by
    intro y hy
    have h1 := hst.due_le
    have h2 := (known n).due_succ (R.st m b).slot
    have h3 := (known n).slot_fits
    have h4 : (R.st m b).clock = 0 + (m - wakeRound e b) :=
      Setting.clock_eq (R := R) hb (hbl.mono (show wakeRound e b ≤ m by omega) (Nat.le_succ m))
    have h5 := hC' y hy b hb
    have h6 : (known n).D = lenX n := rfl
    rw [h6] at h3
    omega
  have key := Setting.agree_together (R := R) hC (fun y hy => hlive y hy (hwk y hy)) hwk hb h0 hbS
  exact ⟨m + 1, agentPosition e m b, by omega, fun y hy =>
    ⟨R.active y hy _ ((hwk y hy).trans (Nat.le_succ m)), (key y hy).1, (key y hy).2⟩, hbefore⟩

end KnownRun

/-! ## D. The theorem -/

/-- **[Dieudonne2014Mischief], Theorem 3.6 (p. 1:10)**: weakly Byzantine agents, `n` known, any number of
good agents and any fault budget `f ≥ 1`: all good agents stop together on one node at most
`4 n^4 P(n, |λ|)` rounds after the first wake-up of a good agent, `P` a polynomial that does not depend
on `f`. PROVED by another algorithm than the source's. -/
theorem dieudonne36_strictTime : dieudonne36StrictTime := by
  refine ⟨timeP, timeP_poly, fun f hf => ?_⟩
  let alg : (FwKW.model f).Algo := ⟨fun N => ⟨prog N, prog_admissible N⟩, fun _ => rfl⟩
  refine ⟨alg, coversEvery_FwKW f 1 le_rfl alg, ?_⟩
  rintro ⟨w, N⟩ ⟨-, hag, hok⟩ ⟨hg, ht, hN⟩
  obtain rfl : N = w.n := hN
  have hinj : Function.Injective w.labels := hok.2.1
  have hc : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  have hteam : w.team ≤ w.n := by
    simpa using Fintype.card_le_of_injective _ (weak_start_injective f w hok)
  have hstop : SimultaneousStopWithin parts_weakK (axes_weakK f)
      ((prog w.n).runAlgorithm w.team) w ((time36 timeP w : ℕ) : ℕ∞) := by
    intro h e h1 h2 h3
    obtain ⟨F, R⟩ := (weak_iff f h).1 ⟨h1, h2, h3⟩
    have K : KnownRun f h e F := ⟨R, rfl, hc, hinj, hteam⟩
    have hgF : ∀ i ∈ goodTeamOf (p := ((prog w.n).runAlgorithm w.team).program) (w := w), i ∉ F :=
      fun i hi hiF => R.good i hiF hi
    obtain ⟨⟨i0, hi0, hw0⟩, -⟩ := firstGoodWake_spec h1
    obtain ⟨g, hgF', hmin⟩ := Set.exists_min_image {y | y ∉ F} (fun y => w.labels (Fin.cast h y))
      (Set.toFinite _) ⟨i0, hgF i0 hi0⟩
    obtain ⟨S, v, hS, hall, hbef⟩ := K.common_stop hgF' hmin
    refine ⟨S, ?_, ⟨v, fun t ht i hi => ?_⟩, fun i hi => ⟨(hall i (hgF i hi)).1, ?_⟩,
      fun t ht i hi _ => ?_⟩
    · have a1 : KnownRun.wakeRound e g ≤ firstGoodWake e + lenX w.n :=
        Nat.sInf_le (s := {t | g ∈ e.sched t})
          ((wakeStatement _ _ f w h e F K i0 (hgF i0 hi0) g hgF' _).1 hw0)
      have a2 : w.labels (Fin.cast h g) ≤
          (Finset.univ.filter fun i : Fin w.team => i.val < w.goodCount).sup w.labels :=
        (hmin i0 (hgF i0 hi0)).trans
          (Finset.le_sup (f := w.labels) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi0).2⟩))
      have a3 : horizon w.n (lenX w.n) (w.labels (Fin.cast h g)) ≤ time36 timeP w :=
        horizon_le_time ((Fin.cast h g).pos.trans_le hteam) a2
      have a4 : S ≤ firstGoodWake e + time36 timeP w := by omega
      exact_mod_cast a4
    · exact (K.stays (hgF i hi) ht (hall i (hgF i hi)).2.1).2.trans (hall i (hgF i hi)).2.2
    · exact (hall i (hgF i hi)).2.1
    · exact hbef t ht i (hgF i hi)
  have hreg : parts_weakK.RegBoundedOnW (axes_weakK f) w
      ((prog w.n).runAlgorithm w.team).program := registerStatement w.n w.team f w
  refine ⟨⟨?_, ⟨(fun h => by cases h), hreg⟩, (fun h => by cases h), (fun h => by cases h),
    fun h e h1 h2 h3 => ?_⟩, hstop⟩
  · exact hag.symm ▸ rfl
  · obtain ⟨S, -, hS⟩ := hstop h e h1 h2 h3
    exact ⟨S, holdsAt_weakU e S hS⟩

/-- [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), the time of the model. PROVED. -/
theorem dieudonne36_time : dieudonne36Time := dieudonne36Time_of_strict dieudonne36_strictTime

/-- [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), simultaneous stop without a time bound. PROVED. -/
theorem dieudonne36_strict : dieudonne36Strict := dieudonne36Strict_of_time dieudonne36_strictTime

/-- [Dieudonne2014Mischief], Theorem 3.6 (p. 1:10), gathering. PROVED. -/
theorem dieudonne36_holds : dieudonne36 := dieudonne36_of_strict dieudonne36_strict

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
