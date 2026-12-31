module

public import MobilityMatters.Survey.ObliviousExploration.SourceAsyncWitness
public import MobilityMatters.Survey.ObliviousExploration.RingEvenTeams
public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge

@[expose] public section

/-!
# Partial event-level round expansion adapter

These statements concern the actual serial `Execution.toAsync` word and do
not assume algorithm correctness or safety. In particular collisions are not
excluded. `StartsWithLook` holds even for arbitrary round schedules, but
the FSYNC expansion is ordered and allowed. A serial expansion is not a
simultaneous move batch.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRoundAsyncAdapter

open MobilityMatters.Common MobilityMatters.Common.Async
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Schedule

variable {n k : ℕ} {S : Type*} {d : Multiplicity}
variable {alg : Algorithm (obliviousRingSystem n k d) S}

/-- The actual expansion retains the initialized configuration. -/
theorem expansion_initial (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (pos : Fin k → ZMod n)
    (hi : e.conf 0 = initialConfiguration (obliviousRingSystem n k d) alg pos) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.c₀ = initialConfiguration (obliviousRingSystem n k d) alg pos := by
  exact hi

/-- Fairness is inherited from the original round schedule, not a source-task
correctness hypothesis. -/
theorem expansion_fair (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (hf : e.sched.Fair) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.Fair := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact e.toAsync_fair hf

/-- In every activated round the actual expansion contains this robot's Look
and subsequent Move in the same original frame. This is a constructive part of
`MoveUsesLookFrame`; it does not yet establish the intervening no-Look clause. -/
theorem expansion_look_move_same_frame (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t : ℕ) (i : Fin k)
    (hi : i ∈ e.sched t) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let l := roundStart (ι := Fin k) t + idx i
    let m := roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i
    l < m ∧ e.toAsync.ev l = .look i ∧ e.toAsync.ev m = .move i ∧
      e.toAsync.adv l = e.adv t ∧ e.toAsync.adv m = e.adv t := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hN : 0 < N (ι := Fin k) := by simp [N, hk]
  have hidx := idx_lt i
  have hactive : ent (idx i) ∈ e.sched t := by simpa [ent_idx] using hi
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · change expandEvent e.sched _ = _
    rw [expandEvent_round_look e.sched t (idx i) hidx,
      slotEvent_look e.sched t (idx i) hactive, ent_idx]
  · change expandEvent e.sched _ = _
    rw [expandEvent_round_move e.sched t (idx i) hidx,
      slotEvent_move e.sched t (idx i) hactive, ent_idx]
  · change e.adv ((roundStart (ι := Fin k) t + idx i) / roundLength (ι := Fin k)) = _
    rw [roundStart_div t (idx i) (by simp [roundLength]; omega)]
  · change e.adv ((roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i) / roundLength (ι := Fin k)) = _
    rw [show roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i =
      roundStart (ι := Fin k) t + (N (ι := Fin k) + N (ι := Fin k) + idx i) by omega,
      roundStart_div t _ (by simp [roundLength]; omega)]

/-- Every actual Move occurs in the moving robot's unique slot of an
activated round. The statement is an inversion of the expansion, not a
legality assumption. -/
theorem expansion_move_slot (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev s = .move i →
      i ∈ e.sched (s / roundLength (ι := Fin k)) ∧
      s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) +
        N (ι := Fin k) + N (ι := Fin k) + idx i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hm
  have hp := roundLength_pos (ι := Fin k)
  have hr : s % roundLength (ι := Fin k) < roundLength (ι := Fin k) := Nat.mod_lt _ hp
  have he : s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) +
      s % roundLength (ι := Fin k) := by
    simp only [roundStart]
    exact (Nat.div_add_mod s _).symm
  change expandEvent e.sched s = .move i at hm
  simp only [expandEvent] at hm
  split at hm
  · simp only [slotEvent] at hm
    split at hm <;> cases hm
  · split at hm
    · simp only [slotEvent] at hm
      split at hm <;> cases hm
    · simp only [slotEvent] at hm
      split at hm
      · simp only [Event.move.injEq] at hm
        have hj : s % roundLength (ι := Fin k) - 2 * N (ι := Fin k) < N (ι := Fin k) := by
          change s % roundLength (ι := Fin k) < 3 * N (ι := Fin k) at hr
          omega
        have hi := ent_inj hj (idx_lt i) (hm.trans (ent_idx i).symm)
        constructor
        · simpa [hm] using ‹ent (s % roundLength (ι := Fin k) - 2 * N (ι := Fin k)) ∈ e.sched (s / roundLength (ι := Fin k))›
        · omega
      · cases hm

/-- An actual Move has a same-round Look at the uniquely determined slot,
with the same frame. No claim about intervening Looks is made here. -/
theorem expansion_move_has_look (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev s = .move i →
      ∃ l, l < s ∧ e.toAsync.ev l = .look i ∧ e.toAsync.adv l = e.toAsync.adv s := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hm
  obtain ⟨ha, hs⟩ := expansion_move_slot hk e s i hm
  obtain ⟨hlt, hl, _, hf, hmframe⟩ :=
    expansion_look_move_same_frame hk e (s / roundLength (ι := Fin k)) i ha
  refine ⟨roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + idx i, ?_, hl, ?_⟩
  · exact hlt.trans_eq hs.symm
  · exact hf.trans (hmframe.symm.trans (congrArg e.toAsync.adv hs).symm)

/-- Every actual Look is the unique Look slot of an activated round. Inactive
slots are idle and therefore cannot satisfy the premise. -/
theorem expansion_look_slot (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev s = .look i →
      i ∈ e.sched (s / roundLength (ι := Fin k)) ∧
      s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + idx i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hl
  have he : s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) +
      s % roundLength (ι := Fin k) := by
    simp only [roundStart]
    exact (Nat.div_add_mod s _).symm
  change expandEvent e.sched s = .look i at hl
  simp only [expandEvent] at hl
  split at hl
  · simp only [slotEvent] at hl
    split at hl
    · simp only [Event.look.injEq] at hl
      have hj := ent_inj ‹s % roundLength (ι := Fin k) < N (ι := Fin k)›
        (idx_lt i) (hl.trans (ent_idx i).symm)
      constructor
      · simpa [hl] using ‹ent (s % roundLength (ι := Fin k)) ∈ e.sched (s / roundLength (ι := Fin k))›
      · omega
    · cases hl
  · split at hl <;> simp only [slotEvent] at hl <;> split at hl <;> cases hl

/-- The same-round Look is the last Look of the moving robot before its Move. -/
theorem expansion_move_last_look (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev s = .move i →
      ∃ l, SourceOperational.LastLookBefore e.toAsync.ev s i l ∧
        e.toAsync.adv s i = e.toAsync.adv l i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hm
  obtain ⟨ha, hs⟩ := expansion_move_slot hk e s i hm
  obtain ⟨hlt, hl, _, hf, hmframe⟩ :=
    expansion_look_move_same_frame hk e (s / roundLength (ι := Fin k)) i ha
  let l := roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + idx i
  have hls : l < s := hlt.trans_eq hs.symm
  have hldiv : l / roundLength (ι := Fin k) = s / roundLength (ι := Fin k) := by
    dsimp [l]
    apply roundStart_div
    have hi := idx_lt i
    simp only [roundLength]
    omega
  refine ⟨l, ⟨hls, hl, ?_⟩, ?_⟩
  · intro u hlu hus hu
    obtain ⟨_, hu'⟩ := expansion_look_slot hk e u i hu
    have hq1 : l / roundLength (ι := Fin k) ≤ u / roundLength (ι := Fin k) :=
      Nat.div_le_div_right (Nat.le_of_lt hlu)
    have hq2 : u / roundLength (ι := Fin k) ≤ s / roundLength (ι := Fin k) :=
      Nat.div_le_div_right (Nat.le_of_lt hus)
    have hq : u / roundLength (ι := Fin k) = s / roundLength (ι := Fin k) := by omega
    rw [hq] at hu'
    dsimp [l] at hlu
    omega
  · have hframe : e.toAsync.adv l = e.toAsync.adv s :=
      hf.trans (hmframe.symm.trans (congrArg e.toAsync.adv hs).symm)
    exact congrFun hframe.symm i

/-- Frame coherence for all actual Moves, independently of fairness or safety. -/
theorem expansion_move_uses_look_frame (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    SourceOperational.MoveUsesLookFrame e.toAsync := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact fun s i hm => expansion_move_last_look hk e s i hm

/-- Every Compute occupies its robot's unique slot in an activated round. -/
theorem expansion_compute_slot (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev s = .compute i →
      i ∈ e.sched (s / roundLength (ι := Fin k)) ∧
      s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) +
        N (ι := Fin k) + idx i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hc
  have he : s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) +
      s % roundLength (ι := Fin k) := by
    simp only [roundStart]
    exact (Nat.div_add_mod s _).symm
  change expandEvent e.sched s = .compute i at hc
  simp only [expandEvent] at hc
  split at hc
  · simp only [slotEvent] at hc
    split at hc <;> cases hc
  · split at hc
    · simp only [slotEvent] at hc
      split at hc
      · simp only [Event.compute.injEq] at hc
        have hj : s % roundLength (ι := Fin k) - N (ι := Fin k) < N (ι := Fin k) := by omega
        have hi := ent_inj hj (idx_lt i) (hc.trans (ent_idx i).symm)
        constructor
        · simpa [hc] using ‹ent (s % roundLength (ι := Fin k) - N (ι := Fin k)) ∈ e.sched (s / roundLength (ι := Fin k))›
        · omega
      · cases hc
    · simp only [slotEvent] at hc
      split at hc <;> cases hc

/-- The three exact positions of a robot's own events, in any schedule. -/
theorem expansion_own_event_slots (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    isEventOf (e.toAsync.ev s) i →
      i ∈ e.sched (s / roundLength (ι := Fin k)) ∧
      (s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + idx i ∨
       s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + N (ι := Fin k) + idx i ∨
       s = roundStart (ι := Fin k) (s / roundLength (ι := Fin k)) + N (ι := Fin k) + N (ι := Fin k) + idx i) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro ht
  cases hev : e.toAsync.ev s with
  | idle => simp [hev, isEventOf] at ht
  | look j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    subst j
    obtain ⟨ha, hs⟩ := expansion_look_slot hk e s i hev
    exact ⟨ha, Or.inl hs⟩
  | compute j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    subst j
    obtain ⟨ha, hs⟩ := expansion_compute_slot hk e s i hev
    exact ⟨ha, Or.inr (Or.inl hs)⟩
  | move j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    subst j
    obtain ⟨ha, hs⟩ := expansion_move_slot hk e s i hev
    exact ⟨ha, Or.inr (Or.inr hs)⟩

/-- The actual Compute in an activated round, including its exact index. -/
theorem expansion_compute_at_slot (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t : ℕ) (i : Fin k)
    (hi : i ∈ e.sched t) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    e.toAsync.ev (roundStart (ι := Fin k) t + N (ι := Fin k) + idx i) = .compute i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have ha : ent (idx i) ∈ e.sched t := by simpa [ent_idx] using hi
  change expandEvent e.sched _ = _
  rw [expandEvent_round_compute e.sched t (idx i) (idx_lt i),
    slotEvent_compute e.sched t (idx i) ha, ent_idx]

/-- Even with inactive rounds, no robot's first event can be Compute or Move. -/
theorem expansion_starts_with_look (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    SourceOperational.StartsWithLook e.toAsync.ev := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro t i ht hfirst
  cases hev : e.toAsync.ev t with
  | idle => simp [hev, isEventOf] at ht
  | look j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    simpa [this] using hev
  | compute j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    subst j
    obtain ⟨ha, hs⟩ := expansion_compute_slot hk e t i hev
    obtain ⟨_, hl, _, _, _⟩ := expansion_look_move_same_frame hk e (t / roundLength (ι := Fin k)) i ha
    have hN : 0 < N (ι := Fin k) := by simp [N, hk]
    have hlt : roundStart (ι := Fin k) (t / roundLength (ι := Fin k)) + idx i < t := by omega
    exact False.elim (hfirst _ hlt (by simp [hl, isEventOf]))
  | move j =>
    have : j = i := by simpa [hev, isEventOf] using ht
    subst j
    obtain ⟨l, hlt, hl, _⟩ := expansion_move_has_look hk e t i hev
    exact False.elim (hfirst l hlt (by simp [hl, isEventOf]))

/-- Between one round's Look slot and the following round's Look slot,
only this robot's three slots in the first round can be its own events. -/
theorem expansion_own_between (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    roundStart (ι := Fin k) t + idx i ≤ s →
    s < roundStart (ι := Fin k) (t+1) + idx i →
    isEventOf (e.toAsync.ev s) i →
    s = roundStart (ι := Fin k) t + idx i ∨
    s = roundStart (ι := Fin k) t + N (ι := Fin k) + idx i ∨
    s = roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hlo hhi hs
  have hidx := idx_lt i
  have hdiv (r : ℕ) : (roundStart (ι := Fin k) r + idx i) /
      roundLength (ι := Fin k) = r := by
    apply roundStart_div
    simp only [roundLength]
    omega
  have hqlo : t ≤ s / roundLength (ι := Fin k) := by
    rw [← hdiv t]
    exact Nat.div_le_div_right hlo
  have hqhi : s / roundLength (ι := Fin k) ≤ t+1 := by
    rw [← hdiv (t+1)]
    exact Nat.div_le_div_right (Nat.le_of_lt hhi)
  obtain ⟨_, hslots⟩ := expansion_own_event_slots hk e s i hs
  have hsucc : roundStart (ι := Fin k) (t+1) =
      roundStart (ι := Fin k) t + 3 * N (ι := Fin k) := by
    simp [roundStart, roundLength, Nat.mul_succ, Nat.add_comm]
  have hq : s / roundLength (ι := Fin k) = t := by
    rcases hslots with h | h | h <;> by_cases h' : s / roundLength (ι := Fin k) = t
    all_goals try exact h'
    all_goals have h'' : s / roundLength (ι := Fin k) = t+1 := by omega
    all_goals rw [h''] at h
    all_goals omega
  simpa [hq] using hslots

/-- A Look's next own event is its same-round Compute. -/
theorem expansion_next_look (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t : ℕ) (i : Fin k)
    (hi : i ∈ e.sched t) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    nextEventOf e.toAsync.ev (roundStart (ι := Fin k) t + idx i) i =
      some (roundStart (ι := Fin k) t + N (ι := Fin k) + idx i, .compute i) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hN : 0 < N (ι := Fin k) := by simp [N, hk]
  have hc := expansion_compute_at_slot hk e t i hi
  have hsucc : roundStart (ι := Fin k) (t+1) =
      roundStart (ι := Fin k) t + 3 * N (ι := Fin k) := by
    simp [roundStart, roundLength, Nat.mul_succ, Nat.add_comm]
  apply Eq.trans (SourceAsyncWitness.nextEventOf_of_least e.toAsync.ev
    (roundStart (ι := Fin k) t + idx i)
    (roundStart (ι := Fin k) t + N (ι := Fin k) + idx i) i (by omega)
    (by simp [hc, isEventOf]) ?_)
  · rw [hc]
  · intro s hs he
    by_contra hn
    have hb := expansion_own_between hk e t s i (by omega) (by omega) he
    omega

/-- A Compute's next own event is its same-round Move. -/
theorem expansion_next_compute (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t : ℕ) (i : Fin k)
    (hi : i ∈ e.sched t) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    nextEventOf e.toAsync.ev (roundStart (ι := Fin k) t + N (ι := Fin k) + idx i) i =
      some (roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i, .move i) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hN : 0 < N (ι := Fin k) := by simp [N, hk]
  obtain ⟨_, _, hm, _, _⟩ := expansion_look_move_same_frame hk e t i hi
  have hsucc : roundStart (ι := Fin k) (t+1) =
      roundStart (ι := Fin k) t + 3 * N (ι := Fin k) := by
    simp [roundStart, roundLength, Nat.mul_succ, Nat.add_comm]
  apply Eq.trans (SourceAsyncWitness.nextEventOf_of_least e.toAsync.ev
    (roundStart (ι := Fin k) t + N (ι := Fin k) + idx i)
    (roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i) i (by omega)
    (by simp [hm, isEventOf]) ?_)
  · rw [hm]
  · intro s hs he
    by_contra hn
    have hb := expansion_own_between hk e t s i (by omega) (by omega) he
    omega

/-- Under FSYNC a Move's next own event is the next round's Look. -/
theorem expansion_next_move (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (hf : IsFSync e.sched)
    (t : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    nextEventOf e.toAsync.ev (roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i) i =
      some (roundStart (ι := Fin k) (t+1) + idx i, .look i) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hN : 0 < N (ι := Fin k) := by simp [N, hk]
  have hi : i ∈ e.sched (t+1) := by rw [hf (t+1)]; trivial
  obtain ⟨_, hl, _, _, _⟩ := expansion_look_move_same_frame hk e (t+1) i hi
  have hsucc : roundStart (ι := Fin k) (t+1) =
      roundStart (ι := Fin k) t + 3 * N (ι := Fin k) := by
    simp [roundStart, roundLength, Nat.mul_succ, Nat.add_comm]
  apply Eq.trans (SourceAsyncWitness.nextEventOf_of_least e.toAsync.ev
    (roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i)
    (roundStart (ι := Fin k) (t+1) + idx i) i (by omega)
    (by simp [hl, isEventOf]) ?_)
  · rw [hl]
  · intro s hs he
    by_contra hn
    have hb := expansion_own_between hk e t s i (by omega) (by omega) he
    omega

/-- The actual FSYNC expansion has the shared engine's event ordering. -/
theorem expansion_ordered (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (hf : IsFSync e.sched) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    Ordered e.toAsync.ev := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s i hs
    obtain ⟨hi, he⟩ := expansion_look_slot hk e s i hs
    right
    rw [he, expansion_next_look hk e _ i hi]
    rfl
  · intro s i hs
    obtain ⟨hi, he⟩ := expansion_compute_slot hk e s i hs
    right
    rw [he, expansion_next_compute hk e _ i hi]
    rfl
  · intro s i hs
    obtain ⟨_, he⟩ := expansion_move_slot hk e s i hs
    right
    rw [he, expansion_next_move hk e hf _ i]
    rfl

/-- All event-environment conditions hold for the actual FSYNC expansion;
this asserts neither safety nor equality to a simultaneous round trace. -/
theorem expansion_allowed (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (hf : IsFSync e.sched) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    SourceOperational.AllowedAsync e.toAsync := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨expansion_ordered hk e hf, expansion_starts_with_look hk e,
    expansion_fair hk e hf.isSSync.2, expansion_move_uses_look_frame hk e⟩

/-- A single event preserves a robot's node unless it is that robot's Move.
Compute may change its memory or light, but not its node. -/
theorem run_node_stutter (a : (obliviousRingSystem n k d).Adv)
    (s : AState (obliviousRingSystem n k d) S) (v : Event (Fin k)) (i : Fin k)
    (h : v ≠ .move i) :
    (((s.run alg a v).conf i).1.1) = (s.conf i).1.1 := by
  classical
  cases v with
  | idle => rfl
  | look j => rfl
  | compute j =>
    simp only [AState.run]
    split
    · rfl
    · by_cases hj : j = i
      · subst j; simp [Function.update]
      · simp [Function.update, hj, Ne.symm hj]
  | move j =>
    have hj : j ≠ i := by intro he; subst j; exact h rfl
    simp only [AState.run]
    split <;> simp [Function.update, hj, Ne.symm hj]

/-- An interval with no Move of this robot preserves its node, even if other
robots move and collisions occur. -/
theorem async_node_stutter (x : AsyncExecution (obliviousRingSystem n k d) alg)
    (a b : ℕ) (i : Fin k) (hab : a ≤ b)
    (h : ∀ u, a ≤ u → u < b → x.ev u ≠ .move i) :
    ((x.state b).conf i).1.1 = ((x.state a).conf i).1.1 := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hs := run_node_stutter (alg := alg) (x.adv b) (x.state b) (x.ev b) i
      (h b hab (by omega))
    change ((x.state b).run alg (x.adv b) (x.ev b)).conf i |>.1.1 = _
    rw [hs]
    exact ih (fun u hu hv => h u hu (by omega))

/-- Every event-state within a round gives each robot either its round-start
or round-end node. This is per robot, not equality to a simultaneous batch. -/
theorem expansion_node_between_rounds (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) (t s : ℕ) (i : Fin k) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    roundStart (ι := Fin k) t ≤ s → s ≤ roundStart (ι := Fin k) (t+1) →
    ((e.toAsync.state s).conf i).1.1 = (e.conf t i).1.1 ∨
    ((e.toAsync.state s).conf i).1.1 = (e.conf (t+1) i).1.1 := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro hlo hhi
  have hstart : (e.toAsync.state (roundStart (ι := Fin k) t)).conf = e.conf t := by
    cases t with
    | zero => rfl
    | succ t => exact e.toAsync_conf t
  have hend := e.toAsync_conf t
  have hdiv (u : ℕ) (hu : roundStart (ι := Fin k) t ≤ u)
      (hv : u < roundStart (ι := Fin k) (t+1)) :
      u / roundLength (ι := Fin k) = t := by
    have hzero : 0 < roundLength (ι := Fin k) := roundLength_pos
    have hdecomp : u = roundStart (ι := Fin k) (u / roundLength (ι := Fin k)) +
        u % roundLength (ι := Fin k) := by
      simp only [roundStart]
      exact (Nat.div_add_mod u _).symm
    have hlow : t ≤ u / roundLength (ι := Fin k) := by
      have hh : roundStart (ι := Fin k) t / roundLength (ι := Fin k) ≤
          u / roundLength (ι := Fin k) := Nat.div_le_div_right hu
      have hd := roundStart_div (ι := Fin k) t 0 (by omega)
      simp only [Nat.add_zero] at hd
      rwa [hd] at hh
    have hhigh : u / roundLength (ι := Fin k) ≤ t+1 := by
      have hh : u / roundLength (ι := Fin k) ≤
          roundStart (ι := Fin k) (t+1) / roundLength (ι := Fin k) :=
        Nat.div_le_div_right (Nat.le_of_lt hv)
      have hd := roundStart_div (ι := Fin k) (t+1) 0 (by omega)
      simp only [Nat.add_zero] at hd
      rwa [hd] at hh
    have hsucc : roundStart (ι := Fin k) (t+1) =
        roundStart (ι := Fin k) t + roundLength (ι := Fin k) := by
      simp [roundStart, Nat.mul_succ, Nat.add_comm]
    by_contra hn
    have heq : u / roundLength (ι := Fin k) = t+1 := by omega
    rw [heq] at hdecomp
    omega
  let m := roundStart (ι := Fin k) t + N (ι := Fin k) + N (ι := Fin k) + idx i
  by_cases hs : s ≤ m
  · left
    have hh := async_node_stutter e.toAsync (roundStart (ι := Fin k) t) s i hlo
      (by
        intro u hu hv hm
        obtain ⟨_, hslot⟩ := expansion_move_slot hk e u i hm
        rw [hdiv u hu (by omega)] at hslot
        dsimp [m] at hs
        omega)
    rw [hstart] at hh
    exact hh
  · right
    have hh := async_node_stutter e.toAsync s (roundStart (ι := Fin k) (t+1)) i hhi
      (by
        intro u hu hv hm
        obtain ⟨_, hslot⟩ := expansion_move_slot hk e u i hm
        rw [hdiv u (by omega) hv] at hslot
        dsimp [m] at hs
        omega)
    rw [hend] at hh
    exact hh.symm

/-- Recurrence in the actual serial expansion implies recurrence at round
boundaries, robot by robot. The event visit is not itself claimed to be a
boundary visit: its node is instead one of the two adjacent boundary nodes. -/
theorem expansion_recurrence_to_round (hk : 0 < k)
    (e : Execution (obliviousRingSystem n k d) alg) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (∀ i v T, ∃ s, T ≤ s ∧ ((e.toAsync.state s).conf i).1.1 = v) →
    ∀ i v T, ∃ t, T ≤ t ∧ (e.conf t i).1.1 = v := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro h i v T
  obtain ⟨s, hs, hv⟩ := h i v (roundStart (ι := Fin k) T)
  let t := s / roundLength (ι := Fin k)
  have hp : 0 < roundLength (ι := Fin k) := roundLength_pos
  have hd : s = roundStart (ι := Fin k) t + s % roundLength (ι := Fin k) := by
    simp only [roundStart, t]
    exact (Nat.div_add_mod s _).symm
  have hm := Nat.mod_lt s hp
  have hnext : roundStart (ι := Fin k) (t+1) =
      roundStart (ι := Fin k) t + roundLength (ι := Fin k) := by
    simp only [roundStart, Nat.mul_add, Nat.mul_one]
  have ht : T ≤ t := by
    have hh : roundStart (ι := Fin k) T / roundLength (ι := Fin k) ≤
        s / roundLength (ι := Fin k) := Nat.div_le_div_right hs
    have hzero := roundStart_div (ι := Fin k) T 0 (by omega)
    simp only [Nat.add_zero] at hzero
    rw [hzero] at hh
    exact hh
  have hb := expansion_node_between_rounds hk e t s i (by omega) (by omega)
  rcases hb with hstart | hend
  · exact ⟨t, ht, hstart.symm.trans hv⟩
  · exact ⟨t+1, by omega, hend.symm.trans hv⟩

/-- The fixed-parameter periodic obstruction supplies a safe round execution
whose serial expansion is initialized and allowed. Only recurrence is
transferred; serial safety and simultaneous-batch coverage are not assumed. -/
theorem source_periodic_impossible_async {S : Type}
    (h : ExclusiveContracts.PeriodicParameters n k)
    (a : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual a := by
  letI : Nonempty (Fin k) := ⟨⟨0, h.positive⟩⟩
  obtain ⟨pos, hpos, e, hi, hf, hsafe, hfail⟩ :=
    PeriodicBridge.source_periodic_exclusive_obstruction n k h S a
  intro ht
  have hg := ht pos hpos e.toAsync (expansion_initial h.positive e pos hi)
    (expansion_allowed h.positive e hf)
  apply hfail
  exact ⟨expansion_recurrence_to_round h.positive e hg.1, hsafe⟩

/-- An event-level visit to the axis forces a node collision at a round
boundary. This uses only per-robot node interpolation, not equality of traces. -/
theorem even_expansion_axis_collision {r : ℕ} (hr : 0 < r)
    (a : Algorithm (obliviousRingSystem n (r * 2) .strong) S)
    (s : ℕ) (i : Fin (r * 2)) :
    letI : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
    (((RingEvenTeams.execution a).toAsync.state s).conf i).1.1 = (0 : ZMod n) →
    ∃ u, (((RingEvenTeams.execution a).toAsync.state u).conf (RingEvenTeams.twin r i)).1.1 =
      (((RingEvenTeams.execution a).toAsync.state u).conf i).1.1 := by
  letI : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
  intro hz
  let e := RingEvenTeams.execution a
  let t := s / roundLength (ι := Fin (r * 2))
  have hp : 0 < roundLength (ι := Fin (r * 2)) := roundLength_pos
  have hd : s = roundStart (ι := Fin (r * 2)) t + s % roundLength (ι := Fin (r * 2)) := by
    simp only [roundStart, t]
    exact (Nat.div_add_mod s _).symm
  have hm := Nat.mod_lt s hp
  have hs : roundStart (ι := Fin (r * 2)) (t+1) =
      roundStart (ι := Fin (r * 2)) t + roundLength (ι := Fin (r * 2)) := by
    simp only [roundStart, Nat.mul_add, Nat.mul_one]
  have hb := expansion_node_between_rounds (by omega : 0 < r * 2) e t s i
    (by omega) (by omega)
  have ht : ∃ q, (e.conf q i).1.1 = (0 : ZMod n) := by
    rcases hb with h | h
    · exact ⟨t, h.symm.trans hz⟩
    · exact ⟨t+1, h.symm.trans hz⟩
  obtain ⟨q, hq⟩ := ht
  have hc := RingEvenTeams.axis_collision a q i hq
  have hboundary : (e.toAsync.state (roundStart (ι := Fin (r * 2)) q)).conf = e.conf q := by
    cases q with
    | zero => rfl
    | succ q => exact e.toAsync_conf q
  refine ⟨roundStart (ι := Fin (r * 2)) q, ?_⟩
  rw [hboundary]
  exact hc

/-- The actual initialized serial expansion fails the event-level goal. -/
theorem even_expansion_not_goal {r : ℕ} (hr : 0 < r)
    (a : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    letI : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
    ¬ SourceOperational.Goal .exclusivePerpetual (RingEvenTeams.execution a).toAsync.conf := by
  letI : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
  intro hg
  let i : Fin (r * 2) := ⟨0, by omega⟩
  obtain ⟨s, _, hz⟩ := hg.1 i (0 : ZMod n) 0
  obtain ⟨u, hc⟩ := even_expansion_axis_collision hr a s i hz
  exact RingEvenTeams.twin_ne i (hg.2.1 u hc)

/-- Impossibility for the fixed positive even team, with a tower-free start
and an allowed actual event execution. -/
theorem source_even_impossible_async {r : ℕ} (_hn : 3 ≤ n) (hr : 0 < r)
    (hsize : r * 2 < n)
    (a : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual a := by
  letI : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
  intro h
  apply even_expansion_not_goal hr a
  exact h (RingEvenTeams.pairedPositions (RingEvenTeams.initialBases r))
    (RingEvenTeams.initialPositions_injective hsize) (RingEvenTeams.execution a).toAsync
    (expansion_initial (by omega) _ _ (RingEvenTeams.execution_initial a))
    (expansion_allowed (by omega) _ (RingEvenTeams.execution_fsync a))

theorem source_even_team_impossible_async {k : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (heven : Even k) (hsize : k < n)
    (a : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual a := by
  obtain ⟨r, hr⟩ := heven
  have hkr : k = r * 2 := by omega
  clear hr
  subst k
  exact source_even_impossible_async hn (by omega) hsize a

#print axioms expansion_recurrence_to_round
#print axioms source_periodic_impossible_async
#print axioms even_expansion_axis_collision
#print axioms even_expansion_not_goal
#print axioms source_even_impossible_async
#print axioms source_even_team_impossible_async
#print axioms expansion_node_between_rounds
#print axioms run_node_stutter
#print axioms async_node_stutter
#print axioms expansion_own_between
#print axioms expansion_next_look
#print axioms expansion_next_compute
#print axioms expansion_next_move
#print axioms expansion_ordered
#print axioms expansion_allowed
#print axioms expansion_compute_slot
#print axioms expansion_own_event_slots
#print axioms expansion_compute_at_slot
#print axioms expansion_starts_with_look
#print axioms expansion_look_slot
#print axioms expansion_move_last_look
#print axioms expansion_move_uses_look_frame
#print axioms expansion_move_has_look
#print axioms expansion_move_slot
#print axioms expansion_initial
#print axioms expansion_fair
#print axioms expansion_look_move_same_frame

end MobilityMatters.Survey.ObliviousExploration.RingRoundAsyncAdapter
