module

public import MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
public import MobilityMatters.Survey.ObliviousExploration.SourceAsyncWitness
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeSource

@[expose] public section

/-!
# Serial events as singleton batches

This is a one-way task adapter, not a simultaneous-coverage result. Phase alignment follows from the actual first-event and successor
contracts, without assuming a source goal. The moving robot's saved Look frame is matched to its actual event frame,
without requiring equality of all robots' frames. Singleton Look, Compute,
Move and idle core equalities combine into a one-step equality for allowed
serial executions. An induction matches the entire core at every event time,
and actual Move fairness transfers at the same index. The whole source goal transfers along equality of configurations at every event time.
-/

namespace MobilityMatters.Survey.ObliviousExploration.SerialBatchAdapter

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open RingAsyncBatches

/-- Exactly the actor of a non-idle event is active. -/
def active {k : ℕ} : Async.Event (Fin k) → Set (Fin k)
  | .idle => ∅
  | .look i => {i}
  | .compute i => {i}
  | .move i => {i}

@[simp] theorem mem_active {k : ℕ} (e : Async.Event (Fin k)) (i : Fin k) :
    i ∈ active e ↔ Async.isEventOf e i := by
  cases e <;> simp [active, Async.isEventOf, eq_comm]

/-- A finite past either has no own event or has a last one. -/
theorem previous_own_event {k : ℕ} (ev : ℕ → Async.Event (Fin k))
    (t : ℕ) (i : Fin k) :
    (∀ s < t, ¬ Async.isEventOf (ev s) i) ∨
    ∃ p, p < t ∧ Async.isEventOf (ev p) i ∧
      ∀ u, p < u → u < t → ¬ Async.isEventOf (ev u) i := by
  classical
  induction t with
  | zero => exact Or.inl (by intro s hs; omega)
  | succ t ih =>
    by_cases h : Async.isEventOf (ev t) i
    · exact Or.inr ⟨t, by omega, h, by intro u hu hut; omega⟩
    · rcases ih with hn | ⟨p, hp, he, hl⟩
      · left
        intro s hs
        by_cases hs' : s = t
        · simpa [hs'] using h
        · exact hn s (by omega)
      · right
        refine ⟨p, by omega, he, ?_⟩
        intro u hpu hut
        by_cases hu : u = t
        · simpa [hu] using h
        · exact hl u hpu (by omega)

/-- Consecutive own events follow the actual `Ordered` contract. -/
theorem ordered_successor {k : ℕ} (ev : ℕ → Async.Event (Fin k))
    (hord : Async.Ordered ev) (p t : ℕ) (i : Fin k)
    (hp : p < t) (ht : Async.isEventOf (ev t) i)
    (hn : ∀ u, p < u → u < t → ¬ Async.isEventOf (ev u) i)
    (he : Async.isEventOf (ev p) i) :
    (ev p = .look i ∧ ev t = .compute i) ∨
    (ev p = .compute i ∧ ev t = .move i) ∨
    (ev p = .move i ∧ ev t = .look i) := by
  have hnext : Async.nextEventOf ev p i = some (t, ev t) :=
    SourceAsyncWitness.nextEventOf_of_least ev p t i hp ht (by
      intro s hps hs
      by_contra hst
      exact hn s hps (by omega) hs)
  cases h : ev p with
  | idle => simp [h, Async.isEventOf] at he
  | look j =>
    have : j = i := by simpa [h, Async.isEventOf] using he
    subst j
    have hh := hord.1 p i h
    rw [hnext] at hh
    simp at hh
    exact Or.inl ⟨rfl, hh⟩
  | compute j =>
    have : j = i := by simpa [h, Async.isEventOf] using he
    subst j
    have hh := hord.2.1 p i h
    rw [hnext] at hh
    simp at hh
    exact Or.inr (Or.inl ⟨rfl, hh⟩)
  | move j =>
    have : j = i := by simpa [h, Async.isEventOf] using he
    subst j
    have hh := hord.2.2 p i h
    rw [hnext] at hh
    simp at hh
    exact Or.inr (Or.inr ⟨rfl, hh⟩)

/-- With no own event on an interval, the batch phase cannot change. -/
theorem phase_constant {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (ev : ℕ → Async.Event (Fin k)) (frames : ℕ → Fin k → Bool)
    (i : Fin k) (t : ℕ) : ∀ p, p ≤ t →
      (∀ u, p ≤ u → u < t → ¬ Async.isEventOf (ev u) i) →
      (trace alg cfg (fun u => active (ev u)) frames t).phase i =
        (trace alg cfg (fun u => active (ev u)) frames p).phase i := by
  induction t with
  | zero =>
    intro p hp _
    have hz : p = 0 := by omega
    subst p
    rfl
  | succ t ih =>
    intro p hp hn
    by_cases h : p = t + 1
    · subst p; rfl
    · have hpt : p ≤ t := by omega
      have hi : i ∉ active (ev t) := by
        rw [mem_active]; exact hn t hpt (by omega)
      rw [show trace alg cfg (fun u => active (ev u)) frames (t+1) =
        step alg (active (ev t)) (frames t)
          (trace alg cfg (fun u => active (ev u)) frames t) from rfl]
      rw [phase_step]
      simp only [hi, ite_false]
      exact ih p hpt (by intro u hu hut; exact hn u hu (by omega))

/-- Every actual own event meets the phase selected by the singleton trace. -/
theorem phase_alignment {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (ev : ℕ → Async.Event (Fin k)) (frames : ℕ → Fin k → Bool)
    (hord : Async.Ordered ev) (hstart : SourceOperational.StartsWithLook ev) :
    ∀ t i, Async.isEventOf (ev t) i →
      ((trace alg cfg (fun u => active (ev u)) frames t).phase i).event i = ev t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro i ht
    rcases previous_own_event ev t i with hn | ⟨p, hp, he, hnone⟩
    · have hfirst := hstart t i ht hn
      have hc := phase_constant alg cfg ev frames i t 0 (by omega)
        (by intro u _ hu; exact hn u hu)
      simp only [trace, ready] at hc
      rw [hc, hfirst]
      rfl
    · have hprev := ih p hp i he
      have horder := ordered_successor ev hord p t i hp ht hnone he
      have hc := phase_constant alg cfg ev frames i t (p+1) (by omega)
        (by intro u hu hut; exact hnone u (by omega) hut)
      rw [hc]
      change ((step alg (active (ev p)) (frames p)
        (trace alg cfg (fun u => active (ev u)) frames p)).phase i).event i = ev t
      rw [phase_step]
      have hi : i ∈ active (ev p) := (mem_active _ _).2 he
      simp only [hi, ite_true]
      rcases horder with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [ha] at hprev <;> rw [hb] <;>
        cases hp' : (trace alg cfg (fun u => active (ev u)) frames p).phase i <;>
        simp_all [Phase.event, Phase.next]

/-- The invariant applies directly to every allowed source execution. -/
theorem allowed_phase_alignment {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (t : ℕ) (i : Fin k)
    (hi : Async.isEventOf (e.ev t) i) :
    ((trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i).event i = e.ev t :=
  phase_alignment alg e.c₀ e.ev e.adv he.1 he.2.1 t i hi

/-- A singleton Look saves only the selected robot's current frame. -/
theorem look_saves_frame {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i j : Fin k)
    (hp : s.phase i = .look) :
    (step alg (active (.look i)) frames s).lookFrame j =
      if j = i then frames i else s.lookFrame j := by
  by_cases h : j = i
  · subst j; simp [RingAsyncBatches.step, active, hp]
  · simp [RingAsyncBatches.step, active, h]

/-- Other robots' frame slots survive every serial event. -/
theorem other_frame_unchanged {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (e : Async.Event (Fin k))
    (j : Fin k) (hj : ¬ Async.isEventOf e j) :
    (step alg (active e) frames s).lookFrame j = s.lookFrame j := by
  have hn : j ∉ active e := by simpa [mem_active] using hj
  simp [RingAsyncBatches.step, hn]

/-- A non-Look event cannot overwrite this robot's saved frame. -/
theorem frame_step_without_look {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (ev : ℕ → Async.Event (Fin k)) (frames : ℕ → Fin k → Bool)
    (hord : Async.Ordered ev) (hstart : SourceOperational.StartsWithLook ev)
    (t : ℕ) (i : Fin k) (hn : ev t ≠ .look i) :
    (trace alg cfg (fun u => active (ev u)) frames (t+1)).lookFrame i =
      (trace alg cfg (fun u => active (ev u)) frames t).lookFrame i := by
  by_cases hi : Async.isEventOf (ev t) i
  · have ha := phase_alignment alg cfg ev frames hord hstart t i hi
    have hp : (trace alg cfg (fun u => active (ev u)) frames t).phase i ≠ .look := by
      intro h
      rw [h] at ha
      exact hn ha.symm
    change (step alg (active (ev t)) (frames t)
      (trace alg cfg (fun u => active (ev u)) frames t)).lookFrame i = _
    simp [RingAsyncBatches.step, hp]
  · exact other_frame_unchanged alg (frames t)
      (trace alg cfg (fun u => active (ev u)) frames t) (ev t) i hi

/-- The saved frame remains constant on any interval with no own Look. -/
theorem frame_constant_without_look {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (ev : ℕ → Async.Event (Fin k)) (frames : ℕ → Fin k → Bool)
    (hord : Async.Ordered ev) (hstart : SourceOperational.StartsWithLook ev)
    (i : Fin k) (t : ℕ) : ∀ p, p ≤ t →
      (∀ u, p ≤ u → u < t → ev u ≠ .look i) →
      (trace alg cfg (fun u => active (ev u)) frames t).lookFrame i =
        (trace alg cfg (fun u => active (ev u)) frames p).lookFrame i := by
  induction t with
  | zero =>
    intro p hp _
    have : p = 0 := by omega
    subst p; rfl
  | succ t ih =>
    intro p hp hn
    by_cases h : p = t + 1
    · subst p; rfl
    · have hpt : p ≤ t := by omega
      rw [frame_step_without_look alg cfg ev frames hord hstart t i (hn t hpt (by omega))]
      exact ih p hpt (by intro u hu hut; exact hn u hu (by omega))

/-- At any time after a last own Look, the saved component is its frame. -/
theorem saved_frame_last_look {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (ev : ℕ → Async.Event (Fin k)) (frames : ℕ → Fin k → Bool)
    (hord : Async.Ordered ev) (hstart : SourceOperational.StartsWithLook ev)
    (t l : ℕ) (i : Fin k) (hl : SourceOperational.LastLookBefore ev t i l) :
    (trace alg cfg (fun u => active (ev u)) frames t).lookFrame i = frames l i := by
  obtain ⟨hlt, he, hn⟩ := hl
  have hi : Async.isEventOf (ev l) i := by simp [he, Async.isEventOf]
  have ha := phase_alignment alg cfg ev frames hord hstart l i hi
  rw [he] at ha
  have hp : (trace alg cfg (fun u => active (ev u)) frames l).phase i = .look := by
    cases h : (trace alg cfg (fun u => active (ev u)) frames l).phase i <;>
      simp_all [Phase.event]
  rw [frame_constant_without_look alg cfg ev frames hord hstart i t (l+1)
    (by omega) (by intro u hu hut; exact hn u (by omega) hut)]
  change (step alg (active (ev l)) (frames l)
    (trace alg cfg (fun u => active (ev u)) frames l)).lookFrame i = _
  rw [he, look_saves_frame alg (frames l) _ i i hp]
  simp

/-- For every actual Move, only its actor's frame component is equated. -/
theorem allowed_move_saved_frame {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (t : ℕ) (i : Fin k)
    (hm : e.ev t = .move i) :
    (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).lookFrame i = e.adv t i := by
  obtain ⟨l, hl, hf⟩ := SourceOperational.allowedAsync_move_frame he t i hm
  exact (saved_frame_last_look alg e.c₀ e.ev e.adv he.1 he.2.1 t l i hl).trans hf.symm

/-- A ring move reads the frame only at its actor, even if all other
frame components differ. -/
theorem move_eq_of_actor_frame {n k : ℕ} {d : Multiplicity}
    (a b : Fin k → Bool) (cf : Fin k → ZMod n × Unit) (i : Fin k)
    (action : RingStep) (h : a i = b i) :
    (obliviousRingSystem n k d).move a cf i action =
      (obliviousRingSystem n k d).move b cf i action := by
  cases action <;> simp only [obliviousRingSystem, h]

/-- The selected robot's four core fields come from its actor update. -/
theorem singleton_move_actor_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k) :
    (step alg (active (.move i)) frames s).core.conf i = (actorUpdate alg frames s i).conf i ∧
    (step alg (active (.move i)) frames s).core.snap i = (actorUpdate alg frames s i).snap i ∧
    (step alg (active (.move i)) frames s).core.act i = (actorUpdate alg frames s i).act i ∧
    (step alg (active (.move i)) frames s).core.seen i = (actorUpdate alg frames s i).seen i := by
  simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, ite_true, and_self]

/-- Every nonactor's core fields are unchanged by a singleton Move batch. -/
theorem singleton_move_nonactor_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i j : Fin k) (h : j ≠ i) :
    (step alg (active (.move i)) frames s).core.conf j = s.core.conf j ∧
    (step alg (active (.move i)) frames s).core.snap j = s.core.snap j ∧
    (step alg (active (.move i)) frames s).core.act j = s.core.act j ∧
    (step alg (active (.move i)) frames s).core.seen j = s.core.seen j := by
  simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, h, ite_false, and_self]

/-- An actor with no pending action leaves its entire core unchanged. -/
theorem move_actor_no_action {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .move) (ha : s.core.act i = none) :
    actorUpdate alg frames s i = s.core := by
  cases hs : s.core.seen i <;>
    simp only [actorUpdate, hp, Phase.event, Async.AState.run, ha, hs]

/-- An actor with no saved Look configuration leaves its entire core unchanged. -/
theorem move_actor_no_seen {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .move) (hs : s.core.seen i = none) :
    actorUpdate alg frames s i = s.core := by
  cases ha : s.core.act i <;>
    simp only [actorUpdate, hp, Phase.event, Async.AState.run, ha, hs]

/-- With both cached values present, a singleton Move agrees with the
serial engine, using equality only of the actor's frame component. -/
theorem singleton_move_present {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .move) (hf : s.lookFrame i = frames i)
    (a : RingStep) (cf : Fin k → ZMod n × Unit)
    (ha : s.core.act i = some a) (hs : s.core.seen i = some cf) :
    (step alg (active (.move i)) frames s).core =
      s.core.run alg frames (.move i) := by
  classical
  have hm := move_eq_of_actor_frame (d := d) s.lookFrame frames cf i a hf
  have hu : actorUpdate alg frames s i = s.core.run alg frames (.move i) := by
    simp only [actorUpdate, hp, Phase.event, Async.AState.run, ha, hs]
    simp only [↓reduceIte, hm]
  have he := singleton_move_actor_core alg frames s i
  apply (show ∀ x y : Async.AState (obliviousRingSystem n k d) S,
      x.conf = y.conf → x.snap = y.snap → x.act = y.act → x.seen = y.seen → x = y from by
    intro ⟨xc, xs, xa, xv⟩ ⟨yc, ys, ya, yv⟩ hc hs ha hv
    cases hc; cases hs; cases ha; cases hv; rfl)
  · funext j
    by_cases h : j = i
    · subst j; rw [he.1, hu]
    · rw [(singleton_move_nonactor_core alg frames s i j h).1]
      simp only [Async.AState.run, ha, hs, Function.update, h, Ne, eq_comm, ↓reduceDIte]
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.1, hu]
    · rw [(singleton_move_nonactor_core alg frames s i j h).2.1]
      simp only [Async.AState.run, ha, hs]
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.2.1, hu]
    · rw [(singleton_move_nonactor_core alg frames s i j h).2.2.1]
      simp only [Async.AState.run, ha, hs, Function.update, h, Ne, eq_comm, ↓reduceDIte]
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.2.2, hu]
    · rw [(singleton_move_nonactor_core alg frames s i j h).2.2.2]
      simp only [Async.AState.run, ha, hs]

/-- If the actor update is unchanged, the entire singleton Move core is unchanged. -/
theorem singleton_move_unchanged {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hu : actorUpdate alg frames s i = s.core) :
    (step alg (active (.move i)) frames s).core = s.core := by
  classical
  have he := singleton_move_actor_core alg frames s i
  apply (show ∀ x y : Async.AState (obliviousRingSystem n k d) S,
      x.conf = y.conf → x.snap = y.snap → x.act = y.act → x.seen = y.seen → x = y from by
    intro ⟨xc, xs, xa, xv⟩ ⟨yc, ys, ya, yv⟩ hc hs ha hv
    cases hc; cases hs; cases ha; cases hv; rfl)
  · funext j
    by_cases h : j = i
    · subst j; rw [he.1, hu]
    · exact (singleton_move_nonactor_core alg frames s i j h).1
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.1, hu]
    · exact (singleton_move_nonactor_core alg frames s i j h).2.1
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.2.1, hu]
    · exact (singleton_move_nonactor_core alg frames s i j h).2.2.1
  · funext j
    by_cases h : j = i
    · subst j; rw [he.2.2.2, hu]
    · exact (singleton_move_nonactor_core alg frames s i j h).2.2.2

/-- All cache cases of a singleton Move agree with the serial engine. -/
theorem singleton_move_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .move) (hf : s.lookFrame i = frames i) :
    (step alg (active (.move i)) frames s).core =
      s.core.run alg frames (.move i) := by
  cases ha : s.core.act i with
  | none =>
    rw [singleton_move_unchanged alg frames s i (move_actor_no_action alg frames s i hp ha)]
    cases hs : s.core.seen i <;> simp only [Async.AState.run, ha, hs]
  | some a =>
    cases hs : s.core.seen i with
    | none =>
      rw [singleton_move_unchanged alg frames s i (move_actor_no_seen alg frames s i hp hs)]
      simp only [Async.AState.run, ha, hs]
    | some cf => exact singleton_move_present alg frames s i hp hf a cf ha hs

/-- An idle event leaves the batch and serial cores unchanged. -/
theorem idle_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) :
    (step alg (active .idle) frames s).core = s.core.run alg frames .idle := by
  simp only [RingAsyncBatches.step, active, Set.mem_empty_iff_false, ite_false,
    Async.AState.run]

/-- A singleton Look agrees with the serial event on the whole core. -/
theorem singleton_look_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .look) :
    (step alg (active (.look i)) frames s).core =
      s.core.run alg frames (.look i) := by
  classical
  apply (show ∀ x y : Async.AState (obliviousRingSystem n k d) S,
      x.conf = y.conf → x.snap = y.snap → x.act = y.act → x.seen = y.seen → x = y from by
    intro ⟨xc, xs, xa, xv⟩ ⟨yc, ys, ya, yv⟩ hc hs ha hv
    cases hc; cases hs; cases ha; cases hv; rfl)
  all_goals
    funext j
    by_cases h : j = i
    · subst j
      simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, ite_true,
        actorUpdate, hp, Phase.event, reduceCtorEq, ↓reduceIte, Async.AState.run,
        Function.update_self]
    · have hi : i ≠ j := Ne.symm h
      simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, hi, ite_false,
        Async.AState.run, Function.update, h, ↓reduceDIte]

/-- A singleton Compute agrees with the serial event, including a missing snapshot. -/
theorem singleton_compute_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k)
    (hp : s.phase i = .compute) :
    (step alg (active (.compute i)) frames s).core =
      s.core.run alg frames (.compute i) := by
  classical
  cases hs : s.core.snap i <;>
    apply (show ∀ x y : Async.AState (obliviousRingSystem n k d) S,
      x.conf = y.conf → x.snap = y.snap → x.act = y.act → x.seen = y.seen → x = y from by
      intro ⟨xc, xs, xa, xv⟩ ⟨yc, ys, ya, yv⟩ hc hs ha hv
      cases hc; cases hs; cases ha; cases hv; rfl)
  all_goals
    funext j
    by_cases h : j = i
    · subst j
      simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, ite_true,
        actorUpdate, hp, Phase.event, Async.AState.run, hs, Function.update_self]
    · have hi : i ≠ j := Ne.symm h
      simp only [RingAsyncBatches.step, active, Set.mem_singleton_iff, hi, ite_false,
        Async.AState.run, hs, Function.update, h, ↓reduceDIte]

/-- One actual allowed serial event agrees with its singleton batch on the core. -/
theorem allowed_step_core {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (t : ℕ) :
    (step alg (active (e.ev t)) (e.adv t)
      (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t)).core =
    (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).core.run alg (e.adv t) (e.ev t) := by
  cases hv : e.ev t with
  | idle => exact idle_core alg (e.adv t) _
  | look i =>
    have ha := allowed_phase_alignment e he t i (by simp [hv, Async.isEventOf])
    rw [hv] at ha
    have hp : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i = .look := by
      cases h : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i <;>
        simp_all [Phase.event]
    exact singleton_look_core alg (e.adv t) _ i hp
  | compute i =>
    have ha := allowed_phase_alignment e he t i (by simp [hv, Async.isEventOf])
    rw [hv] at ha
    have hp : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i = .compute := by
      cases h : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i <;>
        simp_all [Phase.event]
    exact singleton_compute_core alg (e.adv t) _ i hp
  | move i =>
    have ha := allowed_phase_alignment e he t i (by simp [hv, Async.isEventOf])
    rw [hv] at ha
    have hp : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i = .move := by
      cases h : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i <;>
        simp_all [Phase.event]
    have hf := allowed_move_saved_frame e he t i hv
    exact singleton_move_core alg (e.adv t) _ i hp hf

/-- The singleton-batch core is the actual serial state after the same number
of events, including all cached observations, actions and configurations. -/
theorem allowed_trace_core_eq_state {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (t : ℕ) :
    (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).core = e.state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (step alg (active (e.ev t)) (e.adv t)
      (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t)).core =
      (e.state t).run alg (e.adv t) (e.ev t)
    rw [allowed_step_core e he t, ih]

/-- Full configurations agree, not merely robot positions: private state and
lights, whenever represented in the configuration, are included. -/
theorem allowed_trace_conf_eq_conf {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (t : ℕ) :
    (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).core.conf = e.conf t := by
  exact congrArg Async.AState.conf (allowed_trace_core_eq_state e he t)

/-- Actual fair Move events give batch fairness at precisely those event times. -/
theorem allowed_fair_batch {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (he : SourceOperational.AllowedAsync e) (hf : e.Fair) :
    RingAsyncBatches.Fair alg e.c₀ (fun u => active (e.ev u)) e.adv := by
  intro i T
  obtain ⟨t, ht, hm⟩ := (hf i).2.2 T
  have hi : Async.isEventOf (e.ev t) i := by simp [hm, Async.isEventOf]
  have ha := allowed_phase_alignment e he t i hi
  rw [hm] at ha
  refine ⟨t, ht, (mem_active _ _).2 hi, ?_⟩
  cases h : (trace alg e.c₀ (fun u => active (e.ev u)) e.adv t).phase i <;>
    simp_all [Phase.event]

/-- Every fair allowed serial execution is a fair singleton-batch execution.
The equality of entire configuration traces transfers the complete goal,
including node and endpoint-exchange safety, without assuming either. -/
theorem task_implies_algorithmAsyncTask {n k : ℕ} {d : Multiplicity} {S : Type*}
    {kind : SourceOperational.SourceGoal}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (h : RingAsyncBatches.Task kind alg) :
    SourceOperational.AlgorithmAsyncTask kind alg := by
  intro pos hinj e hinit he
  have hf := allowed_fair_batch e he he.2.2.1
  rw [hinit] at hf
  have hg := h pos hinj (fun u => active (e.ev u)) e.adv hf
  have hc : (fun t => (trace alg
      (initialConfiguration (obliviousRingSystem n k d) alg pos)
      (fun u => active (e.ev u)) e.adv t).core.conf) = e.conf := by
    funext t
    rw [← hinit]
    exact allowed_trace_conf_eq_conf e he t
  rw [hc] at hg
  exact hg

/-- The corrected three-robot batch result yields the serial task for every
formal multiplicity mode, as an instance of the generic one-way transfer. -/
theorem correctedThree_algorithmAsyncTask {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    SourceOperational.AlgorithmAsyncTask .exclusivePerpetual
      (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d) :=
  task_implies_algorithmAsyncTask
    (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.correctedThree_sourceTask hn hdiv d)

#print axioms task_implies_algorithmAsyncTask
#print axioms correctedThree_algorithmAsyncTask

#print axioms allowed_trace_core_eq_state
#print axioms allowed_trace_conf_eq_conf
#print axioms allowed_fair_batch
#print axioms allowed_step_core

#print axioms singleton_look_core
#print axioms singleton_compute_core

#print axioms singleton_move_unchanged
#print axioms singleton_move_core
#print axioms idle_core

#print axioms singleton_move_present
#print axioms move_eq_of_actor_frame
#print axioms singleton_move_actor_core
#print axioms singleton_move_nonactor_core
#print axioms move_actor_no_action
#print axioms move_actor_no_seen
#print axioms saved_frame_last_look
#print axioms allowed_move_saved_frame
#print axioms previous_own_event
#print axioms ordered_successor
#print axioms phase_alignment
#print axioms allowed_phase_alignment
#print axioms look_saves_frame
#print axioms other_frame_unchanged

end MobilityMatters.Survey.ObliviousExploration.SerialBatchAdapter
