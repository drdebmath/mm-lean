module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Initialized legal asynchronous witnesses for positive teams

The source asynchronous event class is inhabited for every initialized program,
positive team, and chosen start. The witness uses the shared round-robin event
word, with fixed independent particle-local frames. Its Look--Compute--Move
ordering, first Look, fairness, and preceding-Look frame consistency are proved
from the actual event word. No source algorithm's correctness is assumed.

This establishes nonemptiness of the serial-event interface; it does not remove
the separate simultaneous-action coverage gate recorded in SourceOperational.
-/

namespace MobilityMatters.Survey.ObliviousExploration.SourceAsyncWitness

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration.SourceOperational

/-- A least later own event determines the shared engine's next-event operation. -/
theorem nextEventOf_of_least {ι : Type*} (ev : ℕ → Async.Event ι)
    (t u : ℕ) (i : ι) (htu : t < u) (hu : Async.isEventOf (ev u) i)
    (hmin : ∀ s, t < s → Async.isEventOf (ev s) i → u ≤ s) :
    Async.nextEventOf ev t i = some (u, ev u) := by
  classical
  have hex : Set.Nonempty {s | t < s ∧ Async.isEventOf (ev s) i} := ⟨u, htu, hu⟩
  have hleast : IsLeast {s | t < s ∧ Async.isEventOf (ev s) i} u :=
    ⟨⟨htu, hu⟩, fun s hs => hmin s hs.1 hs.2⟩
  have hinf : sInf {s | t < s ∧ Async.isEventOf (ev s) i} = u := hleast.csInf_eq
  simp only [Async.nextEventOf, dite_eq_left hex, hinf,
    dite_eq_right (show ¬u < t by omega)]

private theorem phase_cases (t : ℕ) : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega

theorem roundRobin_own_event {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    Async.isEventOf (Async.roundRobin k hk t) i ↔ (t / 3) % k = i.val := by
  rcases phase_cases t with ht | ht | ht <;>
    simp [Async.roundRobin, ht, Async.isEventOf, Fin.ext_iff]

theorem roundRobin_look_iff {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    Async.roundRobin k hk t = .look i ↔ t % 3 = 0 ∧ (t / 3) % k = i.val := by
  rcases phase_cases t with ht | ht | ht <;>
    simp [Async.roundRobin, ht, Fin.ext_iff]

theorem roundRobin_compute_iff {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    Async.roundRobin k hk t = .compute i ↔ t % 3 = 1 ∧ (t / 3) % k = i.val := by
  rcases phase_cases t with ht | ht | ht <;>
    simp [Async.roundRobin, ht, Fin.ext_iff]

theorem roundRobin_move_iff {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    Async.roundRobin k hk t = .move i ↔ t % 3 = 2 ∧ (t / 3) % k = i.val := by
  rcases phase_cases t with ht | ht | ht <;>
    simp [Async.roundRobin, ht, Fin.ext_iff]

/-- Every Look is immediately followed by the same robot's Compute. -/
theorem roundRobin_next_look {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k)
    (ht : Async.roundRobin k hk t = .look i) :
    Async.nextEventOf (Async.roundRobin k hk) t i = some (t+1, .compute i) := by
  obtain ⟨hr, hi⟩ := (roundRobin_look_iff hk t i).mp ht
  have hn : Async.roundRobin k hk (t+1) = .compute i := by
    have he : 3 * (t / 3) + 1 = t+1 := by omega
    rw [← he]
    exact Async.roundRobin_compute hk i (t / 3) hi
  rw [nextEventOf_of_least (Async.roundRobin k hk) t (t+1) i (by omega)
    (by simp [hn, Async.isEventOf]) (by intros; omega), hn]

/-- Every Compute is immediately followed by the same robot's Move. -/
theorem roundRobin_next_compute {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k)
    (ht : Async.roundRobin k hk t = .compute i) :
    Async.nextEventOf (Async.roundRobin k hk) t i = some (t+1, .move i) := by
  obtain ⟨hr, hi⟩ := (roundRobin_compute_iff hk t i).mp ht
  have hn : Async.roundRobin k hk (t+1) = .move i := by
    have he : 3 * (t / 3) + 2 = t+1 := by omega
    rw [← he]
    exact Async.roundRobin_move hk i (t / 3) hi
  rw [nextEventOf_of_least (Async.roundRobin k hk) t (t+1) i (by omega)
    (by simp [hn, Async.isEventOf]) (by intros; omega), hn]

/-- After a Move, the next event of this robot is the Look of its next cycle;
the other robots complete their cycles in between. -/
theorem roundRobin_next_move {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k)
    (ht : Async.roundRobin k hk t = .move i) :
    Async.nextEventOf (Async.roundRobin k hk) t i =
      some (3 * (t / 3 + k), .look i) := by
  obtain ⟨hr, hi⟩ := (roundRobin_move_iff hk t i).mp ht
  have hn : Async.roundRobin k hk (3 * (t / 3 + k)) = .look i := by
    apply Async.roundRobin_look hk i (t / 3 + k)
    simpa using hi
  have htu : t < 3 * (t / 3 + k) := by omega
  have hmin : ∀ s, t < s → Async.isEventOf (Async.roundRobin k hk s) i →
      3 * (t / 3 + k) ≤ s := by
    intro s hts hs
    have hmod : (t / 3) % k = (s / 3) % k :=
      hi.trans ((roundRobin_own_event hk s i).mp hs).symm
    have hdvd : k ∣ s / 3 - t / 3 := Nat.ModEq.dvd' hmod
    have hpos : 0 < s / 3 - t / 3 := by omega
    have hlarge : k ≤ s / 3 - t / 3 := Nat.le_of_dvd hpos hdvd
    omega
  rw [nextEventOf_of_least (Async.roundRobin k hk) t (3 * (t / 3 + k)) i htu
    (by simp [hn, Async.isEventOf]) hmin, hn]

/-- The round-robin word meets the actual shared engine's order predicate. -/
theorem roundRobin_ordered {k : ℕ} (hk : 0 < k) :
    Async.Ordered (Async.roundRobin k hk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t i ht
    right
    rw [roundRobin_next_look hk t i ht]
    rfl
  · intro t i ht
    right
    rw [roundRobin_next_compute hk t i ht]
    rfl
  · intro t i ht
    right
    rw [roundRobin_next_move hk t i ht]
    rfl

/-- No robot can have a Compute or Move as its first own event. -/
theorem roundRobin_startsWithLook {k : ℕ} (hk : 0 < k) :
    StartsWithLook (Async.roundRobin k hk) := by
  intro t i ht hfirst
  have hi := (roundRobin_own_event hk t i).mp ht
  have hl : Async.roundRobin k hk (3 * (t / 3)) = .look i :=
    Async.roundRobin_look hk i (t / 3) hi
  have hzero : t % 3 = 0 := by
    by_contra hn
    have hlt : 3 * (t / 3) < t := by omega
    exact hfirst (3 * (t / 3)) hlt (by simp [hl, Async.isEventOf])
  have he : 3 * (t / 3) = t := by omega
  rwa [he] at hl

/-- Every Move has the Look two events earlier as its last preceding Look. -/
theorem roundRobin_lastLook {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k)
    (ht : Async.roundRobin k hk t = .move i) :
    LastLookBefore (Async.roundRobin k hk) t i (3 * (t / 3)) := by
  obtain ⟨hr, hi⟩ := (roundRobin_move_iff hk t i).mp ht
  refine ⟨by omega, Async.roundRobin_look hk i (t / 3) hi, ?_⟩
  intro u hlu hut
  have he : u = 3 * (t / 3) + 1 := by omega
  rw [he, Async.roundRobin_compute hk i (t / 3) hi]
  simp

/-- A genuine event execution, with no assumed success property. -/
def execution {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hk : 0 < k) (alg : Algorithm (obliviousRingSystem n k d) S)
    (pos : Fin k → ZMod n) (frames : Fin k → Bool) :
    Async.AsyncExecution (obliviousRingSystem n k d) alg where
  c₀ := initialConfiguration (obliviousRingSystem n k d) alg pos
  ev := Async.roundRobin k hk
  adv := fun _ => frames

/-- The actual execution satisfies every source event-environment condition. -/
theorem execution_allowed {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hk : 0 < k) (alg : Algorithm (obliviousRingSystem n k d) S)
    (pos : Fin k → ZMod n) (frames : Fin k → Bool) :
    AllowedAsync (execution hk alg pos frames) := by
  refine ⟨roundRobin_ordered hk, roundRobin_startsWithLook hk, ?_, ?_⟩
  · intro i
    exact Async.roundRobin_acts_often hk i
  · intro t i hm
    exact ⟨3 * (t / 3), roundRobin_lastLook hk t i hm, rfl⟩

@[simp] theorem execution_initial {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hk : 0 < k) (alg : Algorithm (obliviousRingSystem n k d) S)
    (pos : Fin k → ZMod n) (frames : Fin k → Bool) :
    (execution hk alg pos frames).conf 0 =
      initialConfiguration (obliviousRingSystem n k d) alg pos := rfl

/-- Every initialized positive team has an actual allowed asynchronous execution,
for every chosen start. No safety or solving premise is required. -/
theorem initialized_execution_exists {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hk : 0 < k) (alg : Algorithm (obliviousRingSystem n k d) S)
    (pos : Fin k → ZMod n) :
    ∃ e : Async.AsyncExecution (obliviousRingSystem n k d) alg,
      e.c₀ = initialConfiguration (obliviousRingSystem n k d) alg pos ∧ AllowedAsync e :=
  ⟨execution hk alg pos (fun _ => true), rfl, execution_allowed hk alg pos _⟩

/-- Every admitted positive team below the ring size has a tower-free start
and a genuine initialized allowed event execution. -/
theorem source_class_inhabited (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (d : Multiplicity) (hk : 0 < p.robots) (hkn : p.robots < w.n) :
    ∃ pos : Fin p.robots → ZMod w.n, Function.Injective pos ∧
      ∃ e : Async.AsyncExecution (obliviousRingSystem w.n p.robots d) (p.toAlgorithm w.n d),
        e.c₀ = initialConfiguration (obliviousRingSystem w.n p.robots d)
          (p.toAlgorithm w.n d) pos ∧ AllowedAsync e := by
  let pos : Fin p.robots → ZMod w.n := fun i => (i.val : ZMod w.n)
  have hinj : Function.Injective pos := by
    intro i j hij
    apply Fin.ext
    have heq := (ZMod.natCast_eq_natCast_iff' i.val j.val w.n).mp hij
    simpa only [Nat.mod_eq_of_lt (i.isLt.trans hkn),
      Nat.mod_eq_of_lt (j.isLt.trans hkn)] using heq
  obtain ⟨e, hi, he⟩ := initialized_execution_exists hk (p.toAlgorithm w.n d) pos
  exact ⟨pos, hinj, e, hi, he⟩

end MobilityMatters.Survey.ObliviousExploration.SourceAsyncWitness
