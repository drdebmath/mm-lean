module

public import MobilityMatters.Matter.LCM

@[expose] public section

/-!
# Physical invariants of amoebot executions

The transition rule preserves the geometric shape invariant for every activated
particle, and an inactive particle keeps its position.  Consequently every ordinary
execution preserves well-formed particle shapes, independently of its scheduler.
Under the sequential scheduler, the exclusion invariant from `LCM.lean` is preserved
as well.

These are invariants of executions from a well-formed initial configuration; they do
not restrict the environment to well-formed configurations.
-/

namespace MobilityMatters.Matter

open MobilityMatters.Common
open MobilityMatters.Schedule

/-- In every ordinary execution of the amoebot system, initially well-formed
particle shapes remain well formed at every time, for every schedule. -/
theorem Execution.wellFormed_of_initial {ι : Type*} {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (h0 : ∀ i, ((e.conf 0 i).1.1).WellFormed) :
    ∀ t i, ((e.conf t i).1.1).WellFormed := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i
    rw [e.step_eq t]
    by_cases hi : i ∈ e.sched t
    · rw [step_active_position (amoebaSystem ι) alg (e.sched t) (e.adv t)
        (e.conf t) hi]
      exact moveFrom_wellFormed _ _ _ _ (ih i)
    · rw [step_inactive (amoebaSystem ι) alg (e.sched t) (e.adv t)
        (e.conf t) hi]
      exact ih i

/-- Under the sequential scheduler, an initially well-formed and exclusive
configuration remains well formed and exclusive at every time.  The two conjuncts
are derived from the ordinary transition invariant and the exclusion invariant; they
are not imposed as constraints on the execution. -/
theorem Execution.physicallyValid_of_sequential {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {e : Execution (amoebaSystem ι) alg}
    (hs : ExecUnder IsSequential e)
    (h0wf : ∀ i, ((e.conf 0 i).1.1).WellFormed)
    (h0ex : Exclusive (fun i => (e.conf 0 i).1.1)) :
    ∀ t, (∀ i, ((e.conf t i).1.1).WellFormed) ∧
      Exclusive (fun i => (e.conf t i).1.1) := by
  intro t
  exact ⟨Execution.wellFormed_of_initial e h0wf t,
    Execution.exclusive_of_sequential alg hs h0ex t⟩

/-- Exclusion is preserved when each round activates at most one particle.  Empty
rounds leave the whole configuration unchanged; a nonempty round is a singleton
round and preserves exclusion by `step_preserves_exclusive`. -/
theorem Execution.exclusive_of_atMostOne {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {e : Execution (amoebaSystem ι) alg}
    (hs : ∀ t, Set.Subsingleton (e.sched t))
    (h0 : Exclusive (fun i => (e.conf 0 i).1.1)) :
    ∀ t, Exclusive (fun i => (e.conf t i).1.1) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [e.step_eq t]
    by_cases hne : e.sched t = ∅
    · rw [hne, step_of_no_active]
      exact ih
    · have hnonempty : ∃ a, a ∈ e.sched t := by
        by_contra h
        apply hne
        ext a
        simp only [Set.mem_empty_iff_false]
        exact ⟨fun ha => h ⟨a, ha⟩, False.elim⟩
      obtain ⟨a, ha⟩ := hnonempty
      have hsingleton : e.sched t = {a} := by
        ext i
        constructor
        · intro hi
          have hia : i = a := hs t hi ha
          simp [hia]
        · intro hi
          have hia : i = a := by simpa using hi
          rw [hia]
          exact ha
      rw [hsingleton]
      exact step_preserves_exclusive alg (e.adv t) (e.conf t) ih

/-- With at most one active particle per round, an initially well-formed and
exclusive configuration remains well formed and exclusive at every time.  The
at-most-one condition allows dormant rounds, as in event-driven atomic schedules. -/
theorem Execution.physicallyValid_of_atMostOne {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {e : Execution (amoebaSystem ι) alg}
    (hs : ∀ t, Set.Subsingleton (e.sched t))
    (h0wf : ∀ i, ((e.conf 0 i).1.1).WellFormed)
    (h0ex : Exclusive (fun i => (e.conf 0 i).1.1)) :
    ∀ t, (∀ i, ((e.conf t i).1.1).WellFormed) ∧
      Exclusive (fun i => (e.conf t i).1.1) := by
  intro t
  exact ⟨Execution.wellFormed_of_initial e h0wf t,
    Execution.exclusive_of_atMostOne alg hs h0ex t⟩

end MobilityMatters.Matter
