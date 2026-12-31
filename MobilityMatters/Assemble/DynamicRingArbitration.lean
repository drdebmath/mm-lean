module

public import MobilityMatters.Assemble.DynamicRing

@[expose] public section

/-! Adversarial arbitration primitives for the dynamic-ring engine.

The execution engine quantifies over these legal choices each round. -/

namespace MobilityMatters.Assemble.DynamicRing

variable {State : Type}

theorem arbitration_none_iff (a : Algorithm State) (w : World) (c : Config a w)
    (arb : Arbitration a w c) (v : Fin (w.n + 3)) (p : Bool) :
    arb.select v p = none ↔ ¬ ∃ i, eligible a w c v p i := by
  constructor
  · intro hn he
    obtain ⟨i, hi⟩ := arb.select_of_nonempty v p he
    rw [hn] at hi
    contradiction
  · intro hn
    cases he : arb.select v p with
    | none => rfl
    | some i => exact False.elim (hn ⟨i, arb.eligible_of_select v p i he⟩)

/-- The adversary may choose any eligible requester at a particular port. -/
noncomputable def arbitrationChoosing (a : Algorithm State) (w : World)
    (c : Config a w) (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i) : Arbitration a w c := by
  classical
  let base := priorityArbitration a w c
  refine ⟨fun v' p' => if v' = v ∧ p' = p then some i else base.select v' p', ?_, ?_⟩
  · intro v' p' j hj
    by_cases he : v' = v ∧ p' = p
    · simp only [if_pos he, Option.some.injEq] at hj
      subst j
      rcases he with ⟨rfl, rfl⟩
      exact hi
    · simp only [if_neg he] at hj
      exact base.eligible_of_select v' p' j hj
  · intro v' p' hex
    by_cases he : v' = v ∧ p' = p
    · exact ⟨i, by simp [he]⟩
    · obtain ⟨j, hj⟩ := base.select_of_nonempty v' p' hex
      exact ⟨j, by simpa [he] using hj⟩

theorem arbitrationChoosing_select (a : Algorithm State) (w : World)
    (c : Config a w) (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i) :
    (arbitrationChoosing a w c v p i hi).select v p = some i := by
  classical
  simp [arbitrationChoosing]

/-- The adversary can realize either eligible winner at any specified round:
all other rounds and configurations use the legal priority choice. -/
noncomputable def scheduleChoosing (a : Algorithm State) (w : World)
    (t : ℕ) (c : Config a w) (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i) : ArbitrationSchedule a w := by
  classical
  exact fun t' c' => if ht : t' = t then
    if hc : c' = c then hc ▸ arbitrationChoosing a w c v p i hi
    else priorityArbitration a w c'
  else priorityArbitration a w c'

theorem scheduleChoosing_select (a : Algorithm State) (w : World)
    (t : ℕ) (c : Config a w) (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k)
    (hi : eligible a w c v p i) :
    (scheduleChoosing a w t c v p i hi t c).select v p = some i := by
  classical
  simp [scheduleChoosing, arbitrationChoosing_select]

/-- Any prescribed sequence of legal choices at a sequence of configurations
extends to a total policy. In particular, arbitrary choices on one execution
are not lost by representing the adversary as a policy. -/
noncomputable def scheduleExtending (a : Algorithm State) (w : World)
    (configs : ℕ → Config a w) (choices : (t : ℕ) → Arbitration a w (configs t)) :
    ArbitrationSchedule a w := by
  classical
  exact fun t c => if hc : c = configs t then hc ▸ choices t else priorityArbitration a w c

theorem scheduleExtending_apply (a : Algorithm State) (w : World)
    (configs : ℕ → Config a w) (choices : (t : ℕ) → Arbitration a w (configs t)) (t : ℕ) :
    scheduleExtending a w configs choices t (configs t) = choices t := by
  classical
  simp [scheduleExtending]

#print axioms scheduleExtending_apply
#print axioms scheduleChoosing_select

#print axioms arbitration_none_iff
#print axioms arbitrationChoosing_select

end MobilityMatters.Assemble.DynamicRing
