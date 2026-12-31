module

public import MobilityMatters.Common.Async
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Matter.LCM

@[expose] public section

/-!
# Event-driven activation of the particles

The **activation** axis of the family `scattering-amoebots` (`data/problems/scattering-amoebots.json`,
axis `activation`) has two values:

* `adversarial`: "the scheduler of the setting decides, fairly, when each particle is activated;
  an isolated particle may be activated, and a particle with a neighbour may wait any finite
  time" -- the existing behaviour of the scheduler axis;
* `event-driven` (ED-Async of [Navarra2025Scattering]): "a contracted particle is activated as
  soon as it has, or gains, a neighbour, and a contracted particle with no neighbour is not
  activated.  The adversary still chooses the duration of each activation, the time an expansion
  or a contraction takes, and the activation of expanded particles; operations stay non-atomic."

This file models the second value on the shapes of the particles:

* a particle is **awake** in a configuration when it is expanded, or when it has a neighbour;
  a **contracted particle with no neighbour is asleep** (`Awake`);
* a run is **event-driven** when an activation (a *Look*) only happens to an awake particle
  (`EventDrivenAsync`, on the events of an asynchronous execution whose configurations at the
  round boundaries are the ones of the run; `EventDrivenRounds`, on a round schedule), every
  activation is completed (the cycle ends with a *Move*), and every awake particle is activated
  later (the fairness of the setting: "as soon as", a finite time, for a particle whose
  neighbourhood keeps changing too).

The fairness of the usual asynchronous model -- every particle looks infinitely often -- is
**not** required: a scattered configuration activates nobody, and the run stays in it.
-/

namespace MobilityMatters.Matter

open MobilityMatters.Common
open MobilityMatters.Schedule

/-- The particle `i` **has a neighbour** in the configuration `c`: a node it occupies and a
node another particle occupies are neighbouring nodes of the triangular lattice. -/
def HasNeighbour {ι : Type*} (c : ι → Amp) (i : ι) : Prop :=
  ∃ j, j ≠ i ∧ ∃ x ∈ (c i).occupied, ∃ y ∈ (c j).occupied, lattice.Adj x y

/-- The particle `i` is **awake** in `c`: it is expanded, or it has a neighbour.  A contracted
particle with no neighbour is asleep, and event-driven activation never activates it. -/
def Awake {ι : Type*} (c : ι → Amp) (i : ι) : Prop :=
  (c i).expanded ∨ HasNeighbour c i

/-- A contracted particle with no neighbour is asleep. -/
theorem not_awake_iff {ι : Type*} (c : ι → Amp) (i : ι) :
    ¬ Awake c i ↔ (c i).contracted ∧ ¬ HasNeighbour c i := by
  unfold Awake Amp.contracted Amp.expanded
  constructor
  · intro h
    refine ⟨?_, fun h' => h (Or.inr h')⟩
    cases ht : (c i).tail with
    | none => rfl
    | some t => exact absurd (Or.inl ⟨t, ht⟩) h
  · rintro ⟨hc, hn⟩ (⟨t, ht⟩ | h)
    · rw [hc] at ht; cases ht
    · exact hn h

/-- **Event-driven activation on a round schedule**: an entity is activated in a round only
when it is awake, and an awake entity is activated in some later round. -/
def EventDrivenRounds {ι : Type*} (σ : RoundSchedule ι) (c : ℕ → ι → Amp) : Prop :=
  (∀ t i, i ∈ σ t → Awake (c t) i) ∧ (∀ t i, Awake (c t) i → ∃ t' ≥ t, i ∈ σ t')

/-- **Event-driven activation on an asynchronous execution** (ED-Async): the *Look* of a
particle only happens when the particle is awake, every cycle is ordered and completes (a
*Look* is followed by a *Move* of the same particle), and an awake particle looks at some time
later.  The durations of the phases are the adversary's. -/
def EventDrivenEvents {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (ae : Async.AsyncExecution (amoebaSystem (Fin n)) alg) : Prop :=
  Async.AsyncExecution.Ordered ae ∧
  (∀ t i, ae.ev t = .look i → Awake (fun j => ((ae.state t).conf j).1.1) i) ∧
  (∀ t i, ae.ev t = .look i → ∃ t' > t, ae.ev t' = .move i) ∧
  (∀ t i, Awake (fun j => ((ae.state t).conf j).1.1) i → ∃ t' ≥ t, ae.ev t' = .look i)

/-- A run is **event-driven** when it is the trace, at the round boundaries, of an event-driven
asynchronous execution. -/
def EventDrivenAsync {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  ∃ ae : Async.AsyncExecution (amoebaSystem (Fin n)) alg,
    EventDrivenEvents ae ∧
      ∀ t, (ae.state (Async.roundStart (ι := Fin n) t)).conf = e.conf t

/-- The execution that does nothing. -/
def idleExecution {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) (adv : ℕ → (amoebaSystem (Fin n)).Adv) :
    Async.AsyncExecution (amoebaSystem (Fin n)) alg :=
  ⟨c₀, fun _ => .idle, adv⟩

theorem idleExecution_state {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) (adv : ℕ → (amoebaSystem (Fin n)).Adv)
    (t : ℕ) : ((idleExecution (alg := alg) c₀ adv).state t).conf = c₀ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- **A configuration in which nobody is awake is event-driven forever**: the execution in
which nothing happens satisfies the event-driven conditions, so the condition is satisfiable
(the particles of a scattered configuration are not activated, and the run stays in it). -/
theorem eventDrivenEvents_idle {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) (adv : ℕ → (amoebaSystem (Fin n)).Adv)
    (h : ∀ i, ¬ Awake (fun j => (c₀ j).1.1) i) :
    EventDrivenEvents (idleExecution (alg := alg) c₀ adv) := by
  have hn : ∀ t i, Async.nextEventOf (idleExecution (alg := alg) c₀ adv).ev t i = none := by
    intro t i
    unfold Async.nextEventOf
    rw [dif_neg]
    rintro ⟨s, _, hs⟩
    exact hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t i _; exact Or.inl (hn t i)
  · intro t i _; exact Or.inl (hn t i)
  · intro t i _; exact Or.inl (hn t i)
  · intro t i hl; cases hl
  · intro t i hl; cases hl
  · intro t i ha
    rw [idleExecution_state] at ha
    exact absurd ha (h i)

end MobilityMatters.Matter
