module

public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The asynchronous semantics: atomic events, fairness, and the bridge from the rounds

The **scheduler** axis of the survey has four values: `fsync`, `ssync`,
`sequential` and `async` ([Suzuki1999Formation], §2; [Flocchini1999Hard];
[Datta2013Local]).  The first three are *round based*: the engine of
`Common/Round.lean` counts the executions in rounds, and the schedule says which
entities act in each round.  The fourth is **not**: in the asynchronous model the
phases of the entities overlap, and the *Move* of an entity may be computed from a
**stale** snapshot ([Flocchini1999Hard], §2; [Prencipe2007Impossibility], §2).

This file gives the asynchronous model once, for every model of the library:

* an **event** is one of *nothing happens*, *Look*, *Compute*, *Move*;
* the **state** of an asynchronous execution carries the configuration, the
  snapshot each entity holds, the action each entity holds, and the configuration
  each entity saw at its last *Look*;
* the **order** of an execution: the events of an entity are *Look*, *Compute*,
  *Move*, and the cycles of an entity do not overlap;
* the **fairness** of an execution: every entity completes infinitely many cycles;
* the **bridge**: every round schedule -- in particular every **FSYNC** and every
  **SSYNC** schedule -- has an asynchronous expansion, and the expansion has
  **the same configurations** at the round boundaries.  This is the inclusion
  between the values of the *scheduler* axis that the assemblers need: an
  algorithm that works under ASYNC works under FSYNC and under SSYNC, because
  both are special cases of ASYNC.

## The semantics of a *Move*

The *Move* of an entity applies **the action computed from its last snapshot**,
and the action may be **stale**: the entity may have computed it before the
world changed.  The world the *Move* is evaluated in is the one the entity saw
at its last *Look*, which is why the state carries that configuration
(`AState.seen`): the *Move* of an entity does not see the entities that moved
after its last *Look*.  This is what makes the bridge exact for **every**
system, including the systems whose *Move* reads the other entities -- the
amoebots of `Matter/LCM.lean`, whose expansion reads the occupancy of the
lattice.

## What is proved here

* the **semantics** of an asynchronous execution: `Event`, `AState`, `AState.run`,
  `AsyncExecution` and its `state`;
* the **order** (`Ordered`) and the **fairness** (`Fair`) of an execution;
* the **expansion** of a round execution into an asynchronous one
  (`Execution.toAsync`), the three phases of a round (`phaseUpTo_look`,
  `phaseUpTo_compute`, `phaseUpTo_move`), and the bridge:
  - `Execution.toAsync_round`: the expansion has, at the end of every round, the
    configuration the round engine produces;
  - `Execution.toAsync_conf`: the expansion has **the same configurations** as
    the round execution;
  - `Execution.toAsync_fair`: the expansion of a **fair** round schedule is a
    **fair** asynchronous execution -- every entity completes infinitely many
    cycles, which rules out the *frozen* execution;
  - `Execution.fsync_is_async` and `Execution.ssync_is_async`: **FSYNC and
    SSYNC are special cases of ASYNC**.

## What is *not* here

The **goals** are not here: what "the entity stops for good" means is the
business of the domain layer (the ring model of `Theorems/RingOddFourAsync.lean`
reads it on the rule table of Exploration-odd).  What the shared layer gives is
the machinery, the order, the fairness, and the bridge.

What is **not** proved here: that the expansion of a round schedule is
*ordered* in the sense of `Ordered` (the semantics enforces it anyway: `AState.run`
ignores the *Compute* of an entity that holds no snapshot, and the *Move* of an
entity that holds no action).  The *fairness* and the *configurations* of the
expansion are proved (`Execution.toAsync_fair`, `Execution.toAsync_conf`).

[Flocchini1999Hard]: https://doi.org/10.1023/A:1009009113242
[Suzuki1999Formation]: https://arxiv.org/abs/9908137
[Prencipe2007Impossibility]: https://doi.org/10.1016/j.icma.2007.04.005
[Datta2013Local]: https://doi.org/10.1109/TPDS.2013.2256299
-/

namespace MobilityMatters.Common.Async

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The events -/

/-- An **atomic event** of an asynchronous execution.

* `idle`: nothing happens at this time;
* `look i`: the entity `i` takes a snapshot of the view;
* `compute i`: the entity `i` ends its *Compute*: it changes its light and its
  internal state, and holds the action it computed;
* `move i`: the entity `i` moves: it applies the action it holds, which may be
  **stale**. -/
inductive Event (ι : Type*) where
  /-- nothing happens at this time -/
  | idle : Event ι
  /-- the entity `i` takes a snapshot of the view -/
  | look (i : ι) : Event ι
  /-- the entity `i` ends its Compute -/
  | compute (i : ι) : Event ι
  /-- the entity `i` moves -/
  | move (i : ι) : Event ι

/-- The event is a *Look* of the entity `i`. -/
def Event.isLook : Event ι → Option ι
  | .look i => some i
  | _ => none

/-- The event is a *Compute* of the entity `i`. -/
def Event.isCompute : Event ι → Option ι
  | .compute i => some i
  | _ => none

/-- The event is a *Move* of the entity `i`. -/
def Event.isMove : Event ι → Option ι
  | .move i => some i
  | _ => none

/-! ## The state -/

/-- The **state** of an asynchronous execution.

* `conf` is the current configuration;
* `snap` is the snapshot each entity holds: `none` when the entity holds none,
  that is, when it has not looked since the last move;
* `act` is the action each entity holds: `none` when the entity holds none,
  that is, when it has not computed since the last move;
* `seen` is the configuration each entity saw at its last *Look*: the world in
  which its **stale** action is applied. -/
structure AState (sys : System ι) (S : Type*) where
  /-- the current configuration -/
  conf : Configuration sys S
  /-- the snapshot each entity holds -/
  snap : ι → Option sys.Snap
  /-- the action each entity holds -/
  act : ι → Option sys.Act
  /-- the configuration each entity saw at its last Look -/
  seen : ι → Option (ι → sys.Pos × sys.Light)

/-- The **effect of an event** on the state.

* a *Look* takes the snapshot of the view and remembers the configuration it saw;
* the end of a *Compute* changes the light and the internal state of the entity
  and makes it hold the action it computed -- the action may be **stale** later
  on, because the world may change between the *Compute* and the *Move*;
* a *Move* applies the action the entity holds, in the world the entity saw at
  its last *Look*, and forgets the action.

An entity that holds no snapshot cannot compute, and an entity that holds no
action cannot move: the events of an entity that are out of order do nothing. -/
noncomputable def AState.run {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) (e : Event ι) : AState sys S :=
  letI := Classical.decEq ι
  match e with
  | .idle => s
  | .look i =>
    { s with
      snap := Function.update s.snap i (some (sys.look adv (fun j => (s.conf j).1) i))
      seen := Function.update s.seen i (some (fun j => (s.conf j).1)) }
  | .compute i =>
    match s.snap i with
    | none => s
    | some v =>
      let out := alg.compute (s.conf i).2 v
      { s with
        conf := Function.update s.conf i (((s.conf i).1.1, out.2.1), out.1)
        act := Function.update s.act i (some out.2.2) }
  | .move i =>
    match s.act i, s.seen i with
    | some a, some cf =>
      { s with
        conf := Function.update s.conf i ((sys.move adv cf i a, (s.conf i).1.2), (s.conf i).2)
        act := Function.update s.act i none }
    | _, _ => s

/-- Running a list of events, with the same adversary's choice for each of them. -/
noncomputable def AState.runList {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) : List (Event ι) → AState sys S
  | [] => s
  | e :: rest => (s.run alg adv e).runList alg adv rest

/-- Running a list of events, with the adversary's choice of the event at the
time `start + j` given by `adv (start + j)`. -/
noncomputable def AState.runListFrom {sys : System ι} {S : Type*} (alg : Algorithm sys S)
    (adv : ℕ → sys.Adv) (s : AState sys S) (start : ℕ) : List (Event ι) → AState sys S
  | [] => s
  | e :: rest => ((s.run alg (adv start) e).runListFrom alg adv (start + 1) rest)

@[simp] theorem AState.runList_append {sys : System ι} {S : Type*} (alg : Algorithm sys S)
    (adv : sys.Adv) (s : AState sys S) (l₁ l₂ : List (Event ι)) :
    (s.runList alg adv (l₁ ++ l₂)) = (s.runList alg adv l₁).runList alg adv l₂ := by
  induction l₁ generalizing s with
  | nil => simp [AState.runList]
  | cons e l ih =>
    simp only [List.cons_append, AState.runList]
    exact ih _

@[simp] theorem AState.runListFrom_append {sys : System ι} {S : Type*} (alg : Algorithm sys S)
    (adv : ℕ → sys.Adv) (s : AState sys S) (start : ℕ) (l₁ l₂ : List (Event ι)) :
    (s.runListFrom alg adv start (l₁ ++ l₂)) =
      (s.runListFrom alg adv start l₁).runListFrom alg adv (start + l₁.length) l₂ := by
  induction l₁ generalizing s start with
  | nil => simp [AState.runListFrom]
  | cons e l ih =>
    simp only [List.cons_append, AState.runListFrom]
    rw [ih]
    congr 1
    simp only [List.length_cons]
    omega

/-! ## The execution -/

/-- An **asynchronous execution**: a starting configuration, the event at each
time, and the adversary's choice at each time.

The execution is *determined* by those data: the state after `t` events is the
one the events produce (`AsyncExecution.state`). -/
structure AsyncExecution (sys : System ι) {S : Type*} (alg : Algorithm sys S) where
  /-- the configuration at the beginning of the execution -/
  c₀ : Configuration sys S
  /-- the event at each time -/
  ev : ℕ → Event ι
  /-- the adversary's choice at each time -/
  adv : ℕ → sys.Adv

/-- The **state** of the execution after `t` events. -/
noncomputable def AsyncExecution.state {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) : ℕ → AState sys S
  | 0 => ⟨e.c₀, fun _ => none, fun _ => none, fun _ => none⟩
  | t + 1 => (e.state t).run alg (e.adv t) (e.ev t)

/-- The **configuration** of the execution after `t` events. -/
noncomputable def AsyncExecution.conf {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) (t : ℕ) : Configuration sys S :=
  (e.state t).conf

/-- The state after the events at the times `base, base + 1, …`. -/
noncomputable def AsyncExecution.runFrom {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) (base : ℕ) : ℕ → AState sys S
  | 0 => e.state base
  | k + 1 => (e.runFrom base k).run alg (e.adv (base + k)) (e.ev (base + k))

/-- The state after the events at the times `base, base + 1, …` is the state of
the execution at the time `base + k`. -/
theorem AsyncExecution.state_eq_runFrom {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) (base k : ℕ) :
    e.state (base + k) = e.runFrom base k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show e.state (base + (k + 1)) = e.runFrom base (k + 1)
    rw [show base + (k + 1) = (base + k) + 1 from rfl]
    rw [show e.state ((base + k) + 1) = (e.state (base + k)).run alg (e.adv (base + k))
      (e.ev (base + k)) from rfl]
    rw [ih]
    rfl

/-! ## The order and the fairness -/

/-- The event is an event of the entity `i`. -/
def isEventOf {ι : Type*} : Event ι → ι → Prop
  | .look j, i => j = i
  | .compute j, i => j = i
  | .move j, i => j = i
  | .idle, _ => False

/-- The **next event** of the entity `i` after the time `t`, if there is one:
the least `s > t` whose event is an event of `i`. -/
noncomputable def nextEventOf {ι : Type*} (ev : ℕ → Event ι) (t : ℕ) (i : ι) :
    Option (ℕ × Event ι) :=
  open Classical in
  if _ : Set.Nonempty {s | t < s ∧ isEventOf (ev s) i} then
    let s : ℕ := sInf {s | t < s ∧ isEventOf (ev s) i}
    if _ : s < t then none else some (s, ev s)
  else none

/-- The **order** of an event sequence: the events of every entity are in the
order *Look*, *Compute*, *Move*, and the cycles of an entity do not overlap.

The order is stated on the **next** event of an entity: the event that follows
a *Look* of the entity `i` is a *Compute* of `i`, the event that follows a
*Compute* of `i` is a *Move* of `i`, and the event that follows a *Move* of `i`
is a *Look* of `i` -- the *Look* of the next cycle.  In other words, the
cycles of an entity do not overlap.

The order is what makes the execution an asynchronous one: the phases of the
different entities may interleave arbitrarily, but the phases of a single entity
follow each other.  (The semantics enforces it as well: `AState.run` ignores
the *Compute* of an entity that holds no snapshot, and the *Move* of an entity
that holds no action.) -/
def Ordered (ev : ℕ → Event ι) : Prop :=
  (∀ t i, ev t = .look i →
      nextEventOf ev t i = none ∨ (nextEventOf ev t i).map Prod.snd = some (.compute i)) ∧
  (∀ t i, ev t = .compute i →
      nextEventOf ev t i = none ∨ (nextEventOf ev t i).map Prod.snd = some (.move i)) ∧
  (∀ t i, ev t = .move i →
      nextEventOf ev t i = none ∨ (nextEventOf ev t i).map Prod.snd = some (.look i))

/-- The entity `i` **looks** infinitely often. -/
def LooksOften (ev : ℕ → Event ι) (i : ι) : Prop :=
  ∀ T, ∃ t ≥ T, ev t = .look i

/-- The entity `i` **computes** infinitely often. -/
def ComputesOften (ev : ℕ → Event ι) (i : ι) : Prop :=
  ∀ T, ∃ t ≥ T, ev t = .compute i

/-- The entity `i` **moves** infinitely often. -/
def MovesOften (ev : ℕ → Event ι) (i : ι) : Prop :=
  ∀ T, ∃ t ≥ T, ev t = .move i

/-- The execution is **fair**: every entity completes infinitely many cycles --
it looks, computes and moves infinitely often.

This is the fairness of the asynchronous model: no entity is starved, and time
diverges for every entity.  It is what rules out the *frozen* execution, in
which nobody is ever activated. -/
def Fair (ev : ℕ → Event ι) : Prop :=
  ∀ i, LooksOften ev i ∧ ComputesOften ev i ∧ MovesOften ev i

/-- The execution is ordered. -/
def AsyncExecution.Ordered {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) : Prop :=
  MobilityMatters.Common.Async.Ordered e.ev

/-- The execution is fair. -/
def AsyncExecution.Fair {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) : Prop :=
  MobilityMatters.Common.Async.Fair e.ev

/-- No entity holds an action: every entity that has computed has moved. -/
def AState.Quiescent {sys : System ι} {S : Type*} (s : AState sys S) : Prop :=
  ∀ i, s.act i = none

/-- The entity `i` **holds** an action. -/
def AState.Holds {sys : System ι} {S : Type*} (s : AState sys S) (i : ι) : Prop :=
  ∃ a, s.act i = some a

/-! ## The bridge: the rounds are special cases of the asynchronous model -/

section Expansion

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Classical

/-- The number of entities of the team. -/
def N {ι : Type*} [Fintype ι] : ℕ := Fintype.card ι

/-- The **enumeration** of the entities used by the expansion: the `j`-th entity
of the enumeration.  The enumeration is a bijection, so two different indices
denote two different entities. -/
noncomputable def enum {ι : Type*} [Fintype ι] [Nonempty ι] : Fin (N (ι := ι)) → ι :=
  (Fintype.equivFin ι).symm

/-- The enumeration is injective. -/
theorem enum_injective {ι : Type*} [Fintype ι] [Nonempty ι] :
    Function.Injective (enum (ι := ι)) :=
  (Fintype.equivFin ι).symm.injective

/-- The **index of the entity `i`** in the enumeration. -/
noncomputable def idx {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) : ℕ :=
  ((Fintype.equivFin ι) i).val

/-- The `j`-th entity of the enumeration. -/
noncomputable def ent {ι : Type*} [Fintype ι] [Nonempty ι] (j : ℕ) : ι :=
  enum ⟨j % N (ι := ι), Nat.mod_lt _ (by simp [N, Fintype.card_pos])⟩

/-- The index of the entity `i` is smaller than the number of entities. -/
theorem idx_lt {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) : idx i < N (ι := ι) := by
  have h := (Fintype.equivFin ι) i
  simp [idx, N]

/-- The entity `ent (idx i)` is the entity `i`. -/
theorem ent_idx {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) : ent (idx i) = i := by
  have hlt : idx i < N (ι := ι) := idx_lt i
  have hmod : (idx i) % N (ι := ι) = idx i := Nat.mod_eq_of_lt hlt
  have hfin : (⟨idx i, hlt⟩ : Fin (N (ι := ι))) = (Fintype.equivFin ι) i := by
    apply Fin.ext
    rfl
  simp [ent, enum, hmod, hfin, Equiv.symm_apply_apply]

/-- Two different indices of the enumeration denote two different entities. -/
theorem ent_inj {ι : Type*} [Fintype ι] [Nonempty ι] {j k : ℕ}
    (hj : j < N (ι := ι)) (hk : k < N (ι := ι))
    (h : ent (ι := ι) j = ent (ι := ι) k) : j = k := by
  have h1 : (j % N (ι := ι)) = (k % N (ι := ι)) := by
    have h2 := enum_injective (ι := ι) h
    exact Fin.ext_iff.mp h2
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h1
  exact h1

/-- The **event of the entity `ent j`** in the phase `p` of the round `t`:
nothing happens when the entity is not activated in that round. -/
noncomputable def slotEvent {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t : ℕ) (p : ℕ) (j : ℕ) : Event ι :=
  let i : ι := ent j
  if i ∈ σ t then
    match p with
    | 0 => .look i
    | 1 => .compute i
    | _ => .move i
  else .idle

/-- The **look event** of the entity `ent j` in the round `t`, when the entity is
activated in that round. -/
theorem slotEvent_look {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι) (t j : ℕ)
    (h : ent j ∈ σ t) : slotEvent σ t 0 j = .look (ent j) := by
  simp [slotEvent, h]

/-- The **compute event** of the entity `ent j` in the round `t`, when the entity
is activated in that round. -/
theorem slotEvent_compute {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι) (t j : ℕ)
    (h : ent j ∈ σ t) : slotEvent σ t 1 j = .compute (ent j) := by
  simp [slotEvent, h]

/-- The **move event** of the entity `ent j` in the round `t`, when the entity is
activated in that round. -/
theorem slotEvent_move {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι) (t j : ℕ)
    (h : ent j ∈ σ t) : slotEvent σ t 2 j = .move (ent j) := by
  simp [slotEvent, h]

/-- The **event of the entity `ent j`** in the round `t` is nothing at all when
the entity is not activated in that round. -/
theorem slotEvent_idle {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι) (t p j : ℕ)
    (h : ent j ∉ σ t) : slotEvent σ t p j = .idle := by
  simp [slotEvent, h]

/-- The events of the **look phase** of the round `t`. -/
noncomputable def lookEvents {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t : ℕ) : List (Event ι) :=
  (List.range (N (ι := ι))).map fun j => slotEvent σ t 0 j

/-- The events of the **compute phase** of the round `t`. -/
noncomputable def computeEvents {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t : ℕ) : List (Event ι) :=
  (List.range (N (ι := ι))).map fun j => slotEvent σ t 1 j

/-- The events of the **move phase** of the round `t`. -/
noncomputable def moveEvents {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t : ℕ) : List (Event ι) :=
  (List.range (N (ι := ι))).map fun j => slotEvent σ t 2 j

/-- The number of events of a round of the expansion. -/
def roundLength {ι : Type*} [Fintype ι] : ℕ := 3 * N (ι := ι)

/-- The first time of the round `t` of the expansion. -/
def roundStart {ι : Type*} [Fintype ι] (t : ℕ) : ℕ := roundLength (ι := ι) * t

/-- The **event** at the time `s` of the expansion of the round schedule `σ`:
the round `s / (3 * N)` is expanded into its three phases -- the *Look*s, then
the *Compute*s, then the *Move*s -- so that the round keeps its atomicity. -/
noncomputable def expandEvent {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (s : ℕ) : Event ι :=
  let t := s / roundLength (ι := ι)
  let slot := s % roundLength (ι := ι)
  if slot < N (ι := ι) then slotEvent σ t 0 slot
  else if slot < 2 * N (ι := ι) then slotEvent σ t 1 (slot - N (ι := ι))
  else slotEvent σ t 2 (slot - 2 * N (ι := ι))

/-- The events of the expansion of the round `t`, in order: the *Look*s, then the
*Compute*s, then the *Move*s. -/
noncomputable def expandRoundEvents {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : RoundSchedule ι) (t : ℕ) : List (Event ι) :=
  lookEvents σ t ++ computeEvents σ t ++ moveEvents σ t

end Expansion

/-! ## The phases of a round -/

section Phases

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Classical

/-- The **configuration of an entity after its *Compute***: its light and its
internal state are the ones the *Compute* returns, its position is unchanged. -/
def computedAt {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (c : Configuration sys S) (i : ι) : (sys.Pos × sys.Light) × S :=
  let out := alg.compute (c i).2 (sys.look adv (fun x => (c x).1) i)
  (((c i).1.1, out.2.1), out.1)

/-- The **action an entity computes** in the round, from the configuration of the
beginning of the round. -/
def actAt {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (c : Configuration sys S) (i : ι) : sys.Act :=
  (alg.compute (c i).2 (sys.look adv (fun x => (c x).1) i)).2.2

/-- The **configuration of an entity after its *Move***: it is the position the
entity reaches, with the light and the internal state of its *Compute*. -/
def movedAt {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (c : Configuration sys S) (i : ι) : (sys.Pos × sys.Light) × S :=
  let out := alg.compute (c i).2 (sys.look adv (fun x => (c x).1) i)
  ((sys.move adv (fun x => (c x).1) i out.2.2, out.2.1), out.1)

/-- The round engine puts an activated entity exactly where the asynchronous
semantics puts it: the position of the *Move*, with the light and the internal
state of the *Compute*. -/
theorem step_eq_movedAt {sys : System ι} {S : Type*} (alg : Algorithm sys S) (active : Set ι)
    (adv : sys.Adv) (c : Configuration sys S) (i : ι) (hi : i ∈ active) :
    step sys alg active adv c i = movedAt alg adv c i := by
  simp [step, hi, movedAt]

/-- A *Look* takes the snapshot of the view and remembers the configuration it
saw; it changes nothing else. -/
theorem run_look {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) (i : ι) :
    (s.run alg adv (.look i)).conf = s.conf ∧
      (s.run alg adv (.look i)).snap i = some (sys.look adv (fun j => (s.conf j).1) i) ∧
      (s.run alg adv (.look i)).seen i = some (fun j => (s.conf j).1) ∧
      (∀ j, j ≠ i → (s.run alg adv (.look i)).snap j = s.snap j) ∧
      (∀ j, j ≠ i → (s.run alg adv (.look i)).seen j = s.seen j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [AState.run]
  · simp [AState.run, Function.update]
  · simp [AState.run, Function.update]
  · intro j hj
    simp [AState.run, Function.update, hj]
  · intro j hj
    simp [AState.run, Function.update, hj]

/-- The end of a *Compute* changes the light and the internal state of the
entity and makes it hold the action it computed; it changes nothing else. -/
theorem run_compute {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) (i : ι) (v : sys.Snap) (hv : s.snap i = some v) :
    (s.run alg adv (.compute i)).conf i =
      (((s.conf i).1.1, (alg.compute (s.conf i).2 v).2.1), (alg.compute (s.conf i).2 v).1) ∧
      (s.run alg adv (.compute i)).act i = some (alg.compute (s.conf i).2 v).2.2 ∧
      (s.run alg adv (.compute i)).snap = s.snap ∧
      (s.run alg adv (.compute i)).seen = s.seen ∧
      (∀ j, j ≠ i → (s.run alg adv (.compute i)).conf j = s.conf j) ∧
      (∀ j, j ≠ i → (s.run alg adv (.compute i)).act j = s.act j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [AState.run, Function.update, hv]
  · simp [AState.run, Function.update, hv]
  · simp [AState.run, Function.update, hv]
  · simp [AState.run, hv]
  · intro j hj
    simp [AState.run, Function.update, hv, hj]
  · intro j hj
    simp [AState.run, Function.update, hv, hj]

/-- A *Move* applies the action the entity holds, in the world it saw at its
last *Look*, and forgets the action; it changes nothing else. -/
theorem run_move {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) (i : ι) (a : sys.Act) (cf : ι → sys.Pos × sys.Light)
    (ha : s.act i = some a) (hc : s.seen i = some cf) :
    (s.run alg adv (.move i)).conf i =
      ((sys.move adv cf i a, (s.conf i).1.2), (s.conf i).2) ∧
      (s.run alg adv (.move i)).act i = none ∧
      (s.run alg adv (.move i)).seen = s.seen ∧
      (∀ j, j ≠ i → (s.run alg adv (.move i)).conf j = s.conf j) ∧
      (∀ j, j ≠ i → (s.run alg adv (.move i)).act j = s.act j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [AState.run, Function.update, ha, hc]
  · simp [AState.run, Function.update, ha, hc]
  · simp [AState.run, ha, hc]
  · intro j hj
    simp [AState.run, Function.update, ha, hc, hj]
  · intro j hj
    simp [AState.run, Function.update, ha, hc, hj]

/-- Nothing happens. -/
theorem run_idle {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : AState sys S) : s.run alg adv .idle = s := by
  simp [AState.run]

/-- The state after the first `j` events of the **phase `p`** of the round `t`. -/
noncomputable def phaseUpTo {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (σ : RoundSchedule ι) (t : ℕ) (p : ℕ) (s : AState sys S) (j : ℕ) : AState sys S :=
  s.runList alg adv ((List.range j).map fun k => slotEvent σ t p k)

/-- The state after the first `j + 1` events of the phase `p` is the state after
the first `j` events, with one more event run. -/
theorem phaseUpTo_succ {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (σ : RoundSchedule ι) (t : ℕ) (p : ℕ) (s : AState sys S) (j : ℕ) :
    phaseUpTo alg adv σ t p s (j + 1)
      = (phaseUpTo alg adv σ t p s j).run alg adv (slotEvent σ t p j) := by
  simp [phaseUpTo, List.range_succ, List.map_append, AState.runList_append, AState.runList]

/-- Two different indices of the enumeration denote two different entities. -/
theorem ent_ne_of_ne {ι : Type*} [Fintype ι] [Nonempty ι] {j k : ℕ}
    (hj : j < N (ι := ι)) (hk : k < N (ι := ι)) (h : j ≠ k) :
    ent (ι := ι) j ≠ ent (ι := ι) k := by
  intro hh
  exact h (ent_inj (ι := ι) hj hk hh)

/-- **The look phase.**  The *Look*s of a round do not change the configuration:
every entity that looks sees the configuration of the beginning of the round and
holds it until its *Move*. -/
theorem phaseUpTo_look {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (σ : RoundSchedule ι) (t : ℕ) (s : AState sys S) (c : Configuration sys S)
    (hc : s.conf = c) (j : ℕ) (hj : j ≤ N (ι := ι)) :
    (phaseUpTo alg adv σ t 0 s j).conf = c ∧
      ∀ m, m < j → ent m ∈ σ t →
        (phaseUpTo alg adv σ t 0 s j).snap (ent m) =
          some (sys.look adv (fun x => (c x).1) (ent m)) ∧
        (phaseUpTo alg adv σ t 0 s j).seen (ent m) = some (fun x => (c x).1) := by
  induction j generalizing s with
  | zero =>
    refine ⟨hc, fun m hm => by omega⟩
  | succ j ih =>
    have hjN : j < N (ι := ι) := by omega
    rw [phaseUpTo_succ]
    obtain ⟨hconf, hrest⟩ := ih s hc (by omega)
    by_cases ha : ent j ∈ σ t
    · rw [slotEvent_look σ t j ha]
      obtain ⟨h1, h2, h3, h4, h5⟩ := run_look alg adv (phaseUpTo alg adv σ t 0 s j) (ent j)
      refine ⟨h1.trans hconf, fun m hm ham => ?_⟩
      by_cases hmj : m = j
      · subst hmj
        refine ⟨?_, ?_⟩
        · rw [h2, hconf]
        · rw [h3, hconf]
      · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
          ent_ne_of_ne (ι := ι) (by omega) hjN hmj
        have hm' : m < j := by omega
        rw [h4 (ent m) hne, h5 (ent m) hne]
        exact hrest m hm' ham
    · rw [slotEvent_idle σ t 0 j ha]
      refine ⟨hconf, fun m hm ham => ?_⟩
      have hmj : m ≠ j := by
        intro hmj'
        subst hmj'
        exact ha ham
      have hm' : m < j := by omega
      exact hrest m hm' ham

/-- **The compute phase.**  The *Compute*s of a round change the light and the
internal state of the entities that are activated, and make them hold the action
they computed; the entities that are not activated are left alone. -/
theorem phaseUpTo_compute {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (σ : RoundSchedule ι) (t : ℕ) (s : AState sys S) (c : Configuration sys S)
    (hc : s.conf = c)
    (hsnap : ∀ m, m < N (ι := ι) → ent m ∈ σ t →
      s.snap (ent m) = some (sys.look adv (fun x => (c x).1) (ent m)))
    (j : ℕ) (hj : j ≤ N (ι := ι)) :
    (∀ m, m < N (ι := ι) → m < j → ent m ∈ σ t →
      (phaseUpTo alg adv σ t 1 s j).conf (ent m) = computedAt alg adv c (ent m)) ∧
    (∀ m, m < N (ι := ι) → ¬ (m < j ∧ ent m ∈ σ t) →
      (phaseUpTo alg adv σ t 1 s j).conf (ent m) = c (ent m)) ∧
    (∀ m, m < N (ι := ι) → m < j → ent m ∈ σ t →
      (phaseUpTo alg adv σ t 1 s j).act (ent m) = some (actAt alg adv c (ent m))) ∧
    (phaseUpTo alg adv σ t 1 s j).snap = s.snap ∧
    (phaseUpTo alg adv σ t 1 s j).seen = s.seen := by
  induction j generalizing s with
  | zero =>
    refine ⟨fun m hm hn => by omega, fun m hm hn => congrFun hc (ent m),
      fun m hm hn => by omega, rfl, rfl⟩
  | succ j ih =>
    have hjN : j < N (ι := ι) := by omega
    rw [phaseUpTo_succ]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih s hc hsnap (by omega)
    by_cases ha : ent j ∈ σ t
    · rw [slotEvent_compute σ t j ha]
      have hvsnap : (phaseUpTo alg adv σ t 1 s j).snap (ent j)
          = some (sys.look adv (fun x => (c x).1) (ent j)) := by
        rw [h4, hsnap j hjN ha]
      have hconfj : (phaseUpTo alg adv σ t 1 s j).conf (ent j) = c (ent j) :=
        h2 j (by omega) (by omega)
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        run_compute alg adv (phaseUpTo alg adv σ t 1 s j) (ent j)
          (sys.look adv (fun x => (c x).1) (ent j)) hvsnap
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hn hm ham
        by_cases hmj : m = j
        · subst hmj
          rw [r1, hconfj]
          rfl
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          have hm' : m < j := by omega
          rw [r5 (ent m) hne]
          exact h1 m hn hm' ham
      · intro m hn hm
        by_cases hmj : m = j
        · subst hmj
          exact (hm ⟨by omega, ha⟩).elim
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          rw [r5 (ent m) hne]
          have hnot : ¬ (m < j ∧ ent m ∈ σ t) := by
            intro hmj
            exact hm ⟨by omega, hmj.2⟩
          exact h2 m hn hnot
      · intro m hn hm ham
        by_cases hmj : m = j
        · subst hmj
          rw [r2, hconfj]
          rfl
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          have hm' : m < j := by omega
          rw [r6 (ent m) hne]
          exact h3 m hn hm' ham
      · rw [r3, h4]
      · rw [r4, h5]
    · rw [slotEvent_idle σ t 1 j ha]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hn hm ham
        have hmj : m ≠ j := by
          intro hmj'
          subst hmj'
          exact ha ham
        have hm' : m < j := by omega
        exact h1 m hn hm' ham
      · intro m hn hm
        have hnot : ¬ (m < j ∧ ent m ∈ σ t) := by
          intro hmj
          exact hm ⟨by omega, hmj.2⟩
        exact h2 m hn hnot
      · intro m hn hm ham
        have hmj : m ≠ j := by
          intro hmj'
          subst hmj'
          exact ha ham
        have hm' : m < j := by omega
        exact h3 m hn hm' ham
      · exact h4
      · exact h5

/-- **The move phase.**  The *Move*s of a round put the activated entities where
the round engine puts them, and leave the others alone. -/
theorem phaseUpTo_move {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (σ : RoundSchedule ι) (t : ℕ) (s : AState sys S) (c : Configuration sys S)
    (hseen : ∀ m, m < N (ι := ι) → ent m ∈ σ t → s.seen (ent m) = some (fun x => (c x).1))
    (hact : ∀ m, m < N (ι := ι) → ent m ∈ σ t → s.act (ent m) = some (actAt alg adv c (ent m)))
    (hconf : ∀ m, m < N (ι := ι) → ent m ∈ σ t → s.conf (ent m) = computedAt alg adv c (ent m))
    (j : ℕ) (hj : j ≤ N (ι := ι)) :
    (∀ m, m < N (ι := ι) → m < j → ent m ∈ σ t →
      (phaseUpTo alg adv σ t 2 s j).conf (ent m) = movedAt alg adv c (ent m)) ∧
    (∀ m, m < N (ι := ι) → ¬ (m < j ∧ ent m ∈ σ t) →
      (phaseUpTo alg adv σ t 2 s j).conf (ent m) = s.conf (ent m)) ∧
    (∀ m, m < N (ι := ι) → j ≤ m → (phaseUpTo alg adv σ t 2 s j).act (ent m) = s.act (ent m)) ∧
    (phaseUpTo alg adv σ t 2 s j).seen = s.seen := by
  induction j generalizing s with
  | zero =>
    refine ⟨fun m hm hn => by omega, fun m hm hn => rfl, fun m hm hn => rfl, rfl⟩
  | succ j ih =>
    have hjN : j < N (ι := ι) := by omega
    rw [phaseUpTo_succ]
    obtain ⟨h1, h2, h3, h4⟩ := ih s hseen hact hconf (by omega)
    by_cases ha : ent j ∈ σ t
    · rw [slotEvent_move σ t j ha]
      have hseenj : (phaseUpTo alg adv σ t 2 s j).seen (ent j)
          = some (fun x => (c x).1) := by
        rw [h4, hseen j hjN ha]
      have hactj : (phaseUpTo alg adv σ t 2 s j).act (ent j)
          = some (actAt alg adv c (ent j)) := by
        rw [h3 j (by omega) (by omega), hact j hjN ha]
      have hconfj : (phaseUpTo alg adv σ t 2 s j).conf (ent j)
          = computedAt alg adv c (ent j) := by
        rw [h2 j (by omega) (by omega), hconf j hjN ha]
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        run_move alg adv (phaseUpTo alg adv σ t 2 s j) (ent j) (actAt alg adv c (ent j))
          (fun x => (c x).1) hactj hseenj
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hn hm ham
        by_cases hmj : m = j
        · subst hmj
          rw [r1, hconfj]
          rfl
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          have hm' : m < j := by omega
          rw [r4 (ent m) hne]
          exact h1 m hn hm' ham
      · intro m hn hm
        by_cases hmj : m = j
        · subst hmj
          exact (hm ⟨by omega, ha⟩).elim
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          rw [r4 (ent m) hne]
          have hnot : ¬ (m < j ∧ ent m ∈ σ t) := by
            intro hmj
            exact hm ⟨by omega, hmj.2⟩
          exact h2 m hn hnot
      · intro m hn hm
        by_cases hmj : m = j
        · subst hmj
          omega
        · have hne : ent (ι := ι) m ≠ ent (ι := ι) j :=
            ent_ne_of_ne (ι := ι) hn hjN hmj
          rw [r5 (ent m) hne]
          exact h3 m hn (by omega)
      · rw [r3, h4]
    · rw [slotEvent_idle σ t 2 j ha]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hn hm ham
        have hmj : m ≠ j := by
          intro hmj'
          subst hmj'
          exact ha ham
        have hm' : m < j := by omega
        exact h1 m hn hm' ham
      · intro m hn hm
        have hnot : ¬ (m < j ∧ ent m ∈ σ t) := by
          intro hmj
          exact hm ⟨by omega, hmj.2⟩
        exact h2 m hn hnot
      · intro m hn hm
        exact h3 m hn (by omega)
      · exact h4

end Phases

/-- The state after the events at the times `base, base + 1, …`, when the
adversary's choice is the same at each of them, is the state obtained by
running the list of those events. -/
theorem AsyncExecution.runFrom_phase {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) (base : ℕ) (j : ℕ) (a : sys.Adv) (f : ℕ → Event ι)
    (hadv : ∀ k, k < j → e.adv (base + k) = a)
    (hevs : ∀ k, k < j → e.ev (base + k) = f k) :
    e.runFrom base j = (e.state base).runList alg a ((List.range j).map f) := by
  induction j with
  | zero => simp [AsyncExecution.runFrom, AState.runList]
  | succ j ih =>
    have hstep : e.runFrom base (j + 1)
        = (e.runFrom base j).run alg (e.adv (base + j)) (e.ev (base + j)) := rfl
    rw [hstep, ih (fun k hk => hadv k (by omega)) (fun k hk => hevs k (by omega))]
    rw [List.range_succ, List.map_append, AState.runList_append]
    have h1 : e.adv (base + j) = a := hadv j (by omega)
    have h2 : e.ev (base + j) = f j := hevs j (by omega)
    rw [h1, h2]
    simp [AState.runList]

/-! ## The fair trace of a run -/

/-- The **fair trace** of a run: the configurations of the run are, at the round
boundaries, the configurations of a **fair** asynchronous execution.  This is the
semantics that the `async` value of the *scheduler* axis asks for, and it is the
condition that the assemblers write: `PlaneAsync.holdsRun`
(`Assemble/Plane.lean`), `MatterAsync.holdsRun` (`Assemble/Matter.lean`),
`AsyncRun` (`Assemble/GraphRobots.lean`) and `GraphAgentAsync.holdsRun`
(`Assemble/GraphAgents.lean`).

The algorithm is an argument, because the asynchronous execution is one *of* that
algorithm; the configurations are an argument, because a run may be an ordinary
execution or a relaxed one.

The fairness of the *round schedule* is a **separate** condition -- it is what
rules out the *frozen* execution, in which nobody is ever activated -- so it is
not part of this predicate. -/
def IsFairTrace {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    (alg : Algorithm sys S) (conf : ℕ → Configuration sys S) : Prop :=
  ∃ (ae : AsyncExecution sys alg),
    ae.Fair ∧ (∀ t, (ae.state (roundStart (ι := ι) t)).conf = conf t)

/-! ## The round-robin events -/

/-- The **round-robin** event generator: the events alternate *Look*, *Compute* and
*Move*, entity by entity, so that the entity `i` acts in the rounds
`i, i + n, i + 2n, …`.  It is the event sequence of the sanity instances: every
entity acts, and the execution is fair.  The assemblers write it twice
(`planeAsyncEvents` and `matterAsyncEvents`); this is the one copy. -/
def roundRobin (n : ℕ) (hn : 0 < n) : ℕ → Event (Fin n) :=
  fun t => match t % 3 with
    | 0 => .look ⟨(t / 3) % n, Nat.mod_lt _ hn⟩
    | 1 => .compute ⟨(t / 3) % n, Nat.mod_lt _ hn⟩
    | _ => .move ⟨(t / 3) % n, Nat.mod_lt _ hn⟩

/-- The entity `i` **looks** at the event `3 * m`. -/
theorem roundRobin_look {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : roundRobin n hn (3 * m) = .look i := by
  have hmod : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp only [roundRobin, hmod, hdiv, hm]

/-- The entity `i` **computes** at the event `3 * m + 1`. -/
theorem roundRobin_compute {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : roundRobin n hn (3 * m + 1) = .compute i := by
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp only [roundRobin, hmod, hdiv, hm]

/-- The entity `i` **moves** at the event `3 * m + 2`. -/
theorem roundRobin_move {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : roundRobin n hn (3 * m + 2) = .move i := by
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp only [roundRobin, hmod, hdiv, hm]

/-- The entity `i` **acts infinitely often** in the round-robin events: it looks,
computes and moves at infinitely many events. -/
theorem roundRobin_acts_often {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∀ T, ∃ t ≥ T, roundRobin n hn t = .look i) ∧
      (∀ T, ∃ t ≥ T, roundRobin n hn t = .compute i) ∧
      (∀ T, ∃ t ≥ T, roundRobin n hn t = .move i) := by
  have hil : i.val < n := i.isLt
  have hk1 : 1 ≤ n := by omega
  have hstep : ∀ T : ℕ, ∃ m : ℕ, T ≤ m ∧ m % n = i.val := by
    intro T
    have h2 : T ≤ n * T := by
      have := Nat.mul_le_mul_right T hk1
      simpa using this
    have h3 : T ≤ i.val + T * n := by linarith
    refine ⟨i.val + T * n, by linarith, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m, by omega, roundRobin_look hn i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 1, by omega, roundRobin_compute hn i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 2, by omega, roundRobin_move hn i m hm'⟩

end MobilityMatters.Common.Async

/-! ## The bridge: the rounds are special cases of the asynchronous model -/

namespace MobilityMatters.Common

open Async
open MobilityMatters.Schedule

/-- The **asynchronous expansion** of a round execution: the same configurations,
the same adversary's choices, and the events of the expansion.

The expansion turns every round into three phases -- the *Look*s, then the
*Compute*s, then the *Move*s -- so that the round keeps its atomicity, and it
gives every entity of the round three events.  The configuration of the
expansion at the end of a round is the configuration the round engine produces
(`Execution.toAsync_round`). -/
noncomputable def Execution.toAsync {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) : Async.AsyncExecution sys alg where
  c₀ := e.conf 0
  ev := fun s => Async.expandEvent e.sched s
  adv := fun s => e.adv (s / Async.roundLength (ι := ι))

section Bridge

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Classical

/-- The number of events of a round is positive. -/
theorem roundLength_pos {ι : Type*} [Fintype ι] [Nonempty ι] : 0 < roundLength (ι := ι) := by
  simp [roundLength, N, Fintype.card_pos]

/-- The **slot** of the time `roundStart t + j` in its round is `j`. -/
theorem roundStart_mod {ι : Type*} [Fintype ι] [Nonempty ι] (t j : ℕ)
    (hj : j < roundLength (ι := ι)) :
    (roundStart (ι := ι) t + j) % roundLength (ι := ι) = j := by
  unfold roundStart
  rw [show roundLength (ι := ι) * t + j = j + roundLength (ι := ι) * t by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The **round** of the time `roundStart t + j` is `t`. -/
theorem roundStart_div {ι : Type*} [Fintype ι] [Nonempty ι] (t j : ℕ)
    (hj : j < roundLength (ι := ι)) :
    (roundStart (ι := ι) t + j) / roundLength (ι := ι) = t := by
  unfold roundStart
  rw [show roundLength (ι := ι) * t + j = j + roundLength (ι := ι) * t by omega,
    Nat.add_mul_div_left j t (roundLength_pos (ι := ι)), Nat.div_eq_of_lt hj]
  omega

/-- The event at the time `roundStart t + j` is the *Look* of the entity `ent j`
in the round `t`. -/
theorem expandEvent_round_look {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t j : ℕ) (hj : j < N (ι := ι)) :
    expandEvent σ (roundStart (ι := ι) t + j) = slotEvent σ t 0 j := by
  have hlt : j < roundLength (ι := ι) := by simp [roundLength]; omega
  rw [expandEvent, roundStart_div (ι := ι) t j hlt, roundStart_mod (ι := ι) t j hlt]
  simp [hj]

/-- The event at the time `roundStart t + N + j` is the *Compute* of the entity
`ent j` in the round `t`. -/
theorem expandEvent_round_compute {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t j : ℕ) (hj : j < N (ι := ι)) :
    expandEvent σ (roundStart (ι := ι) t + N (ι := ι) + j) = slotEvent σ t 1 j := by
  have hlt : N (ι := ι) + j < roundLength (ι := ι) := by simp [roundLength]; omega
  rw [show roundStart (ι := ι) t + N (ι := ι) + j = roundStart (ι := ι) t + (N (ι := ι) + j)
      by omega]
  rw [expandEvent, roundStart_div (ι := ι) t (N (ι := ι) + j) hlt,
    roundStart_mod (ι := ι) t (N (ι := ι) + j) hlt]
  have h1 : ¬ (N (ι := ι) + j < N (ι := ι)) := by omega
  have h2 : N (ι := ι) + j < 2 * N (ι := ι) := by omega
  rw [ite_eq_right h1, ite_eq_left h2]
  congr 1
  omega

/-- The event at the time `roundStart t + 2 * N + j` is the *Move* of the entity
`ent j` in the round `t`. -/
theorem expandEvent_round_move {ι : Type*} [Fintype ι] [Nonempty ι] (σ : RoundSchedule ι)
    (t j : ℕ) (hj : j < N (ι := ι)) :
    expandEvent σ (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + j) = slotEvent σ t 2 j := by
  have hlt : N (ι := ι) + N (ι := ι) + j < roundLength (ι := ι) := by
    simp [roundLength]; omega
  rw [show roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + j
      = roundStart (ι := ι) t + (N (ι := ι) + N (ι := ι) + j) by omega]
  rw [expandEvent, roundStart_div (ι := ι) t (N (ι := ι) + N (ι := ι) + j) hlt,
    roundStart_mod (ι := ι) t (N (ι := ι) + N (ι := ι) + j) hlt]
  have h1 : ¬ (N (ι := ι) + N (ι := ι) + j < N (ι := ι)) := by omega
  have h2 : ¬ (N (ι := ι) + N (ι := ι) + j < 2 * N (ι := ι)) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  congr 1
  omega

/-- The **entity `i`** is the entity `ent m` of the enumeration, for some
`m < N`. -/
theorem exists_ent {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    ∃ m, m < N (ι := ι) ∧ ent (ι := ι) m = i :=
  ⟨idx i, idx_lt i, ent_idx i⟩

/-- **The bridge.**  The asynchronous expansion of a round execution has, at the
end of every round, the configuration the round engine produces. -/
theorem Execution.toAsync_round {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (t : ℕ) (c : Configuration sys S)
    (hc : (e.toAsync.state (roundStart (ι := ι) t)).conf = c) :
    (e.toAsync.state (roundStart (ι := ι) (t + 1))).conf
      = step sys alg (e.sched t) (e.adv t) c := by
  have h1 : roundStart (ι := ι) (t + 1) = roundStart (ι := ι) t + roundLength (ι := ι) := by
    unfold roundStart
    rw [Nat.mul_succ]
  have h2 : roundLength (ι := ι) = N (ι := ι) + N (ι := ι) + N (ι := ι) := by
    unfold roundLength
    omega
  have hbase : roundStart (ι := ι) (t + 1)
      = roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + N (ι := ι) := by
    rw [h1, h2]
    omega
  -- the state at the beginning of the round
  set s₀ : AState sys S := e.toAsync.state (roundStart (ι := ι) t) with hs₀
  have hs₀conf : s₀.conf = c := hc
  -- the adversary's choice is the same at every event of the round
  have hadv : ∀ k, k < roundLength (ι := ι) →
      e.toAsync.adv (roundStart (ι := ι) t + k) = e.adv t := by
    intro k hk
    simp [Execution.toAsync, roundStart_div (ι := ι) t k hk]
  -- the state after the look phase
  have hlook : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι))
      = phaseUpTo (ι := ι) alg (e.adv t) e.sched t 0 s₀ (N (ι := ι)) := by
    have hrun : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι))
        = e.toAsync.runFrom (roundStart (ι := ι) t) (N (ι := ι)) :=
      e.toAsync.state_eq_runFrom (roundStart (ι := ι) t) (N (ι := ι))
    have hphase : e.toAsync.runFrom (roundStart (ι := ι) t) (N (ι := ι))
        = s₀.runList alg (e.adv t)
            ((List.range (N (ι := ι))).map fun k => slotEvent e.sched t 0 k) := by
      refine e.toAsync.runFrom_phase (roundStart (ι := ι) t) (N (ι := ι)) (e.adv t)
        (fun k => slotEvent e.sched t 0 k) ?_ ?_
      · intro k hk
        exact hadv k (by simp [roundLength]; omega)
      · intro k hk
        rw [Execution.toAsync]
        exact expandEvent_round_look e.sched t k hk
    rw [hrun, hphase]
    rfl
  -- the state after the compute phase
  have hcomp : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι))
      = phaseUpTo (ι := ι) alg (e.adv t) e.sched t 1
          (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι))) (N (ι := ι)) := by
    have hrun : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι))
        = e.toAsync.runFrom (roundStart (ι := ι) t + N (ι := ι)) (N (ι := ι)) :=
      e.toAsync.state_eq_runFrom (roundStart (ι := ι) t + N (ι := ι)) (N (ι := ι))
    have hphase : e.toAsync.runFrom (roundStart (ι := ι) t + N (ι := ι)) (N (ι := ι))
        = (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι))).runList alg (e.adv t)
            ((List.range (N (ι := ι))).map fun k => slotEvent e.sched t 1 k) := by
      refine e.toAsync.runFrom_phase (roundStart (ι := ι) t + N (ι := ι)) (N (ι := ι)) (e.adv t)
        (fun k => slotEvent e.sched t 1 k) ?_ ?_
      · intro k hk
        simpa [Nat.add_assoc] using hadv (N (ι := ι) + k) (by simp [roundLength]; omega)
      · intro k hk
        rw [Execution.toAsync]
        exact expandEvent_round_compute e.sched t k hk
    rw [hrun, hphase]
    rfl
  -- the state after the move phase
  have hmove : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + N (ι := ι))
      = phaseUpTo (ι := ι) alg (e.adv t) e.sched t 2
          (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι))) (N (ι := ι)) := by
    have hrun : e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + N (ι := ι))
        = e.toAsync.runFrom (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι)) (N (ι := ι)) :=
      e.toAsync.state_eq_runFrom (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι)) (N (ι := ι))
    have hphase : e.toAsync.runFrom (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι)) (N (ι := ι))
        = (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι))).runList alg (e.adv t)
            ((List.range (N (ι := ι))).map fun k => slotEvent e.sched t 2 k) := by
      refine e.toAsync.runFrom_phase (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι)) (N (ι := ι))
        (e.adv t) (fun k => slotEvent e.sched t 2 k) ?_ ?_
      · intro k hk
        simpa [Nat.add_assoc] using
          hadv (N (ι := ι) + N (ι := ι) + k) (by simp [roundLength]; omega)
      · intro k hk
        rw [Execution.toAsync]
        exact expandEvent_round_move e.sched t k hk
    rw [hrun, hphase]
    rfl
  -- the three phases
  obtain ⟨hlookconf, hlookrest⟩ :=
    phaseUpTo_look (ι := ι) alg (e.adv t) e.sched t s₀ c hs₀conf (N (ι := ι)) (by simp [N])
  rw [hlook.symm] at hlookconf hlookrest
  obtain ⟨hcomp1, hcomp2, hcomp3, hcomp4, hcomp5⟩ :=
    phaseUpTo_compute (ι := ι) alg (e.adv t) e.sched t
      (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι))) c hlookconf
      (fun m hm ham => (hlookrest m hm ham).1) (N (ι := ι)) (by simp [N])
  rw [hcomp.symm] at hcomp1 hcomp2 hcomp3 hcomp4 hcomp5
  obtain ⟨hmove1, hmove2, hmove3, hmove4⟩ :=
    phaseUpTo_move (ι := ι) alg (e.adv t) e.sched t
      (e.toAsync.state (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι))) c
      (fun m hm ham => by
        rw [hcomp5]
        exact (hlookrest m hm ham).2)
      (fun m hm ham => hcomp3 m (by omega) hm ham)
      (fun m hm ham => hcomp1 m (by omega) hm ham)
      (N (ι := ι)) (by simp [N])
  rw [hmove.symm] at hmove1 hmove2
  -- the configuration at the end of the round
  rw [hbase]
  funext i
  obtain ⟨m, hm, hmi⟩ := exists_ent i
  subst hmi
  by_cases hi : ent (ι := ι) m ∈ e.sched t
  · rw [hmove1 m (by omega) (by omega) hi]
    rw [step_eq_movedAt alg (e.sched t) (e.adv t) c (ent (ι := ι) m) hi]
  · rw [hmove2 m (by omega) (by intro h; exact hi h.2)]
    rw [hcomp2 m (by omega) (by intro h; exact hi h.2)]
    simp [step, hi]

/-- The **round** of the expansion contains at least as many events as the round
number: the time `roundStart t` is at least `t`. -/
theorem roundStart_ge {ι : Type*} [Fintype ι] [Nonempty ι] (t : ℕ) :
    t ≤ roundStart (ι := ι) t := by
  have hcard : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hpos : 0 < roundLength (ι := ι) := by
    simp only [roundLength, N]
    omega
  have h := Nat.le_mul_of_pos_left t hpos
  simpa [roundStart] using h

/-- The asynchronous expansion of a round execution has, at the end of every
round, the configuration of the round execution. -/
theorem Execution.toAsync_conf {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) :
    ∀ t, (e.toAsync.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1) := by
  intro t
  induction t with
  | zero =>
    have h0 : (e.toAsync.state (roundStart (ι := ι) 0)).conf = e.conf 0 := by
      simp [Execution.toAsync, AsyncExecution.state, roundStart]
    have h := e.toAsync_round 0 (e.conf 0) h0
    rw [← e.step_eq 0] at h
    exact h
  | succ t ih =>
    have h0 : (e.toAsync.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1) := ih
    have h := e.toAsync_round (t + 1) (e.conf (t + 1)) h0
    rw [← e.step_eq (t + 1)] at h
    exact h

/-- The **fairness** of the expansion: an expansion of a **fair** round schedule
is a fair asynchronous execution -- every entity completes infinitely many
cycles.  This is what rules out the *frozen* execution, in which no entity is
ever activated. -/
theorem Execution.toAsync_fair {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) (h : e.sched.Fair) :
    e.toAsync.Fair := by
  intro i
  have hlook : ∀ t, ent (ι := ι) (idx i) ∈ e.sched t →
      e.toAsync.ev (roundStart (ι := ι) t + idx i) = .look i := by
    intro t ht
    change expandEvent e.sched (roundStart (ι := ι) t + idx i) = .look i
    rw [expandEvent_round_look e.sched t (idx i) (idx_lt i)]
    rw [slotEvent_look e.sched t (idx i) (by simpa [ent_idx] using ht)]
    rw [ent_idx i]
  have hcompute : ∀ t, ent (ι := ι) (idx i) ∈ e.sched t →
      e.toAsync.ev (roundStart (ι := ι) t + N (ι := ι) + idx i) = .compute i := by
    intro t ht
    change expandEvent e.sched (roundStart (ι := ι) t + N (ι := ι) + idx i) = .compute i
    rw [expandEvent_round_compute e.sched t (idx i) (idx_lt i)]
    rw [slotEvent_compute e.sched t (idx i) (by simpa [ent_idx] using ht)]
    rw [ent_idx i]
  have hmove : ∀ t, ent (ι := ι) (idx i) ∈ e.sched t →
      e.toAsync.ev (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + idx i) = .move i := by
    intro t ht
    change expandEvent e.sched (roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + idx i) = .move i
    rw [expandEvent_round_move e.sched t (idx i) (idx_lt i)]
    rw [slotEvent_move e.sched t (idx i) (by simpa [ent_idx] using ht)]
    rw [ent_idx i]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨t, ht, hi⟩ := h i T
    refine ⟨roundStart (ι := ι) t + idx i, ?_, hlook t (by simpa [ent_idx] using hi)⟩
    have hge : T ≤ roundStart (ι := ι) t := by
      have := roundStart_ge (ι := ι) t
      omega
    omega
  · intro T
    obtain ⟨t, ht, hi⟩ := h i T
    refine ⟨roundStart (ι := ι) t + N (ι := ι) + idx i, ?_,
      hcompute t (by simpa [ent_idx] using hi)⟩
    have hge : T ≤ roundStart (ι := ι) t := by
      have := roundStart_ge (ι := ι) t
      omega
    omega
  · intro T
    obtain ⟨t, ht, hi⟩ := h i T
    refine ⟨roundStart (ι := ι) t + N (ι := ι) + N (ι := ι) + idx i, ?_,
      hmove t (by simpa [ent_idx] using hi)⟩
    have hge : T ≤ roundStart (ι := ι) t := by
      have := roundStart_ge (ι := ι) t
      omega
    omega

/-- **FSYNC is a special case of ASYNC.**  A fully synchronous execution is an
asynchronous one: its expansion is a fair asynchronous execution, and the
expansion has **the same configurations** as the round execution.

This is the inclusion between the values of the *scheduler* axis that the
assemblers need: an algorithm that works under ASYNC works under FSYNC, and
the other way round for the configurations. -/
theorem Execution.fsync_is_async {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) (h : IsFSync e.sched) :
    e.toAsync.Fair ∧ (∀ t, (e.toAsync.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1)) := by
  have h' : IsSSync e.sched := h.isSSync
  refine ⟨e.toAsync_fair ?_, e.toAsync_conf⟩
  intro a t
  obtain ⟨t', ht', ha'⟩ := h'.2 a t
  exact ⟨t', ht', by simpa [h t'] using ha'⟩

/-- **SSYNC is a special case of ASYNC.**  A semi-synchronous execution is an
asynchronous one: its expansion is a fair asynchronous execution, and the
expansion has **the same configurations** as the round execution. -/
theorem Execution.ssync_is_async {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) (h : IsSSync e.sched) :
    e.toAsync.Fair ∧ (∀ t, (e.toAsync.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1)) :=
  ⟨e.toAsync_fair h.2, e.toAsync_conf⟩

/-- **A fair round execution is the trace of a fair asynchronous execution**: the
asynchronous expansion of the execution is fair -- every entity completes
infinitely many cycles (`Execution.toAsync_fair`) -- and it has the same
configurations at the round boundaries (`Execution.toAsync_conf`).

This is the bridge the `async` value of the scheduler axis uses, in the shared
form: the round-based executions that the model admits are the ones the
asynchronous model admits. -/
theorem Execution.isFairTrace {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) (h : e.sched.Fair) :
    IsFairTrace alg e.conf := by
  refine ⟨e.toAsync, e.toAsync_fair h, ?_⟩
  intro t
  cases t with
  | zero => simp [Execution.toAsync, AsyncExecution.state, roundStart]
  | succ t => exact e.toAsync_conf t

end Bridge

end MobilityMatters.Common
