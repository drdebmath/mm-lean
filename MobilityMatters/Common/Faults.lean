module

public import MobilityMatters.Common.Round

@[expose] public section

/-!
# Faults over executions

The **faults** axis of the survey says how much the team of entities may misbehave.
In the model of mobile agents on graphs (`mobile-agents-on-graphs/faults`) it has four
values, listed here from the weakest assumption to the strongest one:

* `strong-byzantine` (level 0): up to `f` entities behave arbitrarily and may **forge**
  identifiers: a strongly Byzantine agent "can choose an arbitrary port when it moves
  and it can convey arbitrary information to other agents" [Dieudonne2014Mischief], §1.2;
* `weak-byzantine` (level 1): up to `f` entities behave arbitrarily, but always report
  their own true identifier: a weakly Byzantine agent can do the same "except changing
  its label" [Dieudonne2014Mischief], §1.2;
* `crash` (level 2): up to `f` entities may **stop forever** at an adversarially chosen
  time; a crashed entity stays at its node and never acts again [Pelc2018Crash], §1.2,
  [Chand2023FaultTolerant], §2;
* `none` (level 3): every entity follows the algorithm forever.

This file fixes these notions once and for all, over the Look-Compute-Move engine of
`Common/Round.lean`, so that every domain -- plane, graphs, matter -- can import them.

The device is the **relaxed execution**: the data of an `Execution` (the sequence of
configurations, the round schedule, the adversary's per-round choices) with the
requirement that the configurations be produced by `step` *relaxed*: that requirement is
imposed only at the correct entities, the faulty ones are free.  The four fault models
are then predicates on relaxed executions, and the fault hierarchy is the chain of
inclusions between them: no faults is crash, crash is (weak, hence strong) Byzantine.

Two conventions are worth recording.

* A crashed entity **stays** at its node, with its light and its memory frozen, and it
  remains visible to the other entities: this is the convention of the crash-tolerant
  ring-exploration results, where "crashed robots stay visible and look exactly like
  correct ones" [Ooshita2024Crash].  The variant in which a crashed entity *vanishes*
  [Chand2023FaultTolerant] is not representable in the engine of `Common/Round.lean`,
  whose set of entities is fixed.
* The schedule of a crash execution may still name a crashed entity -- under FSYNC it
  names all of them -- but a dead entity does not act: the *live* entities of a round
  are the ones the schedule activates, minus the ones that have already crashed.

[Dieudonne2014Mischief]: https://doi.org/10.1145/2629656
[Pelc2018Crash]: https://arxiv.org/abs/1704.08880
[Chand2023FaultTolerant]: https://arxiv.org/abs/2211.12451
-/

namespace MobilityMatters.Common

open AtlasAxis
open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The relaxed execution

The **relaxed execution** -- the run type of the faulty models -- is defined in
`Common/Round.lean`, next to the engine it relaxes: see
`MobilityMatters.Common.RelaxedExecution` there.  It is the data of an
`Execution` -- the sequence of configurations, the round schedule and the
adversary's per-round choices -- with the requirement that the configurations be
produced by `step` *relaxed*: that requirement is imposed only at the correct
entities, the faulty ones are free.  The four fault models below are predicates
on relaxed executions, and the fault hierarchy is the chain of inclusions between
them: no faults is crash, crash is (weak, hence strong) Byzantine. -/

/-- **No faults**: every entity follows the algorithm in every round. -/
def NoFaults {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) : Prop :=
  ∀ t i, e.FollowsStep t i

/-- An ordinary execution is fault-free: every entity follows the algorithm in every
round. -/
theorem Execution.noFaults {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : NoFaults e.toRelaxed := by
  intro t i
  have h := congrFun (e.step_eq t) i
  simpa only [RelaxedExecution.FollowsStep, Execution.toRelaxed] using h

/-- A fault-free relaxed execution is an ordinary execution. -/
def NoFaults.toExecution {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (h : NoFaults e) : Execution sys alg :=
  e.toExecution h

/-! ## The fault models -/

/-- A set `F` of entities holds **at most `f` faulty entities**.  The finiteness is
part of the statement: `Set.ncard` is `0` on an infinite set, so the bound alone would
not say that the set is small. -/
def AtMostFaulty (f : ℕ) (F : Set ι) : Prop :=
  F.Finite ∧ F.ncard ≤ f

/-- The set of faulty entities of a fault-free execution is empty and small. -/
theorem AtMostFaulty.empty (f : ℕ) : AtMostFaulty f (∅ : Set ι) :=
  ⟨Set.finite_empty, by simp⟩

/-- **Byzantine faults**: at most `f` entities are faulty.  In every round the position,
the light and the memory of a faulty entity are arbitrary -- the adversary may place
it anywhere -- while the correct entities follow the algorithm.  This is the model of
a Byzantine agent, which "can choose an arbitrary port when it moves" and "can convey
arbitrary information to other agents" [Dieudonne2014Mischief], §1.2. -/
def Byzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) : Prop :=
  ∃ F : Set ι, AtMostFaulty f F ∧ ∀ t i, i ∉ F → e.FollowsStep t i

/-- **Weak Byzantine faults**: the faulty entities behave arbitrarily, but they always
report their own true identifier: a weakly Byzantine agent can do everything a strongly
Byzantine one can do, "except changing its label" [Dieudonne2014Mischief], §1.2.

The identifiers are data of the model, not of the engine: `id i` is the true identifier
of the entity `i` and `reported t i` is the one it claims in round `t`.  The Common
layer has no notion of identifiers, so they are given as parameters; the domain layer
of mobile agents on graphs instantiates them with the labels of the agents. -/
def WeakByzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S} {L : Type*}
    (f : ℕ) (id : ι → L) (reported : ℕ → ι → L) (e : RelaxedExecution sys alg) : Prop :=
  ∃ F : Set ι, AtMostFaulty f F ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
    (∀ t i, reported t i = id i)

/-- **Strong Byzantine faults**: the faulty entities behave arbitrarily and may forge
identifiers; the correct entities still report their own identifier.  The two
Byzantine levels "differ only in whether the faulty agent may forge its label"
[Dieudonne2014Mischief], §1.2. -/
def StrongByzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S} {L : Type*}
    (f : ℕ) (id : ι → L) (reported : ℕ → ι → L) (e : RelaxedExecution sys alg) : Prop :=
  ∃ F : Set ι, AtMostFaulty f F ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
    (∀ t i, i ∉ F → reported t i = id i)

/-- The entity `i` **crashes** in round `tc` of the relaxed execution `e`: it follows
the algorithm until that round, and from that round on it never changes again -- it
stays at its node, with its light and its memory frozen, and it remains visible to the
other entities [Ooshita2024Crash]. -/
def CrashesAt {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (i : ι) (tc : ℕ) : Prop :=
  (∀ t, t < tc → e.FollowsStep t i) ∧
  (∀ t, tc ≤ t → e.conf (t + 1) i = e.conf t i)

/-- The **live** entities of round `t`: those the schedule activates, minus the ones
that have already crashed.  A crashed entity is dead: the scheduler may name it -- under
FSYNC it names every entity -- but it does not act any more. -/
def Live {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (F : Set ι) (tc : ι → ℕ) (t : ℕ) : Set ι :=
  e.sched t \ {i | i ∈ F ∧ tc i ≤ t}

/-- The **crash data** of a relaxed execution: which entities crash, when they crash,
and the two conditions that make this a crash execution. -/
structure CrashData {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) where
  /-- The entities that crash. -/
  crashed : Set ι
  /-- The round at which the entity `i` crashes. -/
  crashAt : ι → ℕ
  /-- The correct entities follow the algorithm in every round. -/
  correct : ∀ t i, i ∉ crashed → e.FollowsStep t i
  /-- The crashed entities follow the algorithm until they crash, and are frozen
  afterwards. -/
  crashes : ∀ i ∈ crashed, CrashesAt e i (crashAt i)

/-- **Crash faults**: at most `f` entities crash.  Each of them follows the algorithm
until an adversarially chosen round, at which it stops forever: it stays at its node
and never acts again [Pelc2018Crash], §1.2, [Chand2023FaultTolerant], §2.  The
correct entities follow the algorithm forever. -/
def CrashFaults {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) : Prop :=
  ∃ d : CrashData e, AtMostFaulty f d.crashed

/-- **Crash at start**: the faulty entities crash before the very first round: they
never act at all, and they stay where they are, visible to the others. -/
def CrashAtStart {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (f : ℕ) (e : RelaxedExecution sys alg) : Prop :=
  ∃ d : CrashData e, AtMostFaulty f d.crashed ∧ ∀ i ∈ d.crashed, d.crashAt i = 0

/-! ## The crash data, read off -/

/-- The set of entities that crash, together with the conditions of a crash
execution. -/
theorem CrashFaults.crashed {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : CrashFaults f e) :
    ∃ d : CrashData e, AtMostFaulty f d.crashed ∧
      (∀ t i, i ∉ d.crashed → e.FollowsStep t i) ∧
      (∀ i ∈ d.crashed, CrashesAt e i (d.crashAt i)) := by
  obtain ⟨d, hF⟩ := h
  exact ⟨d, hF, d.correct, d.crashes⟩

/-- A crashed entity follows the algorithm until it crashes. -/
theorem CrashData.follows_before {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e : RelaxedExecution sys alg} (d : CrashData e) {i : ι} (hi : i ∈ d.crashed)
    {t : ℕ} (ht : t < d.crashAt i) : e.FollowsStep t i :=
  (d.crashes i hi).1 t ht

/-- A crashed entity never changes after its crash: it stays at its node, with its
light and its memory frozen. -/
theorem CrashData.frozen_from {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e : RelaxedExecution sys alg} (d : CrashData e) {i : ι} (hi : i ∈ d.crashed)
    {t : ℕ} (ht : d.crashAt i ≤ t) : e.conf (t + 1) i = e.conf t i :=
  (d.crashes i hi).2 t ht

/-- **A crashed entity is never activated again.**  From the round of its crash on, the
entity is dead: it is not among the live entities, so it performs no Look-Compute-Move
cycle. -/
theorem CrashData.not_activated {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e : RelaxedExecution sys alg} (d : CrashData e) {i : ι} (hi : i ∈ d.crashed)
    {t : ℕ} (ht : d.crashAt i ≤ t) : i ∉ Live e d.crashed d.crashAt t := by
  simp [Live, hi, ht]

/-- A correct entity is activated exactly when the schedule says so. -/
theorem CrashData.activated {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e : RelaxedExecution sys alg} (d : CrashData e) {i : ι} (hi : i ∉ d.crashed)
    {t : ℕ} (hs : i ∈ e.sched t) : i ∈ Live e d.crashed d.crashAt t := by
  simp [Live, hs, hi]

/-- An entity that crashes at the start stays where it is for the whole execution. -/
theorem CrashAtStart.frozen {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : CrashAtStart f e) :
    ∃ F : Set ι, AtMostFaulty f F ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      (∀ i ∈ F, ∀ t, e.conf (t + 1) i = e.conf t i) := by
  obtain ⟨d, hF, hzero⟩ := h
  refine ⟨d.crashed, hF, d.correct, ?_⟩
  intro i hi t
  exact d.frozen_from hi (by rw [hzero i hi]; omega)

/-! ## The fault hierarchy -/

/-- **No faults is crash with no crashed entity.**  A fault-free execution is a crash
execution in which the set of crashed entities is empty: no entity ever stops, and
every entity follows the algorithm forever. -/
theorem NoFaults.crash {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : NoFaults e) : CrashFaults f e := by
  refine ⟨{ crashed := ∅, crashAt := fun _ => 0, correct := ?_, crashes := ?_ }, ?_⟩
  · intro t i _
    exact h t i
  · intro i hi
    exact absurd hi (fun h => (Set.mem_empty_iff_false i).mp h)
  · exact AtMostFaulty.empty f

/-- **A fault-free execution is a crash execution with no crashed entity.**  This is
the fault-free case of `NoFaults.crash`, read on an ordinary execution. -/
theorem Execution.isCrash {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    (e : Execution sys alg) : CrashFaults f e.toRelaxed :=
  (e.noFaults.crash)

/-- **A fault-free execution crashes no entity.**  The crash data of a fault-free
execution has an empty set of crashed entities: `F = ∅`. -/
theorem NoFaults.noCrash {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : NoFaults e) :
    ∃ d : CrashData e, d.crashed = ∅ ∧ AtMostFaulty f d.crashed := by
  refine ⟨{ crashed := ∅, crashAt := fun _ => 0, correct := ?_, crashes := ?_ }, rfl, ?_⟩
  · intro t i _
    exact h t i
  · intro i hi
    exact absurd hi (fun h' => (Set.mem_empty_iff_false i).mp h')
  · exact AtMostFaulty.empty f

/-- **Crash is Byzantine.**  A crash execution is a Byzantine execution: the crashed
entities may do anything -- in particular they may move arbitrarily, which is more than
what a crash allows -- and the correct entities follow the algorithm. -/
theorem CrashFaults.byzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : CrashFaults f e) : Byzantine f e := by
  obtain ⟨d, hF⟩ := h
  exact ⟨d.crashed, hF, d.correct⟩

/-- **Crash at start is a special case of crash.** -/
theorem CrashAtStart.crash {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : CrashAtStart f e) : CrashFaults f e := by
  obtain ⟨d, hF, -⟩ := h
  exact ⟨d, hF⟩

/-- **Crash is weakly Byzantine**, provided the crashed entities still report their
true identifier when they are met: a crashed entity keeps its memory, and the survey
asks for the identifier of an agent it meets. -/
theorem CrashFaults.weakByzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {L : Type*} {f : ℕ} {e : RelaxedExecution sys alg} (h : CrashFaults f e)
    (id : ι → L) (reported : ℕ → ι → L) (hrep : ∀ t i, reported t i = id i) :
    WeakByzantine f id reported e := by
  obtain ⟨d, hF⟩ := h
  exact ⟨d.crashed, hF, d.correct, hrep⟩

/-- **Weak Byzantine faults are strong Byzantine faults.**  The two levels differ only
in whether the faulty agent may forge its label [Dieudonne2014Mischief], §1.2, so an
execution in which every agent reports its true identifier is one in which the faulty
agents may forge it. -/
theorem WeakByzantine.strongByzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {L : Type*} {f : ℕ} {e : RelaxedExecution sys alg} {id : ι → L}
    {reported : ℕ → ι → L} (h : WeakByzantine f id reported e) :
    StrongByzantine f id reported e := by
  obtain ⟨F, hF, hgood, hrep⟩ := h
  exact ⟨F, hF, hgood, fun t i _ => hrep t i⟩

/-- **Strong Byzantine faults are Byzantine faults.** -/
theorem StrongByzantine.byzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {L : Type*} {f : ℕ} {e : RelaxedExecution sys alg} {id : ι → L}
    {reported : ℕ → ι → L} (h : StrongByzantine f id reported e) : Byzantine f e := by
  obtain ⟨F, hF, hgood, -⟩ := h
  exact ⟨F, hF, hgood⟩

/-- **No faults is Byzantine**, being crash with no crashed entity. -/
theorem NoFaults.byzantine {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    {e : RelaxedExecution sys alg} (h : NoFaults e) : Byzantine f e :=
  h.crash.byzantine

/-! ## The faults axis -/

/-- The **faults** axis: how much the team of entities may misbehave.  The four values
are those of the `faults` axis of the model of mobile agents on graphs
(`mobile-agents-on-graphs/faults`), with the levels of the survey: the stronger the
assumption, the higher the level. -/
inductive Faults where
  /-- Up to `f` strong Byzantine entities: arbitrary behaviour, identifiers may be
  forged. -/
  | strongByzantine : Faults
  /-- Up to `f` weak Byzantine entities: arbitrary behaviour, but the true identifier
  is always reported. -/
  | weakByzantine : Faults
  /-- Up to `f` entities may crash: they stop forever at an adversarially chosen
  round. -/
  | crash : Faults
  /-- No faults: every entity follows the algorithm forever. -/
  | none : Faults
  deriving DecidableEq, Repr

instance : AtlasAxis Faults where
  level | .strongByzantine => 0 | .weakByzantine => 1 | .crash => 2 | .none => 3
  none := Faults.strongByzantine
  level_eq_zero_iff a := by cases a <;> simp

/-- What a value of the faults axis means for a relaxed execution. -/
def Faults.holds {sys : System ι} {S : Type*} {alg : Algorithm sys S} {L : Type*}
    (d : Faults) (f : ℕ) (id : ι → L) (reported : ℕ → ι → L)
    (e : RelaxedExecution sys alg) : Prop :=
  match d with
  | .strongByzantine => StrongByzantine f id reported e
  | .weakByzantine => WeakByzantine f id reported e
  | .crash => CrashFaults f e
  | .none => NoFaults e

/-- **The fault hierarchy is monotone.**  A stronger value of the axis assumes more,
so it is satisfied by fewer executions: no faults is crash, crash is weakly Byzantine,
and weakly Byzantine is strongly Byzantine.  The crash step uses the hypothesis that
the crashed entities still report their true identifier. -/
theorem Faults.monotone {sys : System ι} {S : Type*} {alg : Algorithm sys S} {L : Type*}
    (f : ℕ) (id : ι → L) (reported : ℕ → ι → L) (hrep : ∀ t i, reported t i = id i) :
    AtlasAxis.Monotone (fun d (e : RelaxedExecution sys alg) => Faults.holds d f id reported e) := by
  refine monotone_of_lt ?_
  intro a b hlt e he
  -- The six pairs of values with `level a < level b`; the ten other pairs are
  -- contradictory and are closed by `simp_all`.
  cases a <;> cases b <;> simp_all [AtlasAxis.level, Faults.holds]
  all_goals first
    | exact NoFaults.crash he
    | exact CrashFaults.weakByzantine he id reported hrep
    | exact WeakByzantine.strongByzantine he
    | exact WeakByzantine.strongByzantine (CrashFaults.weakByzantine he id reported hrep)
    | exact CrashFaults.weakByzantine (NoFaults.crash he) id reported hrep
    | exact WeakByzantine.strongByzantine
        (CrashFaults.weakByzantine (NoFaults.crash he) id reported hrep)

/-! ## The models are not vacuous -/

/-- The configurations of a **Byzantine execution**: in round `t` the faulty entities
are where the adversary put them, and the correct entities are where the engine `step`
puts them. -/
noncomputable def byzantineConf {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (F : Set ι) (sched : RoundSchedule ι) (adv : ℕ → sys.Adv)
    (pos : ℕ → ι → sys.Pos) (light : ℕ → ι → sys.Light) : ℕ → Configuration sys S :=
  open Classical in
  fun t => match t with
    | 0 => fun i => ((pos 0 i, light 0 i), alg.init)
    | t + 1 => fun i =>
        if i ∈ F then ((pos (t + 1) i, light (t + 1) i), alg.init)
        else step sys alg (sched t) (adv t)
          (byzantineConf (alg := alg) F sched adv pos light t) i

/-- The configurations of a **crash execution**: the entities of `F` follow the
algorithm until they crash at the round `tc`, and are frozen afterwards. -/
noncomputable def crashConf {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (F : Set ι) (tc : ι → ℕ) (sched : RoundSchedule ι) (adv : ℕ → sys.Adv)
    (pos : ℕ → ι → sys.Pos) (light : ℕ → ι → sys.Light) : ℕ → Configuration sys S :=
  open Classical in
  fun t => match t with
    | 0 => fun i => ((pos 0 i, light 0 i), alg.init)
    | t + 1 => fun i =>
        if i ∈ F then
          (if tc i ≤ t then crashConf (alg := alg) F tc sched adv pos light t i
           else step sys alg (sched t) (adv t)
             (crashConf (alg := alg) F tc sched adv pos light t) i)
        else step sys alg (sched t) (adv t)
          (crashConf (alg := alg) F tc sched adv pos light t) i

/-- **The adversary may place the faulty entities anywhere.**  Whatever the positions
and the lights of the faulty entities in every round, there is a relaxed execution in
which the correct entities follow the algorithm and the faulty ones are where the
adversary put them.  This is what makes the Byzantine model meaningful: the faulty
entities are unconstrained in *every* round, not only in some executions. -/
theorem byzantine_realisation {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {f : ℕ} (F : Set ι) (hF : AtMostFaulty f F) (sched : RoundSchedule ι)
    (adv : ℕ → sys.Adv) (pos : ℕ → ι → sys.Pos) (light : ℕ → ι → sys.Light) :
    ∃ e : RelaxedExecution sys alg, Byzantine f e ∧
      (∀ t i, i ∈ F → (e.conf t i).1 = (pos t i, light t i)) := by
  refine ⟨{ conf := byzantineConf (alg := alg) F sched adv pos light, sched := sched, adv := adv }, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨F, hF, ?_⟩
    intro t i hi
    show byzantineConf F sched adv pos light (t + 1) i
        = step sys alg (sched t) (adv t) (byzantineConf F sched adv pos light t) i
    simp only [byzantineConf]
    rw [ite_eq_right hi]
  · intro t i hi
    show (byzantineConf F sched adv pos light t i).1 = (pos t i, light t i)
    cases t with
    | zero => simp [byzantineConf]
    | succ t => simp [byzantineConf, hi]

/-- **Crash faults are realisable.**  Whatever the schedule, the set of entities that
crash and the round at which each of them crashes, there is a relaxed execution in
which exactly those entities crash at exactly those rounds, and the correct entities
follow the algorithm. -/
theorem crash_realisation {sys : System ι} {S : Type*} {alg : Algorithm sys S} {f : ℕ}
    (F : Set ι) (hF : AtMostFaulty f F) (tc : ι → ℕ) (sched : RoundSchedule ι)
    (adv : ℕ → sys.Adv) (pos : ℕ → ι → sys.Pos) (light : ℕ → ι → sys.Light) :
    ∃ e : RelaxedExecution sys alg, CrashFaults f e ∧
      (∀ i, e.conf 0 i = ((pos 0 i, light 0 i), alg.init)) := by
  refine ⟨{ conf := crashConf (alg := alg) F tc sched adv pos light, sched := sched, adv := adv }, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨{ crashed := F, crashAt := tc, correct := ?_, crashes := ?_ }, hF⟩
    · intro t i hi
      show crashConf F tc sched adv pos light (t + 1) i
          = step sys alg (sched t) (adv t) (crashConf F tc sched adv pos light t) i
      simp only [crashConf]
      rw [ite_eq_right hi]
    · intro i hi
      refine ⟨?_, ?_⟩
      · intro t ht
        show crashConf F tc sched adv pos light (t + 1) i
            = step sys alg (sched t) (adv t) (crashConf F tc sched adv pos light t) i
        simp only [crashConf]
        rw [ite_eq_left hi, ite_eq_right (by omega)]
      · intro t ht
        show crashConf F tc sched adv pos light (t + 1) i = crashConf F tc sched adv pos light t i
        simp only [crashConf]
        rw [ite_eq_left hi, ite_eq_left ht]
  · intro i
    show crashConf F tc sched adv pos light 0 i = ((pos 0 i, light 0 i), alg.init)
    simp [crashConf]

/-! ## A crash execution and a Byzantine execution of the toy system -/

/-- The configuration of the toy system in which the second robot crashes in round `0`:
it stays where it is, while the first one walks to the right. -/
def lineCrashConf (t : ℕ) : Configuration lineSystem ℕ := fun i =>
  if i = 0 then (((t : ℕ), ()), t) else (((0 : ℕ), ()), 0)

/-- A crash execution of the toy system: the second robot crashes in round `0` and the
first one walks to the right, as in the fault-free execution `lineExec`. -/
def lineCrashExec : RelaxedExecution lineSystem lineAlg where
  conf := lineCrashConf
  sched := fun _ => Set.univ
  adv := fun _ => ()

/-- The second robot of the toy system is the only one that crashes: it crashes in
round `0`, and the first one follows the algorithm in every round. -/
def lineCrashData : CrashData lineCrashExec where
  crashed := {1}
  crashAt := fun _ => 0
  correct := by
    intro t i hi
    have hlt : i.val < 2 := i.isLt
    have hne : i.val ≠ 1 := by
      intro hh
      apply hi
      apply Fin.ext
      exact hh
    have hzero : i = 0 := by
      apply Fin.ext
      omega
    subst hzero
    simp [lineCrashExec, lineCrashConf, RelaxedExecution.FollowsStep, step, lineSystem,
      lineAlg]
  crashes := by
    intro i hi
    have hone : i = 1 := Set.mem_singleton_iff.mp hi
    subst hone
    refine ⟨?_, ?_⟩
    · intro t ht
      omega
    · intro t _
      simp [lineCrashExec, lineCrashConf]

/-- One crashed robot is a small enough set of faulty entities. -/
theorem oneRobot_atMostFaulty (f : ℕ) (hf : 1 ≤ f) : AtMostFaulty f ({1} : Set (Fin 2)) := by
  refine ⟨Set.finite_singleton 1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.finite_singleton 1)]
  simp
  omega

/-- The crash execution of the toy system is a crash execution with one crashed robot. -/
theorem lineCrashExec_isCrash : CrashFaults 1 lineCrashExec :=
  ⟨lineCrashData, oneRobot_atMostFaulty 1 (by omega)⟩

/-- The crash execution of the toy system is a crash-at-start execution: the second
robot crashes before the very first round, so it never acts at all. -/
theorem lineCrashExec_isCrashAtStart : CrashAtStart 1 lineCrashExec :=
  ⟨lineCrashData, oneRobot_atMostFaulty 1 (by omega), fun _ _ => rfl⟩

/-- The configuration of the toy system in which the second robot is Byzantine: it
teleports to the right twice as fast, while the first one walks to the right as the
algorithm prescribes. -/
def lineByzConf (t : ℕ) : Configuration lineSystem ℕ := fun i =>
  if i = 0 then (((t : ℕ), ()), t) else (((2 * t, ()), 0))

/-- A Byzantine execution of the toy system: the second robot moves as it pleases. -/
def lineByzExec : RelaxedExecution lineSystem lineAlg where
  conf := lineByzConf
  sched := fun _ => Set.univ
  adv := fun _ => ()

/-- The Byzantine execution of the toy system is a Byzantine execution with one faulty
robot. -/
theorem lineByzExec_isByzantine : Byzantine 1 lineByzExec := by
  refine ⟨{1}, ?_, ?_⟩
  · exact oneRobot_atMostFaulty 1 (by omega)
  · intro t i hi
    have hlt : i.val < 2 := i.isLt
    have hne : i.val ≠ 1 := by
      intro hh
      apply hi
      apply Fin.ext
      exact hh
    have hzero : i = 0 := by
      apply Fin.ext
      omega
    subst hzero
    simp [lineByzExec, lineByzConf, RelaxedExecution.FollowsStep, step, lineSystem,
      lineAlg]

end MobilityMatters.Common
