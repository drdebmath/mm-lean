module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Formalization.Framework.Symmetricity
public import MobilityMatters.Survey.PatternSequences.Goal

@[expose] public section

/-!
# The sequence instance of the plane engine, and the assembler of `pattern-sequences`

Hub task 92 (contract notes 1-5, coordinator ruling 9 Dec 2026 14:3x: additive leaf module, no
edit of `Assemble/Plane/Core.lean`).  The plane engine's instance carries one pattern; this
module adds the **sequence instance** (`SeqInstance`), the **programs that read a sequence**
(`SeqProgram`, run by the engine through `SeqProgram.at : PlaneAlgo`), the **measures of the
sequence** `α(S)`, `min_i α(S_i)`, `μ(S)` as functions of the instance (not free model fields:
the defect of task 45), and the assembler `seqModel` from the parts of `Compose`.

The three variants (`lights-async`, `ssync-chirality`, `dancing-sequential`) are emitted by the
generator (`scripts/generate_models.py`, the coordinator's step 2b) as `seqModel axes goal parts
reading`; this file emits no model.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| [Das2020Luminous] §II-B p. 90580: `Γ` distinct, sequence of sets | `SeqInstance`, `SeqWorld` | DEFINED |
| p. 90581: `S_i ≢ S_{i+1}` | `SeqInstance.consecutive` | DEFINED (excludes `m = 1`, see below) |
| contraction (`size(S_i) < n`) | `SeqInstance.HasContraction` | DEFINED |
| robots read the sequence | `SeqProgram`, `SeqProgram.at` | DEFINED |
| p. 90596: `α(S)`, `min_i α(S_i)`, `μ(S)` | `alphaS`, `minAlpha`, `muS` | DEFINED |
| the model of a variant | `seqModel`, `SeqSolves`, `SeqMeets` | DEFINED |
| colours count `OFF` | `seqModel_coloursAt` (with `planeLight = Fin c`) | PROVED |
| time of the family | — | NOT FORMALISED (`timeBounded = False`) |
| Theorem 18, eqs (2)-(4) | statement emitted by `scripts/formalize.py` (patch posted) | STATED ONLY (after step 2b) |
| Thm 18 "even FSYNC, rigid": the `lights-async` model admits FSYNC rigid executions | `fsync_rigid_admitted` | NOT DONE (open: needs the generated model of step 2b; follow-up) |

**One pattern.**  `SeqInstance.consecutive` asks `S_i ≢ S_{(i+1) mod m}` for every `i`; with
`m = 1` this is `¬ S_0 ≡ S_0`, false by `directSim_refl`, so no instance has a sequence of
length `1` (the paper's condition p. 90581 read cyclically).  This is harmless for
Theorem 18: with one pattern `α(S) = min_i α(S_i)` and `μ(S) = 1`, so eqs (3)-(4) hold with
any `c ≥ 1`.

**Open item.**  The lemma `fsync_rigid_admitted` (the adversary of the ASYNC non-rigid event
runs may choose FSYNC activations and rigid moves, so the per-instance Theorem 18 statement
is not weakened, and `SeqSolves` is not vacuous for want of runs) is NOT DONE: it is stated
over the generated `model_lights_async` (step 2b).  Non-vacuity of the model is proved in
`SequenceNonVacuity.lean` (hub task 3301).
-/

namespace MobilityMatters.Assemble.Plane.Sequence

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Formalization.Symmetricity
open Classical

noncomputable section

/-- The **sequence as the program reads it**: its length and its patterns, in the robot's
local coordinates (as `PlaneProgram` reads its pattern, `Assemble/Plane/Core.lean`). -/
abbrev SeqData := Σ m : ℕ, Fin m → Finset P

/-- An **instance** of the family `pattern-sequences` ([Das2020Luminous] §II-B pp. 90580-81):
`k` robots at **distinct** points (`Γ`, p. 90580), and a sequence `S_0, …, S_{m-1}` of nonempty
**sets** (a set may have fewer points than robots: a contraction), two cyclically consecutive
sets never equal up to a direct similarity (p. 90581).  There is no `size(S_i) ≤ k` field:
the sequences of Theorem 2 (1) stay admitted, so the impossibility can be stated. -/
structure SeqInstance (k m : ℕ) where
  start : Config k
  seq : Fin m → Finset P
  length : 0 < m
  nonempty : ∀ i, (seq i).Nonempty
  startDistinct : Function.Injective start
  consecutive : ∀ i : Fin m, ¬ DirectSim (seq i) (seq ⟨(i.1 + 1) % m, Nat.mod_lt _ length⟩)

/-- The instances of the family: every team `k` and length `m`. -/
abbrev SeqWorld := Σ k m : ℕ, SeqInstance k m

/-- The sequence of an instance, as the program reads it. -/
def SeqInstance.data {k m : ℕ} (w : SeqInstance k m) : SeqData := ⟨m, w.seq⟩

/-- A **contraction**: some pattern has fewer points than there are robots. -/
def SeqInstance.HasContraction {k m : ℕ} (w : SeqInstance k m) : Prop := ∃ i, (w.seq i).card < k

/-- The plane instance with the start of the sequence instance (the pattern field is not read:
the program reads the sequence through `SeqProgram.at`). -/
def SeqInstance.planeInstance {k m : ℕ} (w : SeqInstance k m) : PlaneInstance k := ⟨w.start, 0⟩

/-- A **program of the family**: `PlaneProgram`'s fields, with the *Compute* (and `keep`,
`halt`) reading the **sequence** instead of one pattern.  The colours `c`, the initial state and
the initial colour (`OFF`, the same for every robot, p. 90580) do not depend on the sequence.
The light is `planeLight _ c = Fin c` for luminous robots, so `c` **counts `OFF`**. -/
structure SeqProgram (axes : PlaneAxes) (k : ℕ) where
  c : ℕ
  init : planeState (axes.memory)
  initLight : planeLight (axes.memory.access) c
  compute : SeqData → planeView (axes.multiplicity.level) (axes.memory.access) c k →
    planeState (axes.memory) × planeLight (axes.memory.access) c × P
  keep : SeqData → planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool :=
    fun _ _ => false
  halt : SeqData → planeView (axes.multiplicity.level) (axes.memory.access) c k → Bool :=
    fun _ _ => false

/-- The program with the sequence fixed: a `PlaneAlgo`, so the runs are the plane engine's runs
(`PlaneRun`, `PlaneEventRun`) unchanged. -/
def SeqProgram.at {axes : PlaneAxes} {k : ℕ} (prog : SeqProgram axes k) (S : SeqData) :
    PlaneAlgo axes k where
  c := prog.c
  init := prog.init
  initLight := prog.initLight
  compute := prog.compute S
  keep := prog.keep S
  halt := prog.halt S

@[simp] theorem SeqProgram.at_c {axes : PlaneAxes} {k : ℕ} (prog : SeqProgram axes k)
    (S : SeqData) : (prog.at S).c = prog.c := rfl

/-- `α(S) = max_i α(S_i)` ([Das2020Luminous] p. 90596, eq. (2)). -/
def alphaS {m : ℕ} (S : Fin m → Finset P) : ℕ := Finset.univ.sup fun i => alpha (S i)

/-- `min_i α(S_i)` (`0` for the empty sequence). -/
def minAlpha {m : ℕ} (S : Fin m → Finset P) : ℕ :=
  if h : 0 < m then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i => alpha (S i) else 0

/-- `μ(S) = max_i #{j : S_j ≡ S_i}` ([Das2020Luminous] p. 90596): the multiplicity of the
sequence, up to direct similarity. -/
def muS {m : ℕ} (S : Fin m → Finset P) : ℕ :=
  Finset.univ.sup fun i => (Finset.univ.filter fun j => DirectSim (S j) (S i)).card

/-- The reading of the goal of a variant: direct similarity or any similarity. -/
inductive SeqReading where
  | direct : SeqReading
  | similar : SeqReading
  deriving DecidableEq, Repr

/-- The goal of the reading on a run of positions. -/
def SeqReading.holds (rd : SeqReading) {n m : ℕ} (hm : 0 < m) (c : ℕ → Config n)
    (S : Fin m → Finset P) : Prop :=
  match rd with
  | .direct => Survey.PatternSequences.GoalSetDirect hm c S
  | .similar => Survey.PatternSequences.GoalSet hm c S

/-- The **admissible programs** of the parts: the light constraint of the memory and the
algorithm meaning (deterministic) for every sequence, as `Parts.readings.admissible`. -/
def SeqAdmissible (axes : PlaneAxes) (X : Parts) (k : ℕ) (prog : SeqProgram axes k) : Prop :=
  LightConstraint X.memory.access (PlaneAlgo.system axes (prog.at ⟨0, Fin.elim0⟩)) ∧
    ∀ S : SeqData, X.algorithm.holds (prog.at S)

/-- **Solves**: in every admitted run from the instance's start the goal of the reading holds.
In the event branch (ASYNC, `atomicAsync = false`) the runs are the event runs admitted by the
parts (`Parts.eventAdmitted`: frames, faults, fairness); the positions are read at every event
(L4: a set held over an interval is held at some event).  In the round branch the runs meet the
parts' scheduler, frames and faults readings.  The goal reads every robot (the three variants
are fault-free). -/
def SeqSolves (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts) (rd : SeqReading) {k : ℕ}
    (prog : SeqProgram axes k) (w : SeqWorld) : Prop :=
  ∀ h : w.1 = k,
    if (X.readings axes goal).events then
      ∀ r : PlaneEventRun axes (prog.at w.2.2.data), ∀ d : PlaneEventCrash r,
        X.eventAdmitted axes
          (PlaneInstance.initialConf axes (prog.at w.2.2.data) h w.2.2.planeInstance) r d →
        rd.holds w.2.2.length r.posAt w.2.2.seq
    else
      ∀ e : PlaneRun axes (prog.at w.2.2.data),
        e.conf 0 = PlaneInstance.initialConf axes (prog.at w.2.2.data) h w.2.2.planeInstance →
        (X.readings axes goal).sched k _ e → (X.readings axes goal).frames k _ e →
        (X.readings axes goal).faults k _ e →
        rd.holds w.2.2.length (fun t i => (e.conf t i).1.1) w.2.2.seq

/-- **Meets**: some admitted run meets the goal of the reading. -/
def SeqMeets (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts) (rd : SeqReading) {k : ℕ}
    (prog : SeqProgram axes k) (w : SeqWorld) : Prop :=
  ∃ h : w.1 = k,
    if (X.readings axes goal).events then
      ∃ r : PlaneEventRun axes (prog.at w.2.2.data), ∃ d : PlaneEventCrash r,
        X.eventAdmitted axes
          (PlaneInstance.initialConf axes (prog.at w.2.2.data) h w.2.2.planeInstance) r d ∧
        rd.holds w.2.2.length r.posAt w.2.2.seq
    else
      ∃ e : PlaneRun axes (prog.at w.2.2.data),
        e.conf 0 = PlaneInstance.initialConf axes (prog.at w.2.2.data) h w.2.2.planeInstance ∧
        (X.readings axes goal).sched k _ e ∧ (X.readings axes goal).frames k _ e ∧
        (X.readings axes goal).faults k _ e ∧
        rd.holds w.2.2.length (fun t i => (e.conf t i).1.1) w.2.2.seq

/-- **The model of a variant of `pattern-sequences`** (the assembler `seqModel`, hub task 92):
the instances are `SeqWorld` (with the body condition of the parts), the algorithms are the
admissible `SeqProgram`s of every team, `admits` matches the teams, `colours = coloursAt` is the
memory's count of `c` (`c` itself for luminous robots, `OFF` counted), and `Solves` is
`SeqSolves`.  The **time is not assembled**: `timeBounded` is `False` and `time` the junk `0`,
so no time claim is stated over this model.  `goal` (the family's `PlaneGoal`) only fixes the
assumptions; the parts' goal meaning is not read. -/
def seqModel (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts) (rd : SeqReading) : Model where
  assumptions := axesToAssumptions axes goal
  World := { w : SeqWorld // X.body.holds w.2.2.start }
  Algo := Σ k : ℕ, { prog : SeqProgram axes k // SeqAdmissible axes X k prog }
  goal alg w := alg.1 = w.1.1 ∧ SeqMeets axes goal X rd alg.2.1 w.1
  Solves alg w := alg.1 = w.1.1 ∧ SeqSolves axes goal X rd alg.2.1 w.1
  team w := w.1.1
  size w := (Finset.univ.image w.1.2.2.start).card
  edges _ := 0
  degree _ := 0
  agents alg := alg.1
  teamAt _ w := w.1.1
  colours alg := X.memory.colours alg.2.1.c
  bits _ _ := 0
  time _ _ := 0
  admits alg w := alg.1 = w.1.1
  timeBounded _ _ := False

/-- The model carries the assumptions of the variant. -/
theorem seqModel_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (rd : SeqReading) : (seqModel axes goal X rd).assumptions = axesToAssumptions axes goal :=
  rfl

/-- The colours of the model on an instance are the memory's count of the program's `c`. -/
theorem seqModel_coloursAt (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts) (rd : SeqReading)
    (alg : (seqModel axes goal X rd).Algo) (w : (seqModel axes goal X rd).World) :
    (seqModel axes goal X rd).coloursAt alg w = X.memory.colours alg.2.1.c := rfl

end

end MobilityMatters.Assemble.Plane.Sequence
