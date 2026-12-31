module

public import MobilityMatters.Assemble.Plane.SequenceNonVacuity
public import MobilityMatters.Assemble.Plane.SequenceSanity
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.Uniform
public import MobilityMatters.Formalization.Framework.SymmetricityPolygon
public import MobilityMatters.Formalization.Framework.SymmetricityClasses
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid

@[expose] public section

/-!
# `pattern-sequences/lights-async`: the model, and Theorem 17 of [Das2020Luminous] as a statement

Hub task #6844, step S0 (contract in three notes on the task, approved with two changes on
24 Dec 2026).  This file binds the model of the variant, checks it, states Theorems 2 and 17, and
refutes two printed statements of the source.  It does **not** prove Theorem 17 or Theorem 2.

**Source.**  [Das2020Luminous] Theorem 17, p. 90595: "Starting from any initial configuration Γ,
the robots can perform any feasible choreography in F(Γ)."  The robots are ASYNC and non-rigid
(p. 90582), and the sequence `S` is input of the algorithm (p. 90579).  `F(Γ)` (p. 90582) holds the
sequences with none of the three conditions of Theorem 2 (p. 90581):
(1) `size(S_i) > n` for some `i`; (2) `q(S_j⁻)` is not a multiple of `q(Γ)` for some `j`;
(3) `S` has central and non-central patterns, `q(Γ) > 1` and `α(Γ) = α(S)`.

**Model** (engine of hub task 92, axes and parts of hub task 3301).
* Fair ASYNC, non-rigid with `δ = 1`, points, unlimited visibility, transparent, no faults, common
  chirality, anonymous, deterministic, full lights.  Frame and unit may change at each Look.
  Starts and units are arbitrary, so by scaling `δ = 1` stands for every `δ > 0`.
* Weak chromatic multiplicity detection (p. 90580).  The survey's list of assumptions omits it, so
  it is recorded in `axes.unrecorded`.
* **Algorithms** (`Protocol`): from the sequence to one program for all teams (`Uniform`).  The
  palette may depend on `S`, since the number of colours is "bounded but not by a constant"
  (p. 90578).  With one fixed palette the row is false (`no_single_program`).
* **World** (`Feasible`): `F(Γ)` as printed (`FeasiblePrinted`), and two more conditions:
  `mixedSize`, which negates (3) read by size, and `point`, which excludes one-point patterns when
  `q(Γ) > 1`.  For a one-point pattern `P⁻` is empty and the source does not define `q(P⁻)`: this
  case is NOT FORMALISED.
* `Central` is read with the centroid, as in hub task 92.  The source uses the centre of the
  smallest enclosing circle.
* **Goal** (`GoalSetDirect`): the occupied points form the patterns in order, up to translation,
  rotation and scaling, and for ever.  It is read at every event.

**Measures.**  `team`, `teamAt` and `size` are `n`.  `coloursAt A w` is the number of colours of the
program that the protocol uses on the sequence of `w`, with OFF counted; it is the only colour
measure.  `Model.colours` has no instance argument, so it is a supremum over all sequences, with
the junk value `0` when that is unbounded: **no row may read `Model.colours`**.  `bits` is `0`: the
robots are oblivious apart from the light.  `agents` is the usual value `0` where the team comes
from the instance; the row does not bound it.  `time` is the least number of epochs that suffices,
in every admitted run, to form the sequence once (`TimeBd`).  The source gives no bound on the time.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| row `obligation_Das2020Luminous_lights_async_0` | `row_iff_theorem17` (`LightsAsyncBinding.lean`) | the row is equivalent to `Theorem17`; PROVED as `Lights.Assembly.row0` |
| Theorem 17, p. 90595 | `Theorem17` | STATED ONLY, on the class `Feasible` |
| eq. (1), p. 90595, with `max (α(Γ)) (α(S))` | `Theorem17Colours` | STATED ONLY |
| eq. (1) as printed, for all of `F(Γ)` | `eq1_false` | REFUTED (its negation is PROVED) |
| row `obligation_lb_Das2020Luminous_lights_async_1` | `Theorem2` | the generated row is `Theorem2` since 24 Dec 2026; before it was the negation of row 0 (hub task 877) |
| Theorem 2, p. 90581, with (3) by size | `Theorem2` | STATED here; PROVED as `theorem2` (`Lights/Impossibility.lean`, hub task 6864) |
| (3) by size, for a half turn | `half_turn_impossible` | PROVED (special case of Theorem 2) |
| Theorem 17 for `F(Γ)` as printed | `thm17_printed_false` | REFUTED (its negation is PROVED, FSYNC and rigid) |
| Theorem 18, p. 90596 (lower bound on the colours) | none | NOT STATED here (see "Theorem 18") |
| Theorem 17 without the printed (3) | `OpenWide` | STATED ONLY, a question of this library, not of the source |
| the model of the variant | `model_lights_async` | DEFINED |
| the model has the survey's assumptions | `model_lights_async_assumptions` (`LightsAsyncBinding.lean`) | PROVED |
| FSYNC rigid executions are admitted ASYNC runs | `fsync_rigid_admitted` | PROVED (left open by hub task 92) |
| the class is inhabited | `triWorld_feasible`, `gon_feasible` | PROVED |
| a protocol that solves one instance | `apex_solves` | PROVED (one instance; no part of Theorem 17) |
| the same protocol fails on another instance | `apex_fails` | PROVED |
| one program with one palette is not enough | `no_single_program` | PROVED |
| a one-point pattern forces `size(S_i) ≤ 4 c` | `point_colours` | PROVED |

## Errors found in the source (each checked twice against the PDF)

* **Condition (3) of Theorem 2.**  Its proof uses `size(S) = α(S) q(S)`, but the two maxima can come
  from different patterns.  Take `n = 8`, `Γ = (±1,0), (±2,0), (±3,0), (±10,0)` and
  `S = ⟨regular octagon, {(-1,0), (0,0), (1,0)}⟩`.  Then `q(Γ) = 2`, `α(Γ) = 4` and `α(S) ≤ 3`, so
  none of (1), (2), (3) holds, and yet no program performs `S`, even in FSYNC with rigid moves
  (`thm17_printed_false`).  The repair is `mixedSize`.  The refutation is proved in the FSYNC rigid
  round model, a special case of the source's ASYNC.  It is not proved in the event engine.
* **Eq. (1)**, `c(Γ) ≤ α(S) + μ(S) + O(1)`.  It is false when `α(Γ) > α(S)`, for every constant
  (`eq1_false`): `n = 4K + 9` robots on a line and `S = ⟨regular n-gon, one point⟩`.  Once all robots
  share a point, those of equal colour can stay together for ever.  Section IV assumes
  `α(Γ) = α(S)` (p. 90582).

**The printed (3) may also be too strong.**  For `q(Γ) = 2`, `n = 6` and `S = ⟨3-point segment,
2 points⟩` it holds, although `size(S) < n`, and the sequence looks solvable.  This is an argument,
not a proof.  The source calls the instance infeasible, so `Feasible` excludes it, and `OpenWide`
asks the question without the printed (3).

**Theorem 2 is stated in the round model**, where the source claims it ("even in FSYNC, with rigid
movements").  The event engine moves one robot at a time and reads the goal at every event, so a
pattern can appear between two rounds, and case (2) may fail there (an argument, not proved).

**Theorem 18 (finding, not proved).**  An occupied centre gives `q(P) = 1`, so `alpha P` is the size
of `P` for every central pattern.  With that reading Theorem 18 seems to conflict with the colours
of the algorithm for some sequences with a central pattern: `2a + 1` points with `q(P⁻) = 2`, then
2 points, from a start with `n = 2a + 2` and `q(Γ) = 2`.  Counting the centre as one class,
`α(P⁻) + 1`, removes the conflict.  Theorem 18 must not be stated for central patterns with
`alpha P` before this is settled.

**One pattern.**  `SeqInstance.consecutive` compares consecutive patterns cyclically, so it excludes
the sequence of length `m = 1`: that case is NOT FORMALISED.

**Open steps for the row.**  S1 `Theorem2`: Lemma 1 for general `q`, then (2) and (3) by size;
S2 the event engine as abstract steps; S3 `q(Γ) = 1` (§IV-J); S4 `q(Γ) > 1`, `S` non-central
(§IV-A to H); S5 `S` central (§IV-I); S6 mixed sequences and `α(Γ) > α(S)` (§VI); S7 the count of
the colours and the assembly.
-/

namespace MobilityMatters.Survey.PatternSequences.LightsAsyncModel

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Assumptions MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Assemble.Plane.Sequence.NonVacuity (axesLA goalLA partsLA Pt pt_ext events_LA
  toLocal_0 toLocal_1)

noncomputable section

/-! ## Axes, class, model -/

/-- The axes of the variant with another scheduler and another movement. -/
abbrev ax (s : PlaneScheduler) (m : PlaneMovement) : PlaneAxes where
  body := .point
  scheduler := s
  memory := .lights
  frames := .chirality
  movement := m
  multiplicity := .weak
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

theorem ax_async : ax .async (.nonRigid 1) = axesLA := rfl

/-- FSYNC, rigid: the model in which Theorem 2 is claimed. -/
abbrev axesFS : PlaneAxes := ax .fsync .rigid

/-- The parts of the FSYNC rigid model. -/
def partsFS : Compose.Parts :=
  { partsLA with
    scheduler := Model.Scheduler.Fsync.meaning
    movement := Model.Movement.Rigid.meaning }

/-- The set of the starting points, `Γ`. -/
def startSet (w : SeqWorld) : Finset P := Finset.univ.image w.2.2.start

open Classical in
/-- `P⁻`: the pattern without its centre. -/
def core (V : Finset P) : Finset P := V.erase (centroid V)

/-- The centre (centroid) of the pattern is a point of it. -/
def Central (V : Finset P) : Prop := centroid V ∈ V

/-- The sequence has central and non-central patterns. -/
def Mixed (w : SeqWorld) : Prop := (∃ i, Central (w.2.2.seq i)) ∧ ∃ j, ¬ Central (w.2.2.seq j)

/-- `F(Γ)` as printed: none of (1), (2), (3) of Theorem 2, p. 90581. -/
structure FeasiblePrinted (w : SeqWorld) : Prop where
  size : ∀ i, (w.2.2.seq i).card ≤ w.1
  sym : ∀ j, symQ (startSet w) ∣ symQ (core (w.2.2.seq j))
  mixed : ¬ (Mixed w ∧ 1 < symQ (startSet w) ∧ alpha (startSet w) = alphaS w.2.2.seq)

/-- The class of the model: the intersection of `F(Γ)` as printed with two more conditions.
`mixedSize` negates (3) in the form that the proof of Theorem 2 uses (`size(S_i) = n`).  `point`
excludes one-point patterns when `q(Γ) > 1`: there `P⁻` is empty and the source does not define
its symmetricity (NOT FORMALISED). -/
structure Feasible (w : SeqWorld) : Prop extends FeasiblePrinted w where
  mixedSize : ¬ (Mixed w ∧ 1 < symQ (startSet w) ∧ ∃ i, (w.2.2.seq i).card = w.1)
  point : ∀ i, (w.2.2.seq i).card = 1 → symQ (startSet w) = 1

/-- The class without the printed condition (3).  It contains instances that the source calls
infeasible, so it is used only in the open question `OpenWide`. -/
structure FeasibleWide (w : SeqWorld) : Prop where
  size : ∀ i, (w.2.2.seq i).card ≤ w.1
  sym : ∀ j, symQ (startSet w) ∣ symQ (core (w.2.2.seq j))
  mixedSize : ¬ (Mixed w ∧ 1 < symQ (startSet w) ∧ ∃ i, (w.2.2.seq i).card = w.1)
  point : ∀ i, (w.2.2.seq i).card = 1 → symQ (startSet w) = 1

/-- The class of the model lies in the wider class. -/
theorem Feasible.wide {w : SeqWorld} (h : Feasible w) : FeasibleWide w :=
  ⟨h.size, h.sym, h.mixedSize, h.point⟩

/-- One program, run by any team. -/
def run (u : SeqProgram axesLA 0) (k : ℕ) : SeqProgram axesLA k where
  c := u.c
  init := u.init
  initLight := u.initLight
  compute := fun S v => u.compute S (reindexPlaneView v)
  keep := fun S v => u.keep S (reindexPlaneView v)
  halt := fun S v => u.halt S (reindexPlaneView v)

/-- A program that does not depend on the size of the team, admitted for every team. -/
abbrev Uniform := { u : SeqProgram axesLA 0 // ∀ k, SeqAdmissible axesLA partsLA k (run u k) }

/-- A protocol: the sequence is input, and the palette may depend on it (p. 90578). -/
abbrev Protocol := SeqData → Uniform

/-- The program of the protocol on an instance. -/
def Protocol.on (A : Protocol) (w : SeqWorld) : SeqProgram axesLA w.1 :=
  run (A w.2.2.data).1 w.1

/-- The whole sequence has been formed once by event `T`. -/
def FormedOnceBy {k m : ℕ} (c : ℕ → Config k) (S : Fin m → Finset P) (T : ℕ) : Prop :=
  ∃ τ : Fin m → ℕ, StrictMono τ ∧ ∀ i, τ i ≤ T ∧
    DirectSim (S i) (Survey.PatternSequences.points (c (τ i)))

/-- `B` epochs suffice, in every admitted run, to form the sequence once. -/
def TimeBd (w : SeqWorld) (prog : SeqProgram axesLA w.1) (B : ℕ) : Prop :=
  ∀ (r : PlaneEventRun axesLA (prog.at w.2.2.data)) (d : PlaneEventCrash r),
    partsLA.eventAdmitted axesLA
      (PlaneInstance.initialConf axesLA (prog.at w.2.2.data) rfl w.2.2.planeInstance) r d →
    ∀ T, r.EpochsOn Set.univ B 0 T → FormedOnceBy r.posAt w.2.2.seq T

/-- The model over a class `C` of instances. -/
def modelOn (C : SeqWorld → Prop) : Formalization.Model where
  assumptions := axesToAssumptions axesLA goalLA
  World := { w : SeqWorld // C w }
  Algo := Protocol
  goal A w := SeqMeets axesLA goalLA partsLA .direct (A.on w.1) w.1
  Solves A w := SeqSolves axesLA goalLA partsLA .direct (A.on w.1) w.1
  team w := w.1.1
  size w := (startSet w.1).card
  edges _ := 0
  degree _ := 0
  agents _ := 0
  teamAt _ w := w.1.1
  colours A := ⨆ S, partsLA.memory.colours (A S).1.c
  coloursAt A w := partsLA.memory.colours (A.on w.1).c
  bits _ _ := 0
  time A w := leastBound (TimeBd w.1 (A.on w.1))
  timeBounded A w := ∃ B, TimeBd w.1 (A.on w.1) B

/-- **The model of the variant**, over the class `Feasible`. -/
def model_lights_async : Formalization.Model := modelOn Feasible

/-- The colour measure counts the palette of the program used, OFF included. -/
theorem coloursAt_eq (A : Protocol) (w : model_lights_async.World) :
    model_lights_async.coloursAt A w = (A w.1.2.2.data).1.c := rfl

/-- **Theorem 17**, p. 90595, on the class `Feasible`: one protocol, which reads the sequence,
performs every sequence of the class from every start of the class.  STATED ONLY. -/
def Theorem17 : Prop := ∃ A : Protocol, ∀ w, Feasible w →
  SeqSolves axesLA goalLA partsLA .direct (A.on w) w

/-- The same statement on the wider class `FeasibleWide`.  This is an open question of this
library and **not** Theorem 17 of the source.  STATED ONLY. -/
def OpenWide : Prop := ∃ A : Protocol, ∀ w, FeasibleWide w →
  SeqSolves axesLA goalLA partsLA .direct (A.on w) w

/-- The wider statement implies Theorem 17 on the class of the model. -/
theorem theorem17_of_openWide : OpenWide → Theorem17 :=
  fun ⟨A, h⟩ => ⟨A, fun w hw => h w hw.wide⟩

/-- Eq. (1), p. 90595, per instance, with `max (α(Γ)) (α(S))` in place of `α(S)`.  The constant
`K` comes before the instance.  For `α(Γ) ≤ α(S)` the bound is that of eq. (1); for
`α(Γ) > α(S)` eq. (1) is false (`eq1_false`).  STATED ONLY. -/
def Theorem17Colours : Prop := ∃ K, ∀ w, Feasible w → ∃ u : Uniform,
  u.1.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + K ∧
    SeqSolves axesLA goalLA partsLA .direct (run u.1 w.1) w

/-- **Theorem 2**, p. 90581, per instance, FSYNC and rigid, for every program and palette.  The
third case is (3) read by size, as in the proof of the source.  For a one-point pattern the
second case says nothing, because `symQ ∅ = 0`.  Proved in `Lights/Impossibility.lean`. -/
def Theorem2 : Prop := ∀ w : SeqWorld, 0 < w.1 →
  ((∃ i, w.1 < (w.2.2.seq i).card) ∨
    (∃ j, ¬ symQ (startSet w) ∣ symQ (core (w.2.2.seq j))) ∨
    (Mixed w ∧ 1 < symQ (startSet w) ∧ ∃ i, (w.2.2.seq i).card = w.1)) →
  ∀ prog : SeqProgram axesFS w.1, ¬ SeqSolves axesFS goalLA partsFS .direct prog w

/-! ## One synchronous step -/

section Step
variable {s : PlaneScheduler} {m : PlaneMovement} {k : ℕ}

/-- Positions, colours and memory. -/
abbrev Cf (s : PlaneScheduler) (m : PlaneMovement) (k : ℕ) (alg : PlaneAlgo (ax s m) k) :=
  Configuration (PlaneAlgo.system (ax s m) alg) (planeState (ax s m).memory)

/-- What a robot reads. -/
def viewOf {c : ℕ} (F : Frame) (cf : Fin k → Pt × Fin c) (i : Fin k) :
    LightView .weak (Fin c) k where
  own := F.toLocal (cf i).1
  seen := Multiplicity.observe .weak (Finset.univ.val.map fun j => F.toLocal (cf j).1)
  ownLight := some (cf i).2
  othersLights := Multiplicity.observe .weak
    (Finset.univ.val.map fun j => (F.toLocal (cf j).1, (cf j).2))

theorem visible_all {β : Type} (c : Config k) (f : Fin k → β) (i : Fin k) :
    f i ::ₘ (visibleRobots .unlimited c i).val.map f = Finset.univ.val.map f := by
  classical
  have h : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [h, Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (Finset.mem_univ i)]

theorem view_eq (alg : PlaneAlgo (ax s m) k) (adv : PlaneAdv k)
    (cf : Fin k → Pt × Fin alg.c) (i : Fin k) :
    planeSnapshot.view .both ((PlaneAlgo.system (ax s m) alg).look adv cf i) =
      viewOf (adv.frames i) cf i := by
  have h1 := visible_all (fun j => (cf j).1) (fun j => (adv.frames i).toLocal (cf j).1) i
  have h2 := visible_all (fun j => (cf j).1)
    (fun j => ((adv.frames i).toLocal (cf j).1, (cf j).2)) i
  unfold viewOf
  rw [← h1, ← h2]
  rfl

/-- The program's answer. -/
def ans (alg : PlaneAlgo (ax s m) k) (adv : PlaneAdv k) (cf : Fin k → Pt × Fin alg.c)
    (i : Fin k) : planeState (ax s m).memory × Fin alg.c × Pt :=
  alg.compute (viewOf (adv.frames i) cf i)

/-- Positions and colours after one round with all robots active. -/
theorem step_all (alg : PlaneAlgo (ax s m) k) (adv : PlaneAdv k) (c : Cf s m k alg) (i : Fin k) :
    (step (PlaneAlgo.system (ax s m) alg) (PlaneAlgo.algorithm (ax s m) alg) Set.univ adv c i).1 =
      (planeMove (ax s m).movement.movement adv (fun j => (c j).1) i
        (ans alg adv (fun j => (c j).1) i).2.2, (ans alg adv (fun j => (c j).1) i).2.1) := by
  unfold ans
  rw [← view_eq alg adv (fun j => (c j).1) i]
  simp only [step, Set.mem_univ, ite_true]
  rfl

/-- Two robots with the same point, colour, frame and travel stay together. -/
theorem step_merged (alg : PlaneAlgo (ax s m) k) (adv : PlaneAdv k) (c : Cf s m k alg)
    {i j : Fin k} (h : (c i).1 = (c j).1) (hF : adv.frames i = adv.frames j)
    (hT : adv.travel i = adv.travel j) :
    (step (PlaneAlgo.system (ax s m) alg) (PlaneAlgo.algorithm (ax s m) alg) Set.univ adv c i).1 =
    (step (PlaneAlgo.system (ax s m) alg) (PlaneAlgo.algorithm (ax s m) alg) Set.univ adv c j).1
    := by
  rw [step_all, step_all]
  have ha : ans alg adv (fun j => (c j).1) i = ans alg adv (fun j => (c j).1) j := by
    unfold ans viewOf
    rw [hF]
    simp only [h]
    rfl
  rw [ha]
  unfold planeMove
  rw [hF, hT]
  simp only [h]
  rfl

/-- The FSYNC execution with the adversary `adv` that may read the configuration. -/
def fsyncExec (alg : PlaneAlgo (ax s m) k) (adv : Cf s m k alg → PlaneAdv k)
    (c₀ : Cf s m k alg) :
    Execution (PlaneAlgo.system (ax s m) alg) (PlaneAlgo.algorithm (ax s m) alg) where
  conf t := Nat.rec c₀ (fun _ c => step (PlaneAlgo.system (ax s m) alg)
    (PlaneAlgo.algorithm (ax s m) alg) Set.univ (adv c) c) t
  sched _ := Set.univ
  adv t := adv (Nat.rec c₀ (fun _ c => step (PlaneAlgo.system (ax s m) alg)
    (PlaneAlgo.algorithm (ax s m) alg) Set.univ (adv c) c) t)
  step_eq _ := rfl

end Step

/-! ## FSYNC rigid executions are admitted ASYNC runs -/

/-- **`fsync_rigid_admitted`** (left open by hub task 92).  Every FSYNC execution whose frames
share the chirality and have the unit scale is an admitted ASYNC run of the variant, and the
state at event `3 k t` is the configuration of round `t`. -/
theorem fsync_rigid_admitted {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axesLA k)
    (e : Execution (PlaneAlgo.system axesLA alg) (PlaneAlgo.algorithm axesLA alg))
    (hs : ∀ t, e.sched t = Set.univ)
    (hF : ∀ t i, ((show PlaneAdv k from e.adv t).frames i).R.det = 1)
    (h1 : ∀ t i, ((show PlaneAdv k from e.adv t).frames i).scale = 1) :
    ∃ d : PlaneEventCrash (alg := alg) (roundRun e (planePaths axesLA alg)),
      partsLA.eventAdmitted axesLA (e.conf 0) (roundRun e (planePaths axesLA alg)) d ∧
      ∀ t, ((roundRun e (planePaths axesLA alg)).state (3 * k * t)).conf = e.conf t := by
  have hP : (planePaths axesLA alg).Plain := planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)
  have hfair := roundRun_fair e hP hk (fun i T => ⟨T, le_rfl, by rw [hs]; trivial⟩)
  refine ⟨⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩,
    ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ _ T => hfair i T, ?_⟩, fun t => ?_⟩
  · apply PlaneUnit.withUnit_intro
    · intro t i
      exact mem_chiralityFrames_similarity.2 (hF _ i)
    · apply PlaneUnit.holds_of_one
      intro t i
      exact h1 _ i
  · intro i t h
    exact absurd h.1 (by decide)
  · rw [roundRun_state e hP hk t]

/-- A move with travel `1` is rigid in the non-rigid model. -/
theorem move_rigid (p D : P) (δ : ℝ) : stopPoint p D 1 δ = D := by simp [stopPoint]

/-- The positions between two rounds: the first robots have arrived, the others have not left. -/
theorem posAt_mix {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axesLA k)
    (e : Execution (PlaneAlgo.system axesLA alg) (PlaneAlgo.algorithm axesLA alg))
    (hs : ∀ t, e.sched t = Set.univ) (N : ℕ) :
    ∃ M : ℕ, ∀ i : Fin k,
      PlaneEventRun.posAt (alg := alg) (roundRun e (planePaths axesLA alg)) N i =
        if i.val < M then (e.conf (N / (3 * k) + 1) i).1.1 else (e.conf (N / (3 * k)) i).1.1 := by
  have hP : (planePaths axesLA alg).Plain := planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)
  obtain ⟨h1, h2, h3⟩ := (e.toW hP).run_state_slot hk (N / (3 * k)) ((e.toW hP).run_state hk _)
  have hN : N = 3 * k * (N / (3 * k)) + N % (3 * k) := (Nat.div_add_mod _ _).symm
  have hlt : N % (3 * k) < 3 * k := Nat.mod_lt _ (by omega)
  have hpos : ∀ i, PlaneEventRun.posAt (alg := alg) (roundRun e (planePaths axesLA alg)) N i =
      (((e.toW hP).run.state N).conf i).1.1 := fun i => rfl
  generalize hT : N / (3 * k) = T at *
  generalize hr : N % (3 * k) = r at *
  rcases lt_or_ge r k with h | h
  · refine ⟨0, fun i => ?_⟩
    rw [hpos, hN, h1 r h.le]
    simp [lookState, Execution.toW]
    rfl
  rcases lt_or_ge r (2 * k) with h' | h'
  · refine ⟨0, fun i => ?_⟩
    rw [hpos, hN, show r = k + (r - k) by omega, h2 (r - k) (by omega)]
    simp only [computeState, Nat.not_lt_zero, ite_false]
    split_ifs <;> rfl
  · refine ⟨r - 2 * k, fun i => ?_⟩
    rw [hpos, hN, show r = 2 * k + (r - 2 * k) by omega, h3 (r - 2 * k) (by omega),
      show 2 * k + (r - 2 * k) - 2 * k = r - 2 * k by omega]
    have hi : i ∈ (e.toW hP).sched T := by
      show i ∈ e.sched T
      rw [hs]; trivial
    have he : (e.conf (T + 1) i).1.1 = (stepW (PlaneAlgo.algorithm axesLA alg)
        (planePaths axesLA alg) ((e.toW hP).sched T) ((e.toW hP).adv T) ((e.toW hP).conf T) i).1.1 :=
      congrArg (fun c => (c i).1.1) ((e.toW hP).step_eq T)
    rw [he]
    simp only [arriveState, stepW, hi, ite_true]
    split_ifs <;> rfl

/-! ## Refutation 1: colours.  A single point costs a quarter of the largest size -/

/-- The adversary that gives every robot the global frame and full moves. -/
def adv0 (k : ℕ) : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The synchronous run with global frames, in plain types: `x T` are the points and colours of
round `T`; between two rounds the first robots have arrived; robots that share point and colour
stay together. -/
theorem sync_summary {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axesLA k)
    (c₀ : Configuration (PlaneAlgo.system axesLA alg) (planeState axesLA.memory)) :
    ∃ (r : PlaneEventRun axesLA alg) (d : PlaneEventCrash r) (x : ℕ → Fin k → P × Fin alg.c),
      partsLA.eventAdmitted axesLA c₀ r d ∧
      (∀ N, ∃ M : ℕ, ∀ i : Fin k, r.posAt N i =
        if i.val < M then (x (N / (3 * k) + 1) i).1 else (x (N / (3 * k)) i).1) ∧
      ∀ T i j, x T i = x T j → x (T + 1) i = x (T + 1) j := by
  let e := fsyncExec (s := .async) (m := .nonRigid 1) alg (fun _ => adv0 k) c₀
  obtain ⟨d, hd, -⟩ := fsync_rigid_admitted hk alg e (fun _ => rfl)
    (fun _ _ => by show (compassFrame.R).det = 1; simp [compassFrame]) (fun _ _ => rfl)
  exact ⟨_, d, fun T i => (e.conf T i).1, hd, posAt_mix hk alg e (fun _ => rfl),
    fun T i j h => step_merged (s := .async) (m := .nonRigid 1) alg (adv0 k) _ h rfl rfl⟩

section Colours
variable {k c : ℕ} {x : ℕ → Fin k → P × Fin c}
  (hx : ∀ T i j, x T i = x T j → x (T + 1) i = x (T + 1) j)
include hx

/-- Robots that share point and colour once share them for ever. -/
theorem merged_forever {i j : Fin k} {T : ℕ} (h : x T i = x T j) (d : ℕ) :
    x (T + d) i = x (T + d) j := by
  induction d with
  | zero => exact h
  | succ d ih => exact hx _ _ _ ih

/-- Robots gathered at `p` occupy at most `c` points later. -/
theorem gathered_card (U : Finset (Fin k)) (p : P) {T T' : ℕ} (hT : T ≤ T')
    (h : ∀ i ∈ U, (x T i).1 = p) : (U.image fun i => (x T' i).1).card ≤ c := by
  classical
  let g : Fin c → P := fun l =>
    if hl : ∃ i ∈ U, (x T i).2 = l then (x T' hl.choose).1 else 0
  have hsub : (U.image fun i => (x T' i).1) ⊆ Finset.univ.image g := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_image.2 ⟨(x T i).2, Finset.mem_univ _, ?_⟩
    have hl : ∃ i' ∈ U, (x T i').2 = (x T i).2 := ⟨i, hi, rfl⟩
    have h2 := hl.choose_spec
    have hm : x T hl.choose = x T i := Prod.ext ((h _ h2.1).trans (h _ hi).symm) h2.2
    have := merged_forever hx hm (T' - T)
    rw [Nat.add_sub_cancel' hT] at this
    exact (dite_eq_left hl).trans (congrArg Prod.fst this)
  calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_image_le
    _ = c := by simp

end Colours

/-- **A sequence with a single-point pattern needs a quarter of its size in colours**, in every
program that solves it in the ASYNC model. -/
theorem point_colours (w : SeqWorld) (hk : 0 < w.1) (a b : Fin w.2.1)
    (ha : (w.2.2.seq a).card = 1) (prog : SeqProgram axesLA w.1)
    (h : SeqSolves axesLA goalLA partsLA .direct prog w) :
    (w.2.2.seq b).card ≤ 4 * prog.c := by
  classical
  have h' := h rfl
  rw [ite_eq_left events_LA] at h'
  obtain ⟨r, d, x, hd, hmix, hx⟩ := sync_summary hk (prog.at w.2.2.data)
    (PlaneInstance.initialConf axesLA (prog.at w.2.2.data) rfl w.2.2.planeInstance)
  obtain ⟨τ, hτ, hq⟩ := h' r d hd
  have hm : 0 < w.2.1 := w.2.2.length
  -- the single point
  have h1 := sanity_directSim_card (hq a.1)
  rw [show (⟨a.1 % w.2.1, Nat.mod_lt _ hm⟩ : Fin w.2.1) = a from Fin.ext (Nat.mod_eq_of_lt a.2),
    ha] at h1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
  -- a later time at which `S b` is formed
  set N := τ a.1 with hN
  set I := b.1 + w.2.1 * (N + 3 * w.1) with hI
  have h2 := sanity_directSim_card (hq I)
  rw [show (⟨I % w.2.1, Nat.mod_lt _ hm⟩ : Fin w.2.1) = b from
    Fin.ext (by rw [hI]; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2])] at h2
  have hI2 : N + 3 * w.1 ≤ τ I := by
    have := hτ.le_apply (x := I)
    have h3 : N + 3 * w.1 ≤ w.2.1 * (N + 3 * w.1) := Nat.le_mul_of_pos_left _ hm
    omega
  obtain ⟨M, hM⟩ := hmix N
  obtain ⟨M', hM'⟩ := hmix (τ I)
  set T := N / (3 * w.1)
  set T' := τ I / (3 * w.1)
  have hTT : T + 1 ≤ T' := by
    have : (N + 3 * w.1) / (3 * w.1) = T + 1 := Nat.add_div_right _ (by omega)
    rw [← this]
    exact Nat.div_le_div_right hI2
  have hall : ∀ i, r.posAt N i = p := by
    intro i
    have : r.posAt N i ∈ Survey.PatternSequences.points (r.posAt N) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hp] at this
    exact Finset.mem_singleton.1 this
  let V : Finset (Fin w.1) := Finset.univ.filter fun i => i.val < M
  let U : Finset (Fin w.1) := Finset.univ.filter fun i => ¬ i.val < M
  have hV : ∀ i ∈ V, (x (T + 1) i).1 = p := by
    intro i hi
    have := hM i
    rw [ite_eq_left (Finset.mem_filter.1 hi).2, hall i] at this
    exact this.symm
  have hU : ∀ i ∈ U, (x T i).1 = p := by
    intro i hi
    have := hM i
    rw [ite_eq_right (Finset.mem_filter.1 hi).2, hall i] at this
    exact this.symm
  have b1 := gathered_card hx V p (T' := T') hTT hV
  have b2 := gathered_card hx V p (T' := T' + 1) (by omega) hV
  have b3 := gathered_card hx U p (T' := T') (by omega) hU
  have b4 := gathered_card hx U p (T' := T' + 1) (by omega) hU
  have hsub : Survey.PatternSequences.points
      (r.posAt (τ I)) ⊆
      ((V.image fun i => ((x T' i).1 : P)) ∪ (V.image fun i => ((x (T' + 1) i).1 : P)))
      ∪ ((U.image fun i => ((x T' i).1 : P)) ∪
        (U.image fun i => ((x (T' + 1) i).1 : P))) := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hM' i]
    simp only [Finset.mem_union]
    by_cases hi : i.val < M
    · have hiV : i ∈ V := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      left
      split_ifs
      · exact Or.inr (Finset.mem_image_of_mem (fun i => ((x (T' + 1) i).1 : P)) hiV)
      · exact Or.inl (Finset.mem_image_of_mem (fun i => ((x T' i).1 : P)) hiV)
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      right
      split_ifs
      · exact Or.inr (Finset.mem_image_of_mem (fun i => ((x (T' + 1) i).1 : P)) hiU)
      · exact Or.inl (Finset.mem_image_of_mem (fun i => ((x T' i).1 : P)) hiU)
  have hc := Finset.card_le_card hsub
  have u1 := Finset.card_union_le
    ((V.image fun i => ((x T' i).1 : P)) ∪ (V.image fun i => ((x (T' + 1) i).1 : P)))
    ((U.image fun i => ((x T' i).1 : P)) ∪ (U.image fun i => ((x (T' + 1) i).1 : P)))
  have u2 := Finset.card_union_le (V.image fun i => ((x T' i).1 : P))
    (V.image fun i => ((x (T' + 1) i).1 : P))
  have u3 := Finset.card_union_le (U.image fun i => ((x T' i).1 : P))
    (U.image fun i => ((x (T' + 1) i).1 : P))
  have hc4 : (prog.at w.2.2.data).c = prog.c := rfl
  rw [← h2]
  omega

/-! ## Two instances -/

theorem rev_ne {k : ℕ} (hk : k % 2 = 0) (i : Fin k) : i.rev ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  omega

/-- A start that is symmetric about `0` has centroid `0`. -/
theorem centroid_sym {k : ℕ} {st : Fin k → P} (hinj : Function.Injective st)
    (h : ∀ i, st i.rev = - st i) : centroid (Finset.univ.image st) = 0 := by
  unfold centroid
  rw [Finset.sum_image fun a _ b _ hab => hinj hab]
  have h1 : ∑ i, st i = ∑ i, st (Fin.rev i) := (Equiv.sum_comp Fin.revPerm st).symm
  have h2 : ∑ i, st i = - ∑ i, st i := by
    conv_lhs => rw [h1]
    simp [h]
  have h3 : ∑ i, st i = 0 := by
    have : (2 : ℝ) • ∑ i, st i = 0 := by
      rw [two_smul]; nth_rewrite 1 [h2]; simp
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  rw [h3, smul_zero]

/-- `2 h + 1` robots on a line, the middle one on the centre. -/
def lineStart (h : ℕ) (i : Fin (2 * h + 1)) : P := !₂[(i.val : ℝ) - h, 0]

theorem lineStart_inj (h : ℕ) : Function.Injective (lineStart h) := by
  intro i j e
  have := congrArg (fun x : P => x 0) e
  simp [lineStart] at this
  exact Fin.ext this

theorem not_sim_of_card {V W : Finset P} (h : V.card ≠ W.card) : ¬ DirectSim V W :=
  fun hd => h (sanity_directSim_card hd).symm

/-- `⟨regular n-gon, one point⟩`, `n = 2 h + 1 ≥ 3`. -/
def gonInst (h : ℕ) (hh : 1 ≤ h) : SeqInstance (2 * h + 1) 2 where
  start := lineStart h
  seq := ![regularPolygon (2 * h + 1) 0 1, {0}]
  length := by norm_num
  nonempty := by
    intro i
    fin_cases i
    · exact Finset.card_pos.1 (by
        show 0 < (regularPolygon (2 * h + 1) 0 1).card
        rw [card_regularPolygon (by omega) 0 one_ne_zero]; omega)
    · exact Finset.singleton_nonempty 0
  startDistinct := lineStart_inj h
  consecutive := by
    have hc := card_regularPolygon (k := 2 * h + 1) (by omega) 0 (one_ne_zero (α := ℝ))
    intro i
    fin_cases i
    · exact not_sim_of_card (by
        show (regularPolygon (2 * h + 1) 0 1).card ≠ ({0} : Finset P).card
        rw [hc, Finset.card_singleton]; omega)
    · exact not_sim_of_card (by
        show ({0} : Finset P).card ≠ (regularPolygon (2 * h + 1) 0 1).card
        rw [hc, Finset.card_singleton]; omega)

/-- The instance `gonInst` with its team and length. -/
def gonWorld (h : ℕ) (hh : 1 ≤ h) : SeqWorld := ⟨2 * h + 1, 2, gonInst h hh⟩

theorem symQ_gonStart (h : ℕ) (hh : 1 ≤ h) : symQ (startSet (gonWorld h hh)) = 1 := by
  apply symQ_of_centroid_mem
  have e : startSet (gonWorld h hh) = Finset.univ.image (lineStart h) := rfl
  have h0 : centroid (Finset.univ.image (lineStart h)) = 0 := by
    refine centroid_sym (lineStart_inj h) fun i => ?_
    have hv : ((i.rev : Fin (2 * h + 1)).val : ℝ) = 2 * h - i.val := by
      rw [Fin.val_rev]
      have := i.2
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    apply pt_ext
    · simp only [lineStart]
      simp only [hv]
      simp; ring
    · simp [lineStart]
  rw [e, h0]
  refine Finset.mem_image.2 ⟨(⟨h, by omega⟩ : Fin (2 * h + 1)), Finset.mem_univ _, ?_⟩
  apply pt_ext <;> simp [lineStart]

theorem gon_card (h : ℕ) (hh : 1 ≤ h) (i : Fin 2) :
    ((gonInst h hh).seq i).card = ![2 * h + 1, 1] i := by
  fin_cases i
  · exact card_regularPolygon (by omega) 0 one_ne_zero
  · exact Finset.card_singleton 0

/-- The instance lies in the printed class and in the class of the model. -/
theorem gon_feasible (h : ℕ) (hh : 1 ≤ h) :
    FeasiblePrinted (gonWorld h hh) ∧ Feasible (gonWorld h hh) := by
  have hs : ∀ i, ((gonWorld h hh).2.2.seq i).card ≤ (gonWorld h hh).1 := by
    intro i
    refine (gon_card h hh i).le.trans ?_
    show ![2 * h + 1, 1] i ≤ 2 * h + 1
    change Fin 2 at i
    fin_cases i <;> simp
  have hq := symQ_gonStart h hh
  have hp : FeasiblePrinted (gonWorld h hh) :=
    ⟨hs, fun j => by rw [hq]; exact one_dvd _,
      fun hm => by rw [hq] at hm; exact absurd hm.2.1 (by norm_num)⟩
  exact ⟨hp, hp, fun hm => by rw [hq] at hm; exact absurd hm.2.1 (by norm_num), fun _ _ => hq⟩

theorem gon_alphaS (h : ℕ) (hh : 1 ≤ h) : alphaS (gonWorld h hh).2.2.seq = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    change Fin 2 at i
    fin_cases i
    · exact (alpha_regularPolygon (by omega) 0 one_pos).le
    · exact (alpha_singleton 0).le
  · have h1 : alpha ((gonInst h hh).seq 1) = 1 := alpha_singleton 0
    rw [← h1]
    exact Finset.le_sup (f := fun i => alpha ((gonInst h hh).seq i)) (Finset.mem_univ (1 : Fin 2))

theorem pair_inj {h : ℕ} (hh : 1 ≤ h) (a b : Fin 2)
    (e : ![2 * h + 1, 1] a = ![2 * h + 1, 1] b) : a = b := by
  have h0 : ![2 * h + 1, 1] 0 = 2 * h + 1 := rfl
  have h1 : ![2 * h + 1, 1] 1 = 1 := rfl
  rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with hb | hb <;> subst ha <;> subst hb
  · rfl
  · rw [h0, h1] at e; omega
  · rw [h0, h1] at e; omega
  · rfl

theorem gon_muS (h : ℕ) (hh : 1 ≤ h) : muS (gonWorld h hh).2.2.seq ≤ 1 := by
  classical
  refine Finset.sup_le fun i _ => ?_
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have e1 := sanity_directSim_card (Finset.mem_filter.1 ha).2
  have e2 := sanity_directSim_card (Finset.mem_filter.1 hb).2
  have e3 : ![2 * h + 1, 1] a = ![2 * h + 1, 1] b :=
    (gon_card h hh a).symm.trans ((e1.symm.trans e2).trans (gon_card h hh b))
  exact pair_inj hh a b e3

/-- **Eq. (1) is false without `α(Γ) = α(S)`**: for every constant `K` some feasible instance
(printed class and corrected class) has no ASYNC solver with `α(S) + μ(S) + K` colours. -/
theorem eq1_false (K : ℕ) : ∃ w : SeqWorld, FeasiblePrinted w ∧ Feasible w ∧
    ∀ prog : SeqProgram axesLA w.1, SeqSolves axesLA goalLA partsLA .direct prog w →
      alphaS w.2.2.seq + muS w.2.2.seq + K < prog.c := by
  refine ⟨gonWorld (2 * K + 4) (by omega), (gon_feasible _ _).1, (gon_feasible _ _).2, ?_⟩
  intro prog hsol
  have h := point_colours (gonWorld (2 * K + 4) (by omega)) (by show 0 < 2 * (2 * K + 4) + 1; omega)
    (1 : Fin 2) (0 : Fin 2) (Finset.card_singleton 0) prog hsol
  have hc : ((gonWorld (2 * K + 4) (by omega)).2.2.seq (0 : Fin 2)).card = 2 * (2 * K + 4) + 1 :=
    card_regularPolygon (by omega) 0 one_ne_zero
  have h1 := gon_alphaS (2 * K + 4) (by omega)
  have h2 := gon_muS (2 * K + 4) (by omega)
  omega

/-! ## Refutation 2: condition (3) of Theorem 2 -/

/-- The frame turned by `π`. -/
def turned : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := -1
  orthogonal := by simp

theorem turned_toLocal (x : P) : turned.toLocal x = - x := by
  apply pt_ext <;> simp [toLocal_0, toLocal_1, turned]

theorem turned_toGlobal (x : P) : turned.toGlobal x = - x := by
  have := turned.toGlobal_toLocal (-x)
  rwa [turned_toLocal, neg_neg] at this

section Sym
variable {k c : ℕ}

open Classical in
/-- The symmetric adversary: `i` and `rev i` have frames turned by `π`, until they meet. -/
def advS (x : Fin k → P × Fin c) : PlaneAdv k where
  frames i := if i < i.rev then compassFrame
    else if x i = x i.rev then compassFrame else turned
  travel _ := 1

/-- The points and colours after one round, for the program `f`. -/
def nxt (f : LightView .weak (Fin c) k → (ℕ → Bool) × Fin c × P) (x : Fin k → P × Fin c)
    (i : Fin k) : P × Fin c :=
  (((advS x).frames i).toGlobal (f (viewOf ((advS x).frames i) x i)).2.2,
    (f (viewOf ((advS x).frames i) x i)).2.1)

/-- The configuration is symmetric under the half turn about `0`. -/
def SymC (x : Fin k → P × Fin c) : Prop := ∀ i, x i.rev = (- (x i).1, (x i).2)

/-- Some robot has met its partner. -/
def Met (x : Fin k → P × Fin c) : Prop := ∃ i : Fin k, i ≠ i.rev ∧ x i = x i.rev

variable (f : LightView .weak (Fin c) k → (ℕ → Bool) × Fin c × P) {x : Fin k → P × Fin c}

theorem met_step (h : Met x) : Met (nxt f x) := by
  obtain ⟨i, hi, hc⟩ := h
  refine ⟨i, hi, ?_⟩
  have h1 : (advS x).frames i = compassFrame := by simp [advS, hc]
  have h2 : (advS x).frames i.rev = compassFrame := by simp [advS, hc]
  have hv : viewOf compassFrame x i = viewOf compassFrame x i.rev := by
    unfold viewOf; rw [hc]
  unfold nxt
  rw [h1, h2, hv]

theorem map_rev {β : Type} (g : Fin k → β) :
    (Finset.univ.val.map fun j : Fin k => g j.rev) = Finset.univ.val.map g := by
  have := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := k)))
  rw [Finset.map_val] at this
  conv_rhs => rw [← this, Multiset.map_map]
  rfl

theorem sym_step (h : SymC x) (hm : ¬ Met x) (hk : k % 2 = 0) : SymC (nxt f x) := by
  have hne : ∀ i : Fin k, x i ≠ x i.rev := fun i hi => hm ⟨i, (rev_ne hk i).symm, hi⟩
  have hv : ∀ i, viewOf turned x i.rev = viewOf compassFrame x i := by
    intro i
    have hp : ∀ j : Fin k, turned.toLocal (x j).1 = compassFrame.toLocal (x j.rev).1 := by
      intro j
      rw [turned_toLocal, compassFrame_toLocal, h j]
    have hl : ∀ j : Fin k, (x j).2 = (x j.rev).2 := fun j => by rw [h j]
    unfold viewOf
    congr 1
    · rw [hp, Fin.rev_rev]
    · rw [← map_rev fun j => compassFrame.toLocal (x j).1]
      simp only [hp]
    · rw [← hl i]
    · rw [← map_rev fun j => (compassFrame.toLocal (x j).1, (x j).2)]
      simp only [hp, ← hl]
  have key : ∀ i : Fin k, i < i.rev → nxt f x i.rev = (- (nxt f x i).1, (nxt f x i).2) := by
    intro i hi
    have f1 : (advS x).frames i = compassFrame := by simp [advS, hi]
    have f2 : (advS x).frames i.rev = turned := by
      have h1 : ¬ i.rev < i.rev.rev := by rw [Fin.rev_rev]; exact not_lt.2 hi.le
      simp only [advS, ite_eq_right h1, ite_eq_right (hne i.rev)]
    unfold nxt
    rw [f1, f2, hv, turned_toGlobal, compassFrame_toGlobal]
  intro i
  rcases lt_or_gt_of_ne (rev_ne hk i) with hi | hi
  · have := key i.rev (by rwa [Fin.rev_rev])
    rw [Fin.rev_rev] at this
    rw [this, neg_neg]
  · exact key i hi

/-- Before two partners meet, the number of occupied points is even. -/
theorem even_points (h : SymC x) (hm : ¬ Met x) (hk : k % 2 = 0) :
    Even (Finset.univ.image fun i => (x i).1).card := by
  classical
  have : ((Finset.univ.image fun i => (x i).1).card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun y _ => -y) (fun _ _ => by decide) ?_ ?_ ?_
    · intro y hy _ hy0
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      refine hm ⟨i, (rev_ne hk i).symm, ?_⟩
      rw [h i, hy0]
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨i.rev, Finset.mem_univ _, by rw [h i]⟩
    · intro y _
      exact neg_neg y
  exact (ZMod.natCast_eq_zero_iff_even).1 this

/-- After two partners met, fewer than `k` points are occupied. -/
theorem met_card (h : Met x) : (Finset.univ.image fun i => (x i).1).card < k := by
  classical
  obtain ⟨i, hi, hc⟩ := h
  refine lt_of_le_of_ne ((Finset.card_image_le).trans (by simp)) fun he => ?_
  have : Function.Injective fun i => (x i).1 := by
    have h1 := Finset.card_image_iff.1 (he.trans (by simp : k = (Finset.univ : Finset (Fin k)).card))
    intro a b hab
    exact h1 (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  exact hi (this (congrArg Prod.fst hc))

variable {y : ℕ → Fin k → P × Fin c} (hy : ∀ t, y (t + 1) = nxt f (y t))
include hy

theorem inv_all (h0 : SymC (y 0)) (hk : k % 2 = 0) (t : ℕ) : SymC (y t) ∨ Met (y t) := by
  induction t with
  | zero => exact Or.inl h0
  | succ t ih =>
    rw [hy]
    by_cases hm : Met (y t)
    · exact Or.inr (met_step f hm)
    · exact Or.inl (sym_step f (ih.resolve_right hm) hm hk)

theorem met_later {t : ℕ} (h : Met (y t)) (d : ℕ) : Met (y (t + d)) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [← Nat.add_assoc, hy]; exact met_step f ih

end Sym

theorem no_events_FS : ¬ (partsFS.readings axesFS goalLA).events :=
  fun h => Model.Scheduler.Fsync.eventGuard_iff.mp h.1

/-- **Condition (3) by size** for a half turn: an even team, symmetric about `0`, cannot perform a
sequence with a pattern of odd size and a pattern of size `n`, even FSYNC and rigid. -/
theorem half_turn_impossible (w : SeqWorld) (he : w.1 % 2 = 0)
    (hst : ∀ i, w.2.2.start i.rev = - w.2.2.start i) (a b : Fin w.2.1)
    (ha : ¬ Even (w.2.2.seq a).card) (hb : (w.2.2.seq b).card = w.1)
    (prog : SeqProgram axesFS w.1) : ¬ SeqSolves axesFS goalLA partsFS .direct prog w := by
  intro h
  have h' := h rfl
  rw [ite_eq_right no_events_FS] at h'
  let alg := prog.at w.2.2.data
  let e := fsyncExec (s := .fsync) (m := .rigid) alg (fun c => advS fun j => (c j).1)
    (PlaneInstance.initialConf axesFS alg rfl w.2.2.planeInstance)
  let y : ℕ → Fin w.1 → P × Fin alg.c := fun t j => (e.conf t j).1
  have hy : ∀ t, y (t + 1) = nxt alg.compute (y t) := fun t => funext fun i =>
    step_all (s := .fsync) (m := .rigid) alg (advS (y t)) (e.conf t) i
  obtain ⟨τ, hτ, hq⟩ := h' ⟨e.conf, e.sched, e.adv⟩ rfl (fun _ => rfl)
    (Parts.frames_of_one partsFS (fun t i => by
        refine mem_chiralityFrames_similarity.2 ?_
        show ((advS (y t)).frames i).R.det = 1
        unfold advS
        dsimp only
        split_ifs <;> simp [compassFrame, turned, Matrix.det_fin_two])
      (fun t i => by
        show ((advS (y t)).frames i).scale = 1
        unfold advS
        dsimp only
        split_ifs <;> rfl))
    (fun _ _ => rfl)
  have hm : 0 < w.2.1 := w.2.2.length
  have h0 : SymC (y 0) := fun i => Prod.ext (hst i) rfl
  have h1 := sanity_directSim_card (hq a.1)
  rw [show (⟨a.1 % w.2.1, Nat.mod_lt _ hm⟩ : Fin w.2.1) = a from
    Fin.ext (Nat.mod_eq_of_lt a.2)] at h1
  have hmet : Met (y (τ a.1)) := by
    by_contra hn
    have := even_points ((inv_all alg.compute hy h0 he (τ a.1)).resolve_right hn) hn he
    have h1' : (Finset.univ.image fun i => (y (τ a.1) i).1).card = (w.2.2.seq a).card := h1
    exact ha (h1' ▸ this)
  set I := b.1 + w.2.1 * (a.1 + 1) with hI
  have h2 := sanity_directSim_card (hq I)
  rw [show (⟨I % w.2.1, Nat.mod_lt _ hm⟩ : Fin w.2.1) = b from
    Fin.ext (by rw [hI]; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]), hb] at h2
  have hle : τ a.1 ≤ τ I := by
    refine hτ.monotone ?_
    have h3 : a.1 + 1 ≤ w.2.1 * (a.1 + 1) := Nat.le_mul_of_pos_left _ hm
    omega
  have hl := met_later alg.compute hy hmet (τ I - τ a.1)
  rw [Nat.add_sub_cancel' hle] at hl
  have h4 := met_card hl
  have h5 : (Finset.univ.image fun i => (y (τ I) i).1).card = w.1 := h2
  omega

/-! ### Eight robots on a line, `⟨regular octagon, segment with its middle⟩` -/

/-- The first coordinates of the eight starting points. -/
def f8 : Fin 8 → ℝ := ![-10, -3, -2, -1, 1, 2, 3, 10]

/-- Eight robots on a line, symmetric about the origin. -/
def start8 (i : Fin 8) : P := !₂[f8 i, 0]

theorem start8_inj : Function.Injective start8 := by
  intro i j e
  have := congrArg (fun x : P => x 0) e
  simp only [start8] at this
  fin_cases i <;> fin_cases j <;> simp [f8] at this ⊢ <;> norm_num at this

theorem start8_rev (i : Fin 8) : start8 i.rev = - start8 i := by
  apply pt_ext
  · fin_cases i <;> simp [start8, f8, Fin.rev]
  · simp [start8]

/-- The segment with its middle point: a central pattern of size 3. -/
def seg3 : Finset P := {!₂[-1, 0], !₂[0, 0], !₂[1, 0]}

theorem seg3_ne : (!₂[-1, 0] : P) ≠ !₂[0, 0] ∧ (!₂[-1, 0] : P) ≠ !₂[1, 0] ∧
    (!₂[0, 0] : P) ≠ !₂[1, 0] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg (fun x : P => x 0) h
      norm_num at this

theorem seg3_card : seg3.card = 3 :=
  Finset.card_eq_three.2 ⟨_, _, _, seg3_ne.1, seg3_ne.2.1, seg3_ne.2.2, rfl⟩

theorem seg3_centroid : centroid seg3 = !₂[0, 0] := by
  classical
  have h1 : (!₂[-1, 0] : P) ∉ ({!₂[0, 0], !₂[1, 0]} : Finset P) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨seg3_ne.1, seg3_ne.2.1⟩
  have h2 : (!₂[0, 0] : P) ∉ ({!₂[1, 0]} : Finset P) := by
    simp only [Finset.mem_singleton]; exact seg3_ne.2.2
  have hs : ∑ x ∈ seg3, x = (!₂[-1, 0] : P) + (!₂[0, 0] + !₂[1, 0]) := by
    unfold seg3
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  unfold centroid
  rw [hs]
  apply pt_ext <;> simp

theorem seg3_central : Central seg3 := by
  unfold Central; rw [seg3_centroid]; simp [seg3]

theorem seg3_core : symQ (core seg3) = 2 := by
  classical
  have : core seg3 = {!₂[-1, 0], !₂[1, 0]} := by
    unfold core
    rw [seg3_centroid]
    ext x
    simp only [seg3, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h1 | h1 | h1⟩
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨seg3_ne.1, Or.inl rfl⟩
      · exact ⟨seg3_ne.2.2.symm, Or.inr (Or.inr rfl)⟩
  rw [this]
  exact symQ_pair seg3_ne.2.1

/-- The instance `⟨regular octagon, segment with its middle⟩` from `start8`. -/
def octInst : SeqInstance 8 2 where
  start := start8
  seq := ![regularPolygon 8 0 1, seg3]
  length := by norm_num
  nonempty := by
    intro i
    fin_cases i
    · exact Finset.card_pos.1 (by
        show 0 < (regularPolygon 8 0 1).card
        rw [card_regularPolygon (by omega) 0 one_ne_zero]; omega)
    · exact Finset.card_pos.1 (by show 0 < seg3.card; rw [seg3_card]; omega)
  startDistinct := start8_inj
  consecutive := by
    have hc := card_regularPolygon (k := 8) (by omega) 0 (one_ne_zero (α := ℝ))
    intro i
    fin_cases i
    · exact not_sim_of_card (by
        show (regularPolygon 8 0 1).card ≠ seg3.card
        rw [hc, seg3_card]; omega)
    · exact not_sim_of_card (by
        show seg3.card ≠ (regularPolygon 8 0 1).card
        rw [hc, seg3_card]; omega)

/-- The instance `octInst` with its team and length. -/
def octWorld : SeqWorld := ⟨8, 2, octInst⟩

theorem oct_centroid : centroid (startSet octWorld) = 0 := centroid_sym start8_inj start8_rev

theorem mem_start8 {x : P} (h : x ∈ startSet octWorld) : x 1 = 0 ∧ x 0 ≠ 0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  change Fin 8 at i
  refine ⟨by simp [octWorld, octInst, start8], ?_⟩
  show start8 i 0 ≠ 0
  fin_cases i <;> simp [start8, f8]

theorem oct_centre : centroid (startSet octWorld) ∉ startSet octWorld := by
  rw [oct_centroid]
  exact fun h => (mem_start8 h).2 rfl

theorem oct_start_card : (startSet octWorld).card = 8 := by
  show (Finset.univ.image start8).card = 8
  rw [Finset.card_image_of_injective _ start8_inj]; simp

theorem oct_symQ : symQ (startSet octWorld) = 2 := by
  have hne : (startSet octWorld).Nonempty := Finset.card_pos.1 (by rw [oct_start_card]; omega)
  apply le_antisymm
  · by_contra hq
    push Not at hq
    have hr := isRotSym_symQ hne
    have hmem : (!₂[10, 0] : P) ∈ startSet octWorld :=
      Finset.mem_image.2 ⟨(7 : Fin 8), Finset.mem_univ _, by
        apply pt_ext <;> simp [octWorld, octInst, start8, f8]⟩
    have h1 := Finset.mem_image_of_mem
      (rotAbout (centroid (startSet octWorld)) (2 * Real.pi / symQ (startSet octWorld))) hmem
    rw [show (startSet octWorld).image _ = startSet octWorld from hr, oct_centroid] at h1
    have h2 := (mem_start8 h1).1
    simp [rotAbout] at h2
    have hq' : (3 : ℝ) ≤ symQ (startSet octWorld) := by exact_mod_cast hq
    have hpi := Real.pi_pos
    have : 0 < Real.sin (2 * Real.pi / symQ (startSet octWorld)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact this.ne' h2
  · refine le_symQ (by omega) (by rw [oct_start_card]; omega) oct_centre ?_
    unfold IsRotSym
    rw [oct_centroid, sanity_angle_two]
    have hrot : ∀ x : P, rotAbout 0 Real.pi x = - x := by
      intro x; apply pt_ext <;> simp [rotAbout]
    ext x
    simp only [Finset.mem_image, hrot]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨Fin.rev (n := 8) i, Finset.mem_univ _, start8_rev i⟩
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨_, Finset.mem_image.2 ⟨Fin.rev (n := 8) i, Finset.mem_univ _, rfl⟩, ?_⟩
      show - start8 (Fin.rev i) = start8 i
      exact (congrArg Neg.neg (start8_rev i)).trans (neg_neg _)

theorem oct_alpha : alpha (startSet octWorld) = 4 := by
  rw [alpha_formula (Finset.card_pos.1 (by rw [oct_start_card]; omega)), ite_eq_right oct_centre,
    oct_symQ, oct_start_card]

theorem oct_alphaS : alphaS octWorld.2.2.seq ≤ 3 := by
  refine Finset.sup_le fun i _ => ?_
  change Fin 2 at i
  fin_cases i
  · show alpha (regularPolygon 8 0 1) ≤ 3
    rw [alpha_regularPolygon (by omega) 0 one_pos]; omega
  · exact (alpha_le_card _).trans seg3_card.le

/-- The instance satisfies the printed conditions of `F(Γ)`. -/
theorem oct_printed : FeasiblePrinted octWorld := by
  classical
  refine ⟨fun i => ?_, fun j => ?_, fun h => ?_⟩
  · change Fin 2 at i
    fin_cases i
    · exact (card_regularPolygon (k := 8) (by omega) 0 one_ne_zero).le
    · exact seg3_card.le.trans (by show 3 ≤ 8; omega)
  · rw [oct_symQ]
    change Fin 2 at j
    fin_cases j
    · show 2 ∣ symQ (core (regularPolygon 8 0 1))
      have : core (regularPolygon 8 0 1) = regularPolygon 8 0 1 := by
        unfold core
        rw [centroid_regularPolygon (by omega) 0 one_ne_zero]
        exact Finset.erase_eq_of_notMem (centre_not_mem_regularPolygon (by omega) 0 one_ne_zero)
      rw [this, symQ_regularPolygon (by omega) 0 one_pos]
      norm_num
    · show 2 ∣ symQ (core seg3)
      rw [seg3_core]
  · have := h.2.2
    rw [oct_alpha] at this
    have := oct_alphaS
    omega

/-- **Theorem 17 is false for `F(Γ)` as printed**: the instance has none of the three forbidden
conditions, and no luminous program performs it, even FSYNC and rigid, with any palette. -/
theorem thm17_printed_false : ∃ w : SeqWorld, FeasiblePrinted w ∧ ¬ Feasible w ∧
    ∀ prog : SeqProgram axesFS w.1, ¬ SeqSolves axesFS goalLA partsFS .direct prog w := by
  have hc : (octWorld.2.2.seq (0 : Fin 2)).card = 8 :=
    card_regularPolygon (k := 8) (by omega) 0 one_ne_zero
  refine ⟨octWorld, oct_printed, fun h => h.mixedSize ⟨⟨⟨(1 : Fin 2), seg3_central⟩, (0 : Fin 2), ?_⟩,
    by rw [oct_symQ]; omega, (0 : Fin 2), hc⟩, ?_⟩
  · show ¬ centroid (regularPolygon 8 0 1) ∈ regularPolygon 8 0 1
    rw [centroid_regularPolygon (by omega) 0 one_ne_zero]
    exact centre_not_mem_regularPolygon (by omega) 0 one_ne_zero
  · refine half_turn_impossible octWorld (by show 8 % 2 = 0; rfl)
      start8_rev (1 : Fin 2) (0 : Fin 2) ?_ hc
    show ¬ Even seg3.card
    rw [seg3_card]; decide

/-! ## One protocol that solves one instance of the class and fails on another -/

open MobilityMatters.Assemble.Plane.Sequence.NonVacuity in
/-- The two-colour program of hub task 3301, for every team. -/
def apexProg : SeqProgram axesLA 0 where
  c := 2
  init := fun _ => false
  initLight := (0 : Fin 2)
  compute := fun _ v => stepCore v.own v.ownLight (v.seen.image Prod.fst)

theorem apex_admissible (k : ℕ) : SeqAdmissible axesLA partsLA k (run apexProg k) :=
  ⟨MobilityMatters.Common.lightConstraint_both _, by intro S s s' v; rfl⟩

/-- The protocol that uses `apexProg` for every sequence. -/
def apexA : Protocol := fun _ => ⟨apexProg, apex_admissible⟩

/-- The instance of hub task 3301: three robots, two triangles in turn. -/
def triWorld : SeqWorld := ⟨3, 4, NonVacuity.instLA⟩

open MobilityMatters.Assemble.Plane.Sequence.NonVacuity in
theorem symQ_setA : symQ setA = 1 := by
  classical
  have n1 : (a0 : P) ≠ b0 := fun h => by have := congrArg (fun x : P => x 0) h; norm_num at this
  have n2 : (a0 : P) ≠ y1 := fun h => by have := congrArg (fun x : P => x 0) h; norm_num at this
  have n3 : (b0 : P) ≠ y1 := fun h => by have := congrArg (fun x : P => x 0) h; norm_num at this
  have hc : setA.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩
  have hs : ∑ x ∈ setA, x = a0 + (b0 + y1) := by
    unfold setA
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
      Finset.sum_singleton]
  have c0 : centroid setA 0 = 0 := by unfold centroid; rw [hs, hc]; simp
  have c1 : centroid setA 1 = 1 := by unfold centroid; rw [hs, hc]; simp
  have hne : setA.Nonempty := Finset.card_pos.1 (by omega)
  have key : ∀ q : ℕ, IsRotSym setA q →
      rotAbout (centroid setA) (2 * Real.pi / q) y1 ∈ setA := by
    intro q hq
    have := Finset.mem_image_of_mem (rotAbout (centroid setA) (2 * Real.pi / q))
      (show y1 ∈ setA by simp [setA])
    rwa [show setA.image _ = setA from hq] at this
  have hmem : ∀ x ∈ setA, x 1 = 0 ∨ x 1 = 3 := by
    intro x hx
    simp only [setA, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hr := isRotSym_symQ hne
  have h1 := one_le_symQ hne
  have h2 := symQ_le_card setA
  rw [hc] at h2
  interval_cases h : symQ setA
  · rfl
  · have := hmem _ (key 2 hr)
    rw [sanity_angle_two] at this
    simp [rotAbout, c0, c1] at this
    norm_num at this
  · have e : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
    have h4 := key 3 hr
    rw [e] at h4
    have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hv : (rotAbout (centroid setA) (Real.pi - Real.pi / 3) y1) 0 = - √3 := by
      simp [rotAbout, c0, c1, Real.sin_pi_sub, Real.cos_pi_sub]; ring
    have hsq : (rotAbout (centroid setA) (Real.pi - Real.pi / 3) y1) 0 ^ 2 = 3 := by
      rw [hv, neg_sq, hs3]
    have hm0 : ∀ x ∈ setA, x 0 ^ 2 ≤ 1 := by
      intro x hx
      simp only [setA, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    have := hm0 _ h4
    rw [hsq] at this
    norm_num at this

/-- The class of the model is not empty. -/
theorem triWorld_feasible : Feasible triWorld := by
  have hstart : startSet triWorld = NonVacuity.setA := by
    ext x
    simp only [startSet, triWorld, NonVacuity.instLA, NonVacuity.setA, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, h⟩
      change Fin 3 at i
      fin_cases i
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    · rintro (h | h | h)
      · exact ⟨(0 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩
      · exact ⟨(1 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩
      · exact ⟨(2 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩
  have hq : symQ (startSet triWorld) = 1 := by rw [hstart]; exact symQ_setA
  refine ⟨⟨fun i => ?_, fun j => by rw [hq]; exact one_dvd _,
    fun h => by rw [hq] at h; exact absurd h.2.1 (by norm_num)⟩,
    fun h => by rw [hq] at h; exact absurd h.2.1 (by norm_num), fun _ _ => hq⟩
  change Fin 4 at i
  fin_cases i <;> exact Finset.card_le_three

/-- A protocol, solving an instance of the class. -/
theorem apex_solves : model_lights_async.Solves apexA ⟨triWorld, triWorld_feasible⟩ :=
  NonVacuity.seqSolves_LA

/-- The same protocol fails on another instance: nine robots, `⟨9-gon, point⟩`, two colours. -/
theorem apex_fails : ¬ model_lights_async.Solves apexA
    ⟨gonWorld 4 (by omega), (gon_feasible 4 (by omega)).2⟩ := by
  intro h
  have h1 := point_colours (gonWorld 4 (by omega)) (by show 0 < 9; omega) (1 : Fin 2) (0 : Fin 2)
    (Finset.card_singleton 0) _ h
  have h2 : ((gonWorld 4 (by omega)).2.2.seq (0 : Fin 2)).card = 9 :=
    card_regularPolygon (k := 9) (by omega) 0 one_ne_zero
  rw [h2] at h1
  exact absurd h1 (by show ¬ 9 ≤ 4 * 2; omega)

/-- No single program (one palette) performs every feasible sequence. -/
theorem no_single_program : ¬ ∃ u : Uniform, ∀ w, Feasible w →
    SeqSolves axesLA goalLA partsLA .direct (run u.1 w.1) w := by
  rintro ⟨u, h⟩
  have h1 := point_colours (gonWorld (2 * u.1.c + 1) (by omega))
    (by show 0 < 2 * (2 * u.1.c + 1) + 1; omega) (1 : Fin 2) (0 : Fin 2)
    (Finset.card_singleton 0) _ (h _ (gon_feasible _ _).2)
  have h2 : ((gonWorld (2 * u.1.c + 1) (by omega)).2.2.seq (0 : Fin 2)).card =
      2 * (2 * u.1.c + 1) + 1 := card_regularPolygon (by omega) 0 one_ne_zero
  have h3 : (run u.1 (gonWorld (2 * u.1.c + 1) (by omega)).1).c = u.1.c := rfl
  omega

end
end MobilityMatters.Survey.PatternSequences.LightsAsyncModel
