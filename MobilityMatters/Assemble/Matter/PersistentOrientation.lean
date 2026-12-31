module

public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial

@[expose] public section

/-!
# Programmable matter: persistent local orientations (hub task 788, engine finding E2)

**The finding (E2, hub task 272, `engine_findings.json` entry 319).**  In the amoebot engine the
adversary's choice `Adv := ι → LocalOrientation` (`Matter/LCM.lean`, `amoebaSystem`) is made anew
in every round, and the environment `Amoebot.env` only asks `∀ t, P.orientation.holds (e.adv t)`:
the adversary may relabel the ports of a particle at every activation.  The sources fix the port
labelling of every particle for the whole execution:

* [Briones2023Asynchronous] Cor. 6 (p. 16), with §§2–3 (pp. 3–5), §4 (p. 7), §7 (p. 15); Thm. 3
  (p. 14) and its 2D Cor. 4 (p. 15): for every assignment of *assorted local orientations fixed
  throughout the execution* (2D: each particle chooses a rotation and a reflection once).
* [Gastineau2019Leader] §2 (p. 4), Thm. 1 (p. 7), Lem. 1 (p. 12), Prop. 1 (p. 13): every *fixed*
  port labelling with the same cyclic direction and an arbitrary per-particle offset.

**This file (the approved #788 contract, coordinator ruling of 8 Dec 2026).**

* `persistentEnv P e`: the persistent refinement of `Amoebot.env`: the same scheduler/activation
  and fault checks, and one tuple of local orientations `f`, allowed by the orientation, used in
  every round.  The adversary chooses `f` once; the universal run check still ranges over every
  allowed `f`.
* `persistentEnv_iff`: persistent env = old env ∧ `FramePersistent e` (`∀ t, e.adv t = e.adv 0`);
  `persistentEnv.env` forgets to the old env; `env_iff_persistentEnv` is the exact recovery of the
  old reading on its stated subcase (constant-frame runs).
* `persistentReadings P`: `P.readings` with only `env` replaced (`Amoebot.Readings`,
  `restrictedOf`, `setParticles` exist as named; a `Readings`-level override suffices);
  `runAdmissible_iff`, `runAdmissible_iff_of_frame` (the same equivalence for
  `Readings.runAdmissible` with the unchanged initialization); the opt-in assembler
  `assembleTPersistent` (`restrictedOf` at the persistent readings), wired into no builder here.
* `freeze`, `SchedOnly`, `persistentEnv_freeze`: every run of the old reading has a constant-frame
  counterpart from the same start under the same schedule (frames of round 0), when the
  scheduler/activation check reads only the schedule (`schedOnly_of_plain_atomic`: the
  `Sequential` scheduler with the `Adversarial` activation).
* Nonemptiness: `exists_runAdmissible_aligned`, a constant-frame (aligned), fault-free, sequential
  run of any program from any instance with a particle.
* The separating execution `sepExec` (2D, triangular lattice): two contracted particles at `(0,0)`
  and `(1,0)`, the stationary program `stayAlg`, `sequentialSched 2`, both frames `(rot 0, no
  flip)` in every round except particle 0 at round 2 with `rot 1`.  Particle 0 acts at rounds 0 and
  2; its local port 0 sees the occupied node `(1,0)` at round 0 and the empty node `(0,1)` at
  round 2.  `sepExec_env`: the old environment admits it (for every orientation meaning allowing
  common chirality, so `none` and `chirality`); `sepExec_not_persistent`: the persistent one does
  not; `constExec_persistentEnv`: the otherwise identical constant-frame run is admitted by both.
  This separates the environments; it refutes no published election theorem.
* Gastineau Lem. 1 test (triangular): `localLabels_rot` — for two unreflected frames the local
  labels of a fixed set of global directions differ by a cyclic shift of `ZMod 6`;
  `card_localLabels_rot`, `isCycInterval_localLabels_rot`, `cycAdj_shift`: cardinality,
  being a cyclic interval and cyclic adjacency are invariant under that shift.
* Frame interface bridge (`ObjectView.lean` takes one fixed `frame : ι → LocalOrientation`):
  the shared predicate `FrameAllowed P frame`; no trace equivalence is claimed.

**Direction of transfer.** Persistence removes adversary power (`persistentEnv.env`).  An *upper*
row (universal correctness, a time bound) proved with the per-round adversary transfers to the
persistent reading (`solves_persistent`, `timeBound_persistent`, `time_persistent_le`, given a
persistent admitted run, which `persistentEnv_freeze` supplies under `SchedOnly`).  A *lower* row
(an impossibility or lower bound) proved against the per-round adversary does **not** transfer:
its witness may use relabelling (as `sepExec` does); a lower row needs a new proof here.

| Source / item | Lean name | Status |
|---|---|---|
| fixed local orientations (Briones p. 3, Gastineau p. 4) | `persistentEnv`, `FramePersistent` | DEFINED |
| refinement and exact recovery on constant-frame runs | `persistentEnv_iff`, `persistentEnv.env`, `env_iff_persistentEnv` | PROVED |
| `Readings.runAdmissible` equivalence | `runAdmissible_iff`, `runAdmissible_iff_of_frame` | PROVED |
| opt-in assembler | `persistentReadings`, `persistentReadings_setParticles`, `assembleTPersistent` | DEFINED (wired into no builder) |
| upper-row transfer | `solves_persistent`, `timeBound_persistent`, `time_persistent_le`, `persistentEnv_freeze` | PROVED |
| nonemptiness | `exists_runAdmissible_aligned` | PROVED |
| separating execution (2D) | `sepExec_env`, `sepExec_not_persistent`, `sepExec_look_round0`, `sepExec_look_round2`, `constExec_persistentEnv` | PROVED |
| Gastineau Lem. 1 test is rotation invariant (triangular) | `localLabels_rot`, `card_localLabels_rot`, `isCycInterval_localLabels_rot`, `cycAdj_shift` | PROVED |
| Briones Cor. 6 / Thm. 3 / Cor. 4 rows | — | WITHHELD (E1 and canonical-model requirements remain; #272, #275) |
| Gastineau result and moves rows | — | WITHHELD (neighbour states, E1) |
| Gastineau Algorithm 4 stored parent port (§G pp. 13–14) | — | NOT FAITHFUL (engine E2) in the per-round model; outside the Algorithm 1 row |
| square, king (Gastineau) and FCC (Briones) cases | — | WITHHELD (this component is 2D triangular only) |

No row is booked or restated by this file.
-/

namespace MobilityMatters.Assemble.Matter.PersistentOrientation

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Amoebot

/-! ## The persistent environment -/

/-- The local orientations of a run are **persistent**: those of every round are those of
round `0`. -/
def FramePersistent {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  ∀ t, e.adv t = e.adv 0

/-- A fixed frame tuple is **allowed** by the orientation of the parts: the predicate shared with
the fixed-frame engine of `ObjectView.lean` (its argument `frame : ι → LocalOrientation`). -/
def FrameAllowed (P : Parts) {ι : Type} (frame : ι → LocalOrientation) : Prop :=
  P.orientation.holds frame

/-- The **persistent environment**: the scheduler/activation and fault checks of `Amoebot.env`,
and one tuple of local orientations, allowed by the orientation, used in every round. -/
def persistentEnv (P : Parts) {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  P.activation.run P.scheduler e ∧ MatterFaults.holdsRun 0 e ∧
    ∃ f : Fin n → LocalOrientation, FrameAllowed P f ∧ ∀ t, e.adv t = f

section Env

variable {P : Parts} {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
  {e : Execution (amoebaSystem (Fin n)) alg}

/-- The persistent environment is the old environment on runs with persistent frames. -/
theorem persistentEnv_iff : persistentEnv P e ↔ env P e ∧ FramePersistent e := by
  constructor
  · rintro ⟨ha, hf, f, hfa, hfe⟩
    refine ⟨⟨ha, hf, fun t => ?_⟩, fun t => by rw [hfe t, hfe 0]⟩
    rw [hfe t]; exact hfa
  · rintro ⟨⟨ha, hf, ho⟩, hp⟩
    exact ⟨ha, hf, e.adv 0, ho 0, hp⟩

/-- Persistence only removes adversary power: a persistent run is a run of the old reading. -/
theorem persistentEnv.env (h : persistentEnv P e) : env P e :=
  (persistentEnv_iff.mp h).1

/-- **Exact recovery** of the old reading on its stated subcase: on runs with persistent frames
the old and the persistent environments agree. -/
theorem env_iff_persistentEnv (hp : FramePersistent e) : env P e ↔ persistentEnv P e :=
  ⟨fun h => persistentEnv_iff.mpr ⟨h, hp⟩, persistentEnv.env⟩

end Env

/-! ## The persistent readings and the opt-in assembler -/

/-- The readings of the parts with only the environment made persistent. -/
def persistentReadings (P : Parts) : Readings :=
  { P.readings with env := fun _ _ _ e => persistentEnv P e }

section Readings

variable {P : Parts} {k q : ℕ} {p : MatterProgram k q} {w : MatterInstance}
  {e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)}

/-- `Readings.runAdmissible` at the persistent readings: the same initialization, the old
environment, and persistent frames. -/
theorem runAdmissible_iff :
    (persistentReadings P).runAdmissible p w e ↔
      P.readings.runAdmissible p w e ∧ FramePersistent e := by
  show (_ ∧ persistentEnv P e) ↔ (_ ∧ env P e) ∧ _
  rw [persistentEnv_iff]
  tauto

/-- On runs with persistent frames the two `runAdmissible` agree. -/
theorem runAdmissible_iff_of_frame (hp : FramePersistent e) :
    (persistentReadings P).runAdmissible p w e ↔ P.readings.runAdmissible p w e := by
  rw [runAdmissible_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩

/-- **Upper rows transfer**: universal correctness under the per-round adversary gives it under
persistent frames, given one persistent admitted run. -/
theorem solves_persistent (h : P.readings.solves p w)
    (hne : ∃ e, (persistentReadings P).runAdmissible p w e) :
    (persistentReadings P).solves p w :=
  ⟨hne, fun e he => h.2 e (runAdmissible_iff.mp he).1⟩

/-- **Upper rows transfer**: a time bound under the per-round adversary is one under persistent
frames, given one persistent admitted run. -/
theorem timeBound_persistent {m : ℕ} (h : P.readings.TimeBound p w m)
    (hne : ∃ e, (persistentReadings P).runAdmissible p w e) :
    (persistentReadings P).TimeBound p w m :=
  ⟨hne, fun e he => h.2 e (runAdmissible_iff.mp he).1⟩

/-- The time of the persistent reading is at most any per-round time bound. -/
theorem time_persistent_le {m : ℕ} (h : P.readings.TimeBound p w m)
    (hne : ∃ e, (persistentReadings P).runAdmissible p w e) :
    (persistentReadings P).time p w ≤ m :=
  Readings.time_le _ (timeBound_persistent h hne)

end Readings

/-- The admissible programs of the persistent readings are those of the parts. -/
theorem persistentReadings_setParticles (P : Parts) : (persistentReadings P).SetParticles :=
  fun _ _ _ hp _ hn => ⟨hn, hp.2⟩

/-- The **opt-in assembler** with persistent local orientations: `assembleT` at the persistent
readings.  No generated builder uses it here (generator wiring is coordinated separately). -/
noncomputable def assembleTPersistent (axes : MatterAxes) (goal : MatterGoal) (P : Parts) :
    Model :=
  restrictedOf (axesToAssumptions axes goal) (persistentReadings P)
    (persistentReadings_setParticles P)

/-! ## Freezing the frames of a run -/

/-- The run from the same start under the same schedule with the frames of round `0` in every
round. -/
noncomputable def freeze {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Execution (amoebaSystem (Fin n)) alg :=
  execOf alg e.sched (fun _ => e.adv 0) (e.conf 0)

theorem freeze_framePersistent {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : FramePersistent (freeze e) :=
  fun _ => rfl

/-- The scheduler/activation check of the parts reads only the round schedule. -/
def SchedOnly (P : Parts) : Prop :=
  ∀ {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e e' : Execution (amoebaSystem (Fin n)) alg), e.sched = e'.sched →
    (P.activation.run P.scheduler e ↔ P.activation.run P.scheduler e')

/-- A plain activation over an atomic scheduler (`Adversarial` over `Sequential`) reads only the
schedule. -/
theorem schedOnly_of_plain_atomic {P : Parts} (ha : P.activation.Plain)
    (hs : P.scheduler.Atomic) : SchedOnly P := by
  intro n S alg e e' h
  rw [ha P.scheduler e, ha P.scheduler e', hs.2 e, hs.2 e', h]

/-- Every run of the old reading has a persistent counterpart (frames of round `0`). -/
theorem persistentEnv_freeze {P : Parts} (hP : SchedOnly P) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} {e : Execution (amoebaSystem (Fin n)) alg}
    (h : env P e) : persistentEnv P (freeze e) :=
  ⟨(hP (freeze e) e rfl).mpr h.1, h.2.1, e.adv 0, h.2.2 0, fun _ => rfl⟩

/-- Under `SchedOnly`, an admitted per-round run gives an admitted persistent run. -/
theorem runAdmissible_freeze {P : Parts} (hP : SchedOnly P) {k q : ℕ} {p : MatterProgram k q}
    {w : MatterInstance} {e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)}
    (h : P.readings.runAdmissible p w e) :
    (persistentReadings P).runAdmissible p w (freeze e) :=
  ⟨h.1, persistentEnv_freeze hP h.2⟩

/-- **Nonemptiness**: a constant-frame (aligned), fault-free, sequential run of any program from
any instance with a particle is admitted by the persistent reading. -/
theorem exists_runAdmissible_aligned {P : Parts} (hal : P.orientation.AdmitsAligned)
    (ha : P.activation.Plain) (hs : P.scheduler.Atomic) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (hn : 0 < w.n) :
    ∃ e, (persistentReadings P).runAdmissible p w e := by
  refine ⟨execOf (p.toAlgorithm w.n) (sequentialSched w.n hn)
    (fun _ _ => (⟨0, false⟩ : LocalOrientation))
    (initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n) (fun i => w.init i)),
    rfl, ?_, rfl, fun _ => ⟨0, false⟩, hal, fun _ => rfl⟩
  exact (ha P.scheduler _).mpr ((hs.2 _).mpr (sequentialSched_isSequential w.n hn))

/-! ## The separating execution (2D, triangular lattice) -/

/-- The stationary program: every particle stays. -/
def stayAlg : Algorithm (amoebaSystem (Fin 2)) Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), .stay)

/-- Two contracted particles at `(0,0)` and `(1,0)`. -/
def sepStart : Configuration (amoebaSystem (Fin 2)) Unit :=
  fun i => match i with
    | ⟨0, _⟩ => (((⟨(0, 0), none⟩ : Amp), ()), ())
    | ⟨1, _⟩ => (((⟨(1, 0), none⟩ : Amp), ()), ())

/-- The aligned frames: local direction `0` is east, no reflection. -/
def aligned : Fin 2 → LocalOrientation := fun _ => ⟨0, false⟩

/-- The relabelled frames of round `2`: particle `0` is rotated by one direction. -/
def rotated : Fin 2 → LocalOrientation := fun i => if i = 0 then ⟨1, false⟩ else ⟨0, false⟩

/-- The adversary's frames: aligned in every round but round `2`. -/
def sepAdv : ℕ → Fin 2 → LocalOrientation := fun t => if t = 2 then rotated else aligned

/-- The **separating execution**. -/
noncomputable def sepExec : Execution (amoebaSystem (Fin 2)) stayAlg :=
  execOf stayAlg (sequentialSched 2 (by norm_num)) sepAdv sepStart

/-- The otherwise identical constant-frame execution. -/
noncomputable def constExec : Execution (amoebaSystem (Fin 2)) stayAlg :=
  execOf stayAlg (sequentialSched 2 (by norm_num)) (fun _ => aligned) sepStart

/-- The stationary program leaves every configuration unchanged. -/
theorem step_stay (active : Set (Fin 2)) (adv : Fin 2 → LocalOrientation)
    (c : Configuration (amoebaSystem (Fin 2)) Unit) :
    step (amoebaSystem (Fin 2)) stayAlg active adv c = c := by
  funext i
  by_cases hi : i ∈ active
  · simp only [step, ite_eq_left_of_eq_true _ _ (eq_true hi), stayAlg, amoebaSystem, moveFrom]
  · exact step_inactive _ _ _ _ _ hi

theorem sepExec_conf (t : ℕ) : sepExec.conf t = sepStart := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sepExec.step_eq t, ih, step_stay]

/-- Particle `0` acts in rounds `0` and `2`. -/
theorem sepExec_acts : (0 : Fin 2) ∈ sepExec.sched 0 ∧ (0 : Fin 2) ∈ sepExec.sched 2 := by
  constructor <;> rfl

theorem sepStart_contracted (k : Fin 2) : (sepStart k).1.1.tail = none := by
  fin_cases k <;> rfl

/-- At round `0`, the local port `0` of particle `0` reaches `(1,0)`. -/
theorem sepExec_port_round0 :
    (sepStart 0).1.1.neighbour (sepExec.adv 0 0) 0 = (1, 0) := by decide

/-- At round `2`, the local port `0` of particle `0` reaches `(0,1)`. -/
theorem sepExec_port_round2 :
    (sepStart 0).1.1.neighbour (sepExec.adv 2 0) 0 = (0, 1) := by decide

/-- At round `0`, particle `0` sees a contracted neighbour at its local port `0`. -/
theorem sepExec_look_round0 :
    (amoebaSystem (Fin 2)).look (sepExec.adv 0) (fun j => (sepExec.conf 0 j).1) 0 0 =
      .otherContracted := by
  rw [sepExec_conf]
  show lookFrom (fun j => (sepStart j).1.1) (sepStart 0).1.1 (sepExec.adv 0 0) 0 = _
  have hx := sepExec_port_round0
  have hex : ∃ k, (sepStart 0).1.1.neighbour (sepExec.adv 0 0) 0 ∈ (sepStart k).1.1.occupied :=
    ⟨1, by rw [hx]; decide⟩
  have hno : (sepStart 0).1.1.neighbour (sepExec.adv 0 0) 0 ∉ (sepStart 0).1.1.occupied := by
    rw [hx]; decide
  unfold lookFrom
  simp only [hno, ite_false, dite_eq_left_of_eq_true (eq_true hex), sepStart_contracted, ite_true]

/-- At round `2`, particle `0` sees an empty node at its local port `0`. -/
theorem sepExec_look_round2 :
    (amoebaSystem (Fin 2)).look (sepExec.adv 2) (fun j => (sepExec.conf 2 j).1) 0 0 =
      .empty := by
  rw [sepExec_conf]
  show lookFrom (fun j => (sepStart j).1.1) (sepStart 0).1.1 (sepExec.adv 2 0) 0 = _
  have hx := sepExec_port_round2
  have hex : ¬ ∃ k, (sepStart 0).1.1.neighbour (sepExec.adv 2 0) 0 ∈
      (sepStart k).1.1.occupied := by
    rintro ⟨k, hk⟩
    rw [hx] at hk
    fin_cases k <;> revert hk <;> decide
  have hno : (sepStart 0).1.1.neighbour (sepExec.adv 2 0) 0 ∉ (sepStart 0).1.1.occupied := by
    rw [hx]; decide
  unfold lookFrom
  simp only [hno, ite_false, dite_eq_right_of_eq_false (eq_false hex)]

/-- The old environment admits the separating execution, for every orientation that allows
common chirality (`none`, `chirality`), the plain activation and an atomic scheduler. -/
theorem sepExec_env {P : Parts} (hc : P.orientation.OfChirality) (ha : P.activation.Plain)
    (hs : P.scheduler.Atomic) : env P sepExec := by
  refine ⟨(ha P.scheduler _).mpr ((hs.2 _).mpr (sequentialSched_isSequential 2 (by norm_num))), rfl,
    fun t => hc _ ?_⟩
  intro i
  show (sepAdv t i).flip = false
  unfold sepAdv rotated aligned
  by_cases ht : t = 2
  · simp only [ht, ite_true]
    split_ifs <;> rfl
  · simp only [ht, ite_false]

/-- The persistent environment excludes the separating execution. -/
theorem sepExec_not_persistent (P : Parts) : ¬ persistentEnv P sepExec := by
  intro h
  have h2 := congrFun ((persistentEnv_iff.mp h).2 2) 0
  have h3 : (sepExec.adv 2 0).rot = (sepExec.adv 0 0).rot := by rw [h2]
  exact absurd h3 (by decide)

/-- The constant-frame execution is admitted by the persistent (hence the old) environment. -/
theorem constExec_persistentEnv {P : Parts} (hal : P.orientation.AdmitsAligned)
    (ha : P.activation.Plain) (hs : P.scheduler.Atomic) : persistentEnv P constExec :=
  ⟨(ha P.scheduler _).mpr ((hs.2 _).mpr (sequentialSched_isSequential 2 (by norm_num))), rfl,
    aligned, hal, fun _ => rfl⟩

/-- At the variants `none` and `chirality` (with the `Adversarial` activation and the
`Sequential` scheduler) the two environments differ. -/
theorem env_ne_persistentEnv_none (P : Parts)
    (ho : P.orientation = Assumptions.Model.Orientation.None.meaning)
    (ha : P.activation = Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning)
    (hs : P.scheduler = Assumptions.Model.Scheduler.Sequential.meaning) :
    env P sepExec ∧ ¬ persistentEnv P sepExec := by
  refine ⟨sepExec_env ?_ ?_ ?_, sepExec_not_persistent P⟩
  · rw [ho]; exact Assumptions.Model.Orientation.None.ofChirality
  · rw [ha]; exact Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain
  · rw [hs]; exact Assumptions.Model.Scheduler.Sequential.atomic

theorem env_ne_persistentEnv_chirality (P : Parts)
    (ho : P.orientation = Assumptions.Model.Orientation.Chirality.meaning)
    (ha : P.activation = Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning)
    (hs : P.scheduler = Assumptions.Model.Scheduler.Sequential.meaning) :
    env P sepExec ∧ ¬ persistentEnv P sepExec := by
  refine ⟨sepExec_env ?_ ?_ ?_, sepExec_not_persistent P⟩
  · rw [ho]; exact Assumptions.Model.Orientation.Chirality.ofChirality
  · rw [ha]; exact Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain
  · rw [hs]; exact Assumptions.Model.Scheduler.Sequential.atomic

/-! ## The Gastineau Lemma 1 test is invariant under a cyclic shift (triangular lattice) -/

/-- The cyclic interval of `len` ports from `a`. -/
def cycInterval (a : ZMod 6) (len : ℕ) : Finset (ZMod 6) :=
  (Finset.range len).image fun i : ℕ => a + (i : ZMod 6)

/-- A set of ports is a cyclic interval. -/
def IsCycInterval (C : Finset (ZMod 6)) : Prop := ∃ a len, C = cycInterval a len

/-- Two ports are cyclically adjacent. -/
def CycAdj (x y : ZMod 6) : Prop := y = x + 1 ∨ x = y + 1

/-- The local labels a frame gives to a set of global directions. -/
def localLabels (o : LocalOrientation) (G : Finset (ZMod 6)) : Finset (ZMod 6) :=
  Finset.univ.filter fun i => o.toGlobal i ∈ G

theorem cycInterval_shift (a r : ZMod 6) (len : ℕ) :
    (cycInterval a len).image (· + r) = cycInterval (a + r) len := by
  unfold cycInterval
  rw [Finset.image_image]
  congr 1
  funext i
  simp only [Function.comp]
  ring

theorem image_shift_shift (C : Finset (ZMod 6)) (r : ZMod 6) :
    (C.image (· + r)).image (· + -r) = C := by
  rw [Finset.image_image]
  have : ((· + -r) ∘ (· + r) : ZMod 6 → ZMod 6) = id := by
    funext x; simp
  rw [this, Finset.image_id]

theorem isCycInterval_shift_iff (C : Finset (ZMod 6)) (r : ZMod 6) :
    IsCycInterval (C.image (· + r)) ↔ IsCycInterval C := by
  constructor
  · rintro ⟨a, len, h⟩
    refine ⟨a + -r, len, ?_⟩
    rw [← image_shift_shift C r, h, cycInterval_shift]
  · rintro ⟨a, len, rfl⟩
    exact ⟨a + r, len, cycInterval_shift a r len⟩

theorem card_shift (C : Finset (ZMod 6)) (r : ZMod 6) : (C.image (· + r)).card = C.card :=
  Finset.card_image_of_injective _ (add_left_injective r)

theorem cycAdj_shift (x y r : ZMod 6) : CycAdj (x + r) (y + r) ↔ CycAdj x y := by
  simp only [CycAdj, add_right_comm _ r 1, add_left_inj]

/-- For two unreflected frames, the local labels of a fixed set of global directions differ by
the cyclic shift `o.rot - o'.rot`. -/
theorem localLabels_rot (o o' : LocalOrientation) (ho : o.flip = false) (ho' : o'.flip = false)
    (G : Finset (ZMod 6)) :
    localLabels o' G = (localLabels o G).image (· + (o.rot - o'.rot)) := by
  ext x
  simp only [localLabels, LocalOrientation.toGlobal, ho, ho', Bool.false_eq_true, ite_false,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    refine ⟨x - (o.rot - o'.rot), ?_, by ring⟩
    convert h using 1
    ring
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    ring

theorem card_localLabels_rot (o o' : LocalOrientation) (ho : o.flip = false)
    (ho' : o'.flip = false) (G : Finset (ZMod 6)) :
    (localLabels o' G).card = (localLabels o G).card := by
  rw [localLabels_rot o o' ho ho', card_shift]

theorem isCycInterval_localLabels_rot (o o' : LocalOrientation) (ho : o.flip = false)
    (ho' : o'.flip = false) (G : Finset (ZMod 6)) :
    IsCycInterval (localLabels o' G) ↔ IsCycInterval (localLabels o G) := by
  rw [localLabels_rot o o' ho ho', isCycInterval_shift_iff]

end MobilityMatters.Assemble.Matter.PersistentOrientation
