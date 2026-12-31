module

public import MobilityMatters.Survey.Convergence.Models.Async
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Convergence.Goal
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# The epochs to accuracy `ε` of the variant `async` of the family `convergence`

Hub task 166 (18 Nov 2026), follow-up of task 123.  In the model `model_async`
(`Survey/Convergence/Models/Async.lean`, generated) the goal from time `T` on is the convergence
of the tail, which holds exactly when the run converges; so every time bound, `0` included, holds
whenever the algorithm solves, and the model's time column carries no information.  This file
gives the **informative time measure** of [Cohen2005Gravitational]: the number of **epochs**
until the robots are **within distance `ε` of each other**.

**The source.**  [Cohen2005Gravitational] (SIAM J. Comput. 34(6), 2005):

* p. 1516, the task: "Convergence is the closely related task in which the robots are required to
  converge to a single point, rather than reach it. More precisely, for every ε > 0 there must be
  a time t from which all robots are within a distance of at most ε of each other."  So the
  accuracy `ε` is reached at the time **from which** the robots **stay** within distance **at
  most** `ε` of **each other** (`MutuallyClose`, `≤ ε`; not the distance to the limit point).
* p. 1523, §3 "Convergence rate", the unit of time: "for every time t, during the time interval
  [t, t + 1] every robot has completed at least one cycle."  This is an **epoch**: an interval
  in which every robot looks and then completes its cycle (`ERun.EpochOn` on all the robots,
  `Assemble/PlaneEventModel.lean`; the same epochs as the model's time bound
  `Parts.events.timeBound`, which counts them on the correct robots, all of them here).
* p. 1523, Theorem 2.9: "In the full (sudden-stop) ASYNC model for any N ≥ 2, in d-dimensional
  space, N robots performing Algorithm Go to COG will converge"; the rate results of §3
  (Lemma 3.2, Corollary 3.3, Lemma 3.4) are stated in this unit.

**The measure.**  `EpochsSuffice r ε m`: after any `m` consecutive epochs from the start, ending at
time `T`, the robots stay within `ε` of each other from `T` on.  `epochsTo r ε : ℕ∞` is the least
such `m`, `⊤` when there is none.  Over the model, `EpochBound prog w ε m` is the bound `m` on every
event run admitted by the model's parts (`parts_async.eventAdmitted`), the reading
`Parts.events.timeBound` with the goal "the tail converges" replaced by "the robots stay within `ε`
of each other"; `epochBound_iff` restates it as `epochsTo r ε ≤ m` on every admitted run.

**Not wired into the model.**  The generated model is unchanged (the brief forbids editing it);
replacing the time column of `model_async` by `EpochBound` is a generator change, posted as a
contract for the coordinator.

**Limits.**  Mutual closeness at every accuracy does **not** give convergence to a point for an
arbitrary run (a team that stays on one point while that point drifts away is mutually close at
every accuracy and does not converge); only the direction "convergence ⇒ finite at every
`ε > 0`" is proved (`epochsTo_ne_top_of_converges`).  For a co-located start the measure is `0`
when the robots stay on one point, proved for every run (`epochsTo_eq_zero_of_together`) and
for the idle program of the model (`idle_epochBound_zero`); an arbitrary program may move
co-located robots apart, so it is not claimed for every program.  The rate bounds of §3 for
Go to COG are NOT STATED here.

| source / brief item | Lean name | status |
|---|---|---|
| p. 1516, accuracy `ε` from some time on | `CloseFrom`, `EpsConverges` | DEFINITION |
| p. 1523 §3, time unit = epoch; epochs to `ε` | `EpochsSuffice`, `epochsTo` | DEFINITION |
| the bound over `model_async`'s admitted runs | `EpochBound`, `epochBound_iff` | DEFINITION, PROVED |
| monotone in `ε` | `epochsTo_mono` (`epochsSuffice_mono_eps`, `epochsSuffice_mono`) | PROVED |
| finite iff the run `ε`-converges (fair runs) | `epochsTo_ne_top_iff_epsConverges` | PROVED |
| admitted runs of the model are fair | `fair_of_admitted` | PROVED |
| a fair run has `m` epochs from every time | `exists_epochsOn_of_fair` | PROVED |
| convergence gives finite epochs at every `ε > 0` | `epochsTo_ne_top_of_converges` | PROVED |
| `0` iff within `ε` at every time | `epochsTo_eq_zero_iff` | PROVED |
| `0` for co-located robots (staying together; the idle program of the model) | `epochsTo_eq_zero_of_together`, `idle_epochBound_zero` | PROVED |
| §3 rate of Go to COG (Lemma 3.2, Corollary 3.3, Lemma 3.4) | — | NOT STATED |

-/

namespace MobilityMatters.Survey.Convergence.AsyncTime

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Convergence.Models

noncomputable section

section Generic

variable {n : ℕ} {sys : Common.System (Fin n)} {S : Type*} {alg : Common.Algorithm sys S}
  {paths : Paths sys}

/-- An event of another robot, or an event of robot `i` other than its *Look*, leaves an idle
robot `i` idle.  (Kept name; the proof is `ERun.phase_idle_succ`.) -/
theorem phase_idle_succ (r : ERun sys alg paths) {t : ℕ} {i : Fin n}
    (hi : (r.state t).phase i = .idle) (hev : r.ev t ≠ .look i) :
    (r.state (t + 1)).phase i = .idle :=
  ERun.phase_idle_succ r hi hev

/-- A robot that is idle at time `s` and not idle at time `b` looks at some time of
`s, …, b - 1`. -/
theorem exists_looks_of_idle (r : ERun sys alg paths) {s : ℕ} {i : Fin n}
    (hs : (r.state s).phase i = .idle) :
    ∀ b, s ≤ b → (r.state b).phase i ≠ .idle → ∃ a, s ≤ a ∧ a < b ∧ r.Looks a i :=
  ERun.exists_looks_of_idle r hs

/-- After it completes a cycle, a robot is idle. -/
theorem phase_idle_of_completes (r : ERun sys alg paths) {b : ℕ} {i : Fin n}
    (h : r.Completes b i) : (r.state (b + 1)).phase i = .idle :=
  ERun.phase_idle_of_completes r h

/-- **A fair run has a full cycle of every robot after every time**: robot `i` looks at some
time `a ≥ s` and completes a cycle at some later time `b ≥ a`. -/
theorem exists_cycle_of_fair (r : ERun sys alg paths) (hfair : r.Fair) (i : Fin n)
    (s : ℕ) : ∃ a b, s ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i :=
  ERun.cycle_of_fair r hfair i s

/-- **A fair run has an epoch from every time**. -/
theorem exists_epochOn_of_fair (r : ERun sys alg paths) (hfair : r.Fair)
    (C : Set (Fin n)) (s : ℕ) : ∃ u, r.EpochOn C s u := by
  classical
  choose a b hsa hab ha hb using fun i => exists_cycle_of_fair r hfair i s
  refine ⟨s + Finset.univ.sup (fun i => b i + 1), Nat.le_add_right _ _, fun i _ =>
    ⟨a i, b i, hsa i, hab i, ?_, ha i, hb i⟩⟩
  have : b i + 1 ≤ Finset.univ.sup (fun i => b i + 1) :=
    Finset.le_sup (f := fun i => b i + 1) (Finset.mem_univ i)
  omega

/-- **A fair run has `m` consecutive epochs from every time**. -/
theorem exists_epochsOn_of_fair (r : ERun sys alg paths) (hfair : r.Fair)
    (C : Set (Fin n)) : ∀ m s, ∃ T, r.EpochsOn C m s T := by
  intro m
  induction m with
  | zero => exact fun s => ⟨s, le_rfl⟩
  | succ m ih =>
    intro s
    obtain ⟨u, hu⟩ := exists_epochOn_of_fair r hfair C s
    obtain ⟨T, hT⟩ := ih u
    exact ⟨T, u, hu, hT⟩

/-- An epoch of all the robots of a nonempty team takes at least one time step. -/
theorem epochOn_lt (r : ERun sys alg paths) {s u : ℕ} (i : Fin n)
    (h : r.EpochOn Set.univ s u) : s < u := by
  obtain ⟨a, b, hsa, hab, hbu, -⟩ := h.2 i (Set.mem_univ i)
  omega

/-- `m` consecutive epochs of all the robots of a nonempty team, from time `s`, end at time
`s + m` or later. -/
theorem epochsOn_le (r : ERun sys alg paths) (i : Fin n) :
    ∀ {m s T : ℕ}, r.EpochsOn Set.univ m s T → s + m ≤ T
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hu, hrest⟩ => by
    have h1 := epochOn_lt r i hu
    have h2 := epochsOn_le r i hrest
    omega

end Generic

/-! ## The measure -/

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

/-- The robots of the run are **within distance `ε` of each other from time `T` on**. -/
def CloseFrom (r : PlaneEventRun axes alg) (ε : ℝ) (T : ℕ) : Prop :=
  ∀ t ≥ T, MutuallyClose (r.posAt t) ε

/-- The run **converges to accuracy `ε`**: from some time on, the robots stay within distance
`ε` of each other ([Cohen2005Gravitational] p. 1516). -/
def EpsConverges (r : PlaneEventRun axes alg) (ε : ℝ) : Prop :=
  ∃ T, CloseFrom r ε T

/-- **`m` epochs suffice for accuracy `ε`**: after any `m` consecutive epochs from the start
(every robot looks and completes a cycle in each), the robots stay within `ε` of each other. -/
def EpochsSuffice (r : PlaneEventRun axes alg) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ T, ERun.EpochsOn r Set.univ m 0 T → CloseFrom r ε T

open Classical in
/-- **The epochs to accuracy `ε`** of an event run: the least number of epochs that suffice,
`⊤` if no number does. -/
noncomputable def epochsTo (r : PlaneEventRun axes alg) (ε : ℝ) : ℕ∞ :=
  if h : ∃ m, EpochsSuffice r ε m then (Nat.find h : ℕ∞) else ⊤

/-- **Closeness is monotone in `ε`**: if the robots stay within `ε` of each other from time `T`
on, they stay within every coarser accuracy `ε' ≥ ε` from `T` on.  Used by
`epochsSuffice_mono_eps`. -/
theorem closeFrom_mono {r : PlaneEventRun axes alg} {ε ε' : ℝ} (hε : ε ≤ ε') {T : ℕ}
    (h : CloseFrom r ε T) : CloseFrom r ε' T :=
  fun t ht i j => (h t ht i j).trans hε

/-- **`m` epochs that suffice for accuracy `ε` also suffice for every coarser `ε' ≥ ε`**:
after any `m` consecutive epochs from the start the robots stay within `ε` hence within `ε'`
of each other (`closeFrom_mono`).  Used by `epochsTo_mono`. -/
theorem epochsSuffice_mono_eps {r : PlaneEventRun axes alg} {ε ε' : ℝ} (hε : ε ≤ ε') {m : ℕ}
    (h : EpochsSuffice r ε m) : EpochsSuffice r ε' m :=
  fun T hT => closeFrom_mono hε (h T hT)

/-- More epochs suffice when fewer do. -/
theorem epochsSuffice_mono {r : PlaneEventRun axes alg} {ε : ℝ} {m m' : ℕ} (hm : m ≤ m')
    (h : EpochsSuffice r ε m) : EpochsSuffice r ε m' :=
  fun T hT => h T (ERun.EpochsOn.mono hm hT)

/-- `epochsTo r ε ≤ m` exactly when `m` epochs suffice. -/
theorem epochsTo_le_iff {r : PlaneEventRun axes alg} {ε : ℝ} {m : ℕ} :
    epochsTo r ε ≤ m ↔ EpochsSuffice r ε m := by
  classical
  unfold epochsTo
  split_ifs with h
  · rw [ENat.natCast_le_natCast]
    constructor
    · intro hm
      exact epochsSuffice_mono hm (Nat.find_spec h)
    · intro hm
      convert Nat.find_min' h hm
  · constructor
    · intro hm; exact absurd hm (by simp)
    · intro hm; exact absurd ⟨m, hm⟩ h

/-- **Monotone in `ε`**: a coarser accuracy is reached in no more epochs. -/
theorem epochsTo_mono {r : PlaneEventRun axes alg} {ε ε' : ℝ} (hε : ε ≤ ε') :
    epochsTo r ε' ≤ epochsTo r ε := by
  classical
  conv_rhs => unfold epochsTo
  split_ifs with h
  · exact epochsTo_le_iff.2 (epochsSuffice_mono_eps hε (Nat.find_spec h))
  · exact le_top

/-- The measure is finite exactly when some number of epochs suffices. -/
theorem epochsTo_ne_top_iff {r : PlaneEventRun axes alg} {ε : ℝ} :
    epochsTo r ε ≠ ⊤ ↔ ∃ m, EpochsSuffice r ε m := by
  classical
  unfold epochsTo
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Finite iff the run converges to accuracy `ε`**, for a fair run (every robot completes
infinitely many cycles, the fairness of the ASYNC model). -/
theorem epochsTo_ne_top_iff_epsConverges {r : PlaneEventRun axes alg} (hfair : r.Fair)
    {ε : ℝ} : epochsTo r ε ≠ ⊤ ↔ EpsConverges r ε := by
  rw [epochsTo_ne_top_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨T, hT⟩ := exists_epochsOn_of_fair r hfair Set.univ m 0
    exact ⟨T, hm T hT⟩
  · rintro ⟨T₀, hT₀⟩
    refine ⟨T₀, fun T hT t ht => ?_⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; intro i; exact i.elim0
    · have hle : 0 + T₀ ≤ T := epochsOn_le r ⟨0, hk⟩ hT
      exact hT₀ t (by omega)

/-- **The measure is `0` exactly when the robots are within `ε` of each other at every time.** -/
theorem epochsTo_eq_zero_iff {r : PlaneEventRun axes alg} {ε : ℝ} :
    epochsTo r ε = 0 ↔ ∀ t, MutuallyClose (r.posAt t) ε := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, epochsTo_le_iff]
  constructor
  · intro h t
    exact h t (Nat.zero_le t) t le_rfl
  · intro h T _ t _
    exact h t

/-- **`0` for robots that stay on one point**: a run whose robots are on one common point at
every time reaches every accuracy `ε ≥ 0` in `0` epochs. -/
theorem epochsTo_eq_zero_of_together {r : PlaneEventRun axes alg}
    (h : ∀ t i j, r.posAt t i = r.posAt t j) {ε : ℝ} (hε : 0 ≤ ε) : epochsTo r ε = 0 :=
  epochsTo_eq_zero_iff.2 fun t i j => by rw [h t i j, dist_self]; exact hε

/-- **Convergence gives every accuracy in finitely many epochs.** -/
theorem epochsTo_ne_top_of_converges {r : PlaneEventRun axes alg} (hfair : r.Fair)
    (h : Specs.Converges r.posAt) {ε : ℝ} (hε : 0 < ε) : epochsTo r ε ≠ ⊤ :=
  (epochsTo_ne_top_iff_epsConverges hfair).2 (goal_mutuallyClose h hε)

/-! ## The bound over the model's runs -/

/-- **The admitted event runs of the model are fair**: the fault budget is `0`, so no robot
crashes, and no robot terminates, so every robot completes infinitely many cycles. -/
theorem fair_of_admitted {alg : PlaneAlgo axes_async k}
    {c₀ : Common.Configuration (PlaneAlgo.system axes_async alg) (planeState axes_async.memory)}
    {r : PlaneEventRun axes_async alg} {d : PlaneEventCrash r}
    (h : parts_async.eventAdmitted axes_async c₀ r d) : r.Fair := by
  obtain ⟨-, -, ⟨hfin, hcard⟩, hfair, -⟩ := h
  have hempty : d.crashed = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  intro i T
  exact hfair i (by rw [hempty]; exact Set.notMem_empty i)
    (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes alg rfl) r i) T

/-- **The epoch bound of the model** (the time column of `model_async` read to accuracy `ε`):
in every event run of the program `prog` on the instance `w` admitted by the model, `m` epochs
suffice for accuracy `ε`.  This is the reading `Parts.events.timeBound` of the model with the
goal "the tail converges" replaced by "the robots stay within `ε` of each other". -/
def EpochBound (prog : PlaneProgram axes_async k) (w : PlaneWorld) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ h : w.1 = k, ∀ r : PlaneEventRun axes_async (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
    parts_async.eventAdmitted axes_async
      (PlaneInstance.initialConf axes_async (prog.at w.2.pattern) h w.2) r d →
    EpochsSuffice r ε m

/-- The epoch bound is the measure `epochsTo` bounded on every admitted run. -/
theorem epochBound_iff (prog : PlaneProgram axes_async k) (w : PlaneWorld) (ε : ℝ) (m : ℕ) :
    EpochBound prog w ε m ↔
      ∀ h : w.1 = k, ∀ r : PlaneEventRun axes_async (prog.at w.2.pattern),
        ∀ d : PlaneEventCrash r, parts_async.eventAdmitted axes_async
          (PlaneInstance.initialConf axes_async (prog.at w.2.pattern) h w.2) r d →
        epochsTo r ε ≤ m := by
  simp only [EpochBound, epochsTo_le_iff]

/-- **The idle program on a team that starts on one point has the epoch bound `0`** for every
accuracy `ε ≥ 0`. -/
theorem idle_epochBound_zero (w : PlaneWorld) (hw : ∃ p, ∀ i, w.2.start i = p) {ε : ℝ}
    (hε : 0 ≤ ε) :
    EpochBound (PlaneProgram.ofAlgo (idlePlaneAlgo axes_async w.1)) w ε 0 := by
  obtain ⟨p, hp⟩ := hw
  intro h r d hadmE
  obtain ⟨hr0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  intro T _ t _ i j
  have hpos : ∀ i, r.posAt t i = p := by
    intro i
    have h1 : r.posAt t i = r.posAt 0 i := Compose.idle_event_pos axes_async (k := w.1) r t i
    rw [h1]
    change (r.c₀ i).1.1 = p
    rw [hr0]
    exact hp _
  rw [hpos i, hpos j, dist_self]
  exact hε

end

end MobilityMatters.Survey.Convergence.AsyncTime

