module

public import MobilityMatters.Assemble.Matter.PersistentOrientation
public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction
public import MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

@[expose] public section

/-!
# Runtimes for stationary leader election ([Chalopin2026Stationary], common direction)

Task #2983, Step 2 (Step-1 contract notes 1/5-5/5 of 8 Dec 2026, approved by the coordinator
ruling of 8 Dec 2026). This is an opt-in leaf module: it changes no existing reading and is
wired into no builder. It supplies the executions on which the accepted goals
`VariantGoals.Stationary.ImplicitGoal` and `VariantGoals.Stationary.ExplicitGoal` (#1376) are
read, over the occupant machinery of #144 (`ObjectView.occupant`, `Ports.target`) and the fixed
frame interface of #788 (`PersistentOrientation.FrameAllowed`).

## Source readings ([Chalopin2026Stationary])

* **Starts** (§2 p. 4: "a finite, connected subset of G∆, such that each of the nodes in this
  subset contains exactly one particle"; Theorem 1 and Fig. 2 p. 6). A `World` is a number
  `n` of particles and their nodes; `Start w` asks `0 < n`, pairwise distinct nodes and
  `ConnectedShape` of the occupied support. Every particle is permanently contracted
  (`body`); holes are allowed and not required. Admitted: the singleton (`singleton_start`),
  the six-node ring around the empty node `(0,0)`, which is a proved hole
  (`ring_start`, `ring_center_is_hole`), and the 12-node induced window of the unfolded path
  of Fig. 2 (`window_start`, `window_is_induced_path`). Rejected: no particle, two particles
  on one node, and a disconnected pair (`empty_not_start`, `duplicate_not_start`,
  `farPair_not_start`).
* **Common East/West direction, persistent private reflection** (§2 p. 4: ports 0 (East) and
  3 (West) are common, "For directions that are not 0 or 3, the port numbers are not
  consistent"). A run fixes one reflection bit `flip i` per particle for the whole run; the
  frame of `i` is `frame (flip i) = ⟨0, flip i⟩` in every round (`frame_east`,
  `frame_west`). These tuples satisfy `CommonDirection` and are `FrameAllowed` (#788) for every
  parts record whose orientation is `Orientation.Direction.meaning`
  (`frames_commonDirection`, `frames_allowed`). `CommonDirection` alone also admits a rotated
  common axis; the runtime fixes `rot = 0`, the source's East/West convention.
* **Local view** (§2 p. 4: "both p and p' know the ports m is sent and received through").
  `obs w flip i e` is `none` at an empty port and `some d` at an occupied port, where `d` is
  the neighbour's own label of the same link (`obs_eq_some`, `obs_eq_none`). It is computed
  with `Ports.target` at the head and `ObjectView.occupant`. Particle names, coordinates,
  reflection bits, other registers and other inboxes are not in the view.
* **Programs** (§2 p. 4: "constant memory"; §4 p. 7). `Program k m`: `k` local states, an
  alphabet of `m` payloads, one initial state, a pre-receive phase `pre` (p. 5) and a
  per-message handler `recv` that sees the receiving port, the sender's port and the payload.
  A handler emits at most one payload per own port (`Sends`). The program is shared by all
  particles and by all sizes. An activation (`activate`) runs `pre`, then `recv` on the pending
  messages one at a time (port 0 to 5, per-link send order), so the program sees the stream
  only through its finite state: there is no inbox-length oracle. `activate` returns the new
  state and `none` when nothing is sent (`emit`).
* **Transport** (contract 2/5). Pending messages are stored on directed occupied links, keyed
  by the receiver and its port, as a FIFO list of (sender port, payload). An activation consumes
  every message pending at the start of the event; inactive receivers keep theirs. All particles
  of an event read the same pre-event configuration, and their states and sends commit together
  (`step`). A message sent in an event is first visible at the receiver's next activation, also
  when both were active in the sending event. Sends on an empty port are dropped. The scheduler
  gives no delivery acknowledgement.
* **Explicit synchronous reader** (Theorem 1 p. 6). `SyncAlgo`: a program together with a
  terminal marking `Stationary.TerminalStates (activate prog)` of the very `activate` used by
  `step` (so a terminal state can neither change nor send on any input). `SolvesSync`: an
  admitted run exists (`IsFSync`), and every run under every fully synchronous schedule and
  every reflection tuple meets `Stationary.ExplicitGoal` on its actual states.
  `modelExplicitSync a` is the corresponding `Model`, and `LowerExplicitSync a` is the
  impossibility `QuestionT (modelExplicitSync a) .finite .finite .finite .finite`: no
  uniform program with a terminal marking solves every admitted start (Thm 1). It is
  **STATED ONLY** here. The sequential claim of §3 p. 5 is a different reading and is not
  stated here.
* **Implicit fair asynchronous reader** (§2 p. 4: "fair asynchronous scheduler so that every
  particle is activated infinitely often and it is possible but not necessary that all
  particles are activated simultaneously"; §6 pp. 20-21: "In each activation unit, every
  particle is activated at least once"). `AsyncAlgo` is a program alone. Admitted schedules
  are `IsSSync`: a nonempty set of particles in each event, every particle infinitely often,
  no bound on gaps. `SolvesAsync` reads `Stationary.ImplicitGoal` on actual states; `GoalAt`,
  `DoneBy`, `TimeBound` measure time in activation units (`MatterEpochs`), uniformly over all
  admitted schedules and reflection tuples. Fair schedules have finite endpoints for any number
  of units (`exists_matterEpochs`).

## Scheduler axis (user decision pending)

The survey records `scheduler = strong` for this variant. The generated model reads `strong`
as `IsSequential` (fair, one particle per step). With this transport such schedules are a
proper restriction of the asynchronous reader: `sequential_admitted`, and the all-active
two-particle schedule is admitted but not sequential (`allActive_two_ssync`,
`allActive_two_not_sequential`). This inclusion alone transfers no correctness from or to the
legacy engine, and the explicit synchronous reader is not an interpretation of `strong`.
Making the asynchronous reader the primary model of the variant waits on the user's
`scheduler strong → weak` decision (`builds/survey-data-batch-23nov.md` line 75); until then
`modelImplicitAsync` is staged and binds no row. The explicit synchronous reader follows the
scheduler condition of Theorem 1 itself and does not depend on that decision.

## Status table

| Source / item | Lean name | Status |
|---|---|---|
| starts (§2 p. 4, Thm 1, Fig. 2) | `World`, `Start`, `body` | DEFINED |
| fixed reflection, common East/West | `frame`, `frames`, `frames_commonDirection`, `frames_allowed` | PROVED |
| port-labelled view | `obs`, `obs_eq_some`, `obs_eq_none` | PROVED |
| programs, activation, terminal marking | `Program`, `activate`, `SyncAlgo` | DEFINED |
| transport and runs | `step`, `run`, `states`, `state_step`, `chan_step` | DEFINED / PROVED |
| explicit synchronous reader | `SolvesSync`, `modelExplicitSync` | DEFINED |
| Thm 1 p. 6 (explicit termination impossible) | `LowerExplicitSync` | STATED ONLY |
| implicit asynchronous reader, activation units | `SolvesAsync`, `GoalAt`, `DoneBy`, `TimeBound`, `modelImplicitAsync` | DEFINED (staged: scheduler `strong` recorded) |
| fair schedules have unit endpoints | `exists_matterEpoch`, `exists_matterEpochs` | PROVED |
| strong ⊂ async reader | `sequential_admitted`, `allActive_two_ssync`, `allActive_two_not_sequential` | PROVED |
| admitted starts (singleton, holed ring, Fig. 2 window) | `singleton_start`, `ring_start`, `ring_center_is_hole`, `window_start`, `window_is_induced_path` | PROVED |
| unsafe starts and a non-fair schedule rejected | `empty_not_start`, `duplicate_not_start`, `farPair_not_start`, `stuck_not_ssync` | PROVED |
| model entry points | `singleton_explicit_solved`, `quietLeader_implicit_not_explicit`, `unresolved_not_implicit`, `*_admitted_sync`, `*_admitted_async` | PROVED |
| labelled two-particle message trace | `ping_*` | PROVED |
| O(n^3) implicit upper row (§6 p. 20) | — | WITHHELD (scheduler decision; 2b) |

No survey row is booked or restated by this file.
-/

namespace MobilityMatters.Assemble.Matter.StationaryDirectionRuntime

open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-! ## (1) Starts and persistent private reflection -/

/-- An instance: `n` particles and their nodes. The size belongs to the world. -/
structure World where
  n : ℕ
  pos : Fin n → Node

/-- Every particle is permanently contracted. -/
def body (w : World) (i : Fin w.n) : Amp := ⟨w.pos i, none⟩

theorem body_occupied (w : World) (i : Fin w.n) : (body w i).occupied = {w.pos i} := rfl

/-- An admitted start: positive, one particle per node, connected support (holes allowed). -/
structure Start (w : World) : Prop where
  pos_n : 0 < w.n
  distinct : Function.Injective w.pos
  connected : ConnectedShape (Set.range w.pos)

theorem exclusive_of_injective {w : World} (h : Function.Injective w.pos) :
    Exclusive (body w) := by
  intro i j hij
  rw [body_occupied, body_occupied, Finset.disjoint_singleton]
  exact h.ne hij

/-- Local port labels. -/
abbrev Port := ZMod 6

/-- The frame of a particle: East is local port `0`, with a private reflection bit. -/
def frame (flip : Bool) : LocalOrientation := ⟨0, flip⟩

/-- The fixed frame tuple of a run. -/
def frames {ι : Type} (flip : ι → Bool) : ι → LocalOrientation := fun i => frame (flip i)

theorem frame_east (f : Bool) : (frame f).toGlobal 0 = 0 := by cases f <;> decide

theorem frame_west (f : Bool) : (frame f).toGlobal 3 = 3 := by cases f <;> decide

theorem frames_commonDirection {ι : Type} (flip : ι → Bool) : CommonDirection (frames flip) :=
  fun p q => (frame_east (flip p)).trans (frame_east (flip q)).symm

theorem frames_allowed {P : Amoebot.Parts}
    (hP : P.orientation = Assumptions.Model.Orientation.Direction.meaning) {ι : Type}
    (flip : ι → Bool) : PersistentOrientation.FrameAllowed P (frames flip) := by
  unfold PersistentOrientation.FrameAllowed
  rw [hP]
  exact frames_commonDirection flip

/-- The local label of a global direction in a frame. -/
def toLocal (f : Bool) (g : ZMod 6) : Port := if f then -g else g

theorem toGlobal_toLocal (f : Bool) (g : ZMod 6) : (frame f).toGlobal (toLocal f g) = g := by
  cases f <;> simp [frame, toLocal, LocalOrientation.toGlobal]

/-! ## The local view -/

/-- The occupant at a port, via `Ports.target` at the head and the #144 occupant. -/
noncomputable def nbr (w : World) (flip : Fin w.n → Bool) (i : Fin w.n) (e : Port) :
    Option (Fin w.n) :=
  (target (body w i) (frame (flip i)) (false, e)).bind (ObjectView.occupant (body w))

/-- The neighbour's own label of the link behind port `e` of `i`. -/
def backPort (fi fj : Bool) (e : Port) : Port := toLocal fj ((frame fi).toGlobal e + 3)

/-- The view: each port shows `none` (empty) or the two-label link to a particle. -/
abbrev Obs := Port → Option Port

noncomputable def obs (w : World) (flip : Fin w.n → Bool) (i : Fin w.n) : Obs := fun e =>
  (nbr w flip i e).map fun j => backPort (flip i) (flip j) e

theorem nbr_eq_some {w : World} (h : Function.Injective w.pos) {flip : Fin w.n → Bool}
    {i j : Fin w.n} {e : Port}
    (hj : w.pos j = w.pos i + dirVec ((frame (flip i)).toGlobal e)) :
    nbr w flip i e = some j := by
  show ObjectView.occupant (body w) (w.pos i + dirVec ((frame (flip i)).toGlobal e)) = some j
  exact ObjectView.occupant_eq (exclusive_of_injective h)
    (by rw [body_occupied, ← hj]; exact Finset.mem_singleton_self _)

theorem nbr_eq_none {w : World} {flip : Fin w.n → Bool} {i : Fin w.n} {e : Port}
    (hj : ∀ j, w.pos j ≠ w.pos i + dirVec ((frame (flip i)).toGlobal e)) :
    nbr w flip i e = none := by
  show ObjectView.occupant (body w) (w.pos i + dirVec ((frame (flip i)).toGlobal e)) = none
  exact ObjectView.occupant_none fun j hx => hj j (Finset.mem_singleton.mp hx).symm

theorem obs_eq_some {w : World} (h : Function.Injective w.pos) {flip : Fin w.n → Bool}
    {i j : Fin w.n} {e : Port}
    (hj : w.pos j = w.pos i + dirVec ((frame (flip i)).toGlobal e)) :
    obs w flip i e = some (backPort (flip i) (flip j) e) := by
  simp [obs, nbr_eq_some h hj]

theorem obs_eq_none {w : World} {flip : Fin w.n → Bool} {i : Fin w.n} {e : Port}
    (hj : ∀ j, w.pos j ≠ w.pos i + dirVec ((frame (flip i)).toGlobal e)) :
    obs w flip i e = none := by
  simp [obs, nbr_eq_none hj]

/-- The neighbour's label points back: its global direction is the opposite one. -/
theorem backPort_spec (fi fj : Bool) (e : Port) :
    (frame fj).toGlobal (backPort fi fj e) = (frame fi).toGlobal e + 3 :=
  toGlobal_toLocal _ _

/-! ## Programs and activation -/

/-- At most one payload per own port. -/
abbrev Sends (m : ℕ) := Port → Option (Fin m)

/-- A uniform anonymous program with `k` states and `m` payloads. -/
structure Program (k m : ℕ) where
  init : Fin k
  /-- the pre-receive phase of p. 5 -/
  pre : Fin k → Obs → Fin k × Sends m
  /-- one delivered message: receiving port, sender's port, payload -/
  recv : Fin k → Obs → Port → Port → Fin m → Fin k × Sends m
  /-- the final output: elected -/
  elected : Fin k → Bool
  /-- a genuine leader declaration (use `fun _ => false` when there is none) -/
  declared : Fin k → Bool

/-- Pending messages at each own port: (sender's port, payload), oldest first. -/
abbrev Inbox (m : ℕ) := Port → List (Port × Fin m)

abbrev Input (m : ℕ) := Obs × Inbox m

/-- Payloads emitted on each own port during one activation, in order. -/
abbrev Output (m : ℕ) := Port → List (Fin m)

def noOut {m : ℕ} : Output m := fun _ => []

def addSends {m : ℕ} (out : Output m) (s : Sends m) : Output m := fun d => out d ++ (s d).toList

theorem addSends_none {m : ℕ} (out : Output m) : addSends out (fun _ => none) = out := by
  funext d; simp [addSends]

def ports : List Port := [0, 1, 2, 3, 4, 5]

/-- The pending messages, port by port, each link in send order. -/
def flatInbox {m : ℕ} (inbox : Inbox m) : List (Port × Port × Fin m) :=
  ports.flatMap fun e => (inbox e).map fun dm => (e, dm.1, dm.2)

/-- Finite-state handling of the delivered stream. -/
def recvAll {k m : ℕ} (P : Program k m) (o : Obs) :
    List (Port × Port × Fin m) → Fin k × Output m → Fin k × Output m
  | [], acc => acc
  | (e, d, x) :: rest, acc =>
    recvAll P o rest ((P.recv acc.1 o e d x).1, addSends acc.2 (P.recv acc.1 o e d x).2)

open Classical in
/-- `none` when nothing is sent. -/
noncomputable def emit {m : ℕ} (out : Output m) : Option (Output m) :=
  if ∀ d, out d = [] then none else some out

/-- One activation: the pre-receive phase, then every pending message. -/
noncomputable def activate {k m : ℕ} (P : Program k m) (s : Fin k) (input : Input m) :
    Fin k × Option (Output m) :=
  ((recvAll P input.1 (flatInbox input.2) ((P.pre s input.1).1,
      addSends noOut (P.pre s input.1).2)).1,
    emit (recvAll P input.1 (flatInbox input.2) ((P.pre s input.1).1,
      addSends noOut (P.pre s input.1).2)).2)

/-! ## Configurations, transport and runs -/

/-- Local states and the pending transport storage (owned by the runtime). -/
structure Conf (k m n : ℕ) where
  state : Fin n → Fin k
  chan : Fin n → Inbox m

def initConf {k m : ℕ} (P : Program k m) (n : ℕ) : Conf k m n :=
  ⟨fun _ => P.init, fun _ _ => []⟩

noncomputable def input {k m : ℕ} (w : World) (flip : Fin w.n → Bool) (c : Conf k m w.n)
    (i : Fin w.n) : Input m :=
  (obs w flip i, c.chan i)

/-- What `j` sends in this event, read from the pre-event configuration. -/
noncomputable def outOf {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (c : Conf k m w.n) (j : Fin w.n) : Output m :=
  ((activate P (c.state j) (input w flip c j)).2).getD noOut

open Classical in
/-- Messages arriving at port `e` of `i` in an event with active set `A`. -/
noncomputable def arrivals {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (A : Set (Fin w.n)) (c : Conf k m w.n) (i : Fin w.n) (e : Port) : List (Port × Fin m) :=
  match nbr w flip i e with
  | none => []
  | some j =>
    if j ∈ A then
      (outOf P w flip c j (backPort (flip i) (flip j) e)).map
        fun x => (backPort (flip i) (flip j) e, x)
    else []

open Classical in
/-- One activation event: simultaneous snapshot, joint commit. -/
noncomputable def step {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (A : Set (Fin w.n)) (c : Conf k m w.n) : Conf k m w.n where
  state i := if i ∈ A then (activate P (c.state i) (input w flip c i)).1 else c.state i
  chan i e := (if i ∈ A then [] else c.chan i e) ++ arrivals P w flip A c i e

noncomputable def run {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) : ℕ → Conf k m w.n
  | 0 => initConf P w.n
  | t + 1 => step P w flip (σ t) (run P w flip σ t)

/-- The actual protocol states of a run. -/
noncomputable def states {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) (t : ℕ) (i : Fin w.n) : Fin k :=
  (run P w flip σ t).state i

theorem states_zero {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) (i : Fin w.n) : states P w flip σ 0 i = P.init := rfl

open Classical in
theorem state_step {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) (t : ℕ) (i : Fin w.n) :
    states P w flip σ (t + 1) i =
      if i ∈ σ t then (activate P (states P w flip σ t i)
        (input w flip (run P w flip σ t) i)).1 else states P w flip σ t i := by
  classical
  simp only [states, run, step]

open Classical in
theorem chan_step {k m : ℕ} (P : Program k m) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) (t : ℕ) (i : Fin w.n) (e : Port) :
    (run P w flip σ (t + 1)).chan i e =
      (if i ∈ σ t then [] else (run P w flip σ t).chan i e) ++
        arrivals P w flip (σ t) (run P w flip σ t) i e := by
  classical
  simp only [run, step]

/-! ## (2) The explicit synchronous reader (Theorem 1 p. 6) -/

/-- A program together with a terminal marking of its own `activate`. -/
structure SyncAlgo where
  k : ℕ
  m : ℕ
  prog : Program k m
  term : Stationary.TerminalStates (activate prog)

/-- Nonempty admitted runs, and explicit termination on every fully synchronous run under
every fixed reflection tuple. -/
def SolvesSync (A : SyncAlgo) (w : World) : Prop :=
  (∃ σ : RoundSchedule (Fin w.n), IsFSync σ) ∧
    ∀ (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n)), IsFSync σ →
      Stationary.ExplicitGoal (states A.prog w flip σ) A.prog.elected A.prog.declared A.term

/-- Explicit termination by round `T` on every admitted run (every round is one unit). -/
def SyncTimeBound (A : SyncAlgo) (w : World) (T : ℕ) : Prop :=
  ∀ (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n)), IsFSync σ →
    ∃ t ≤ T, Stationary.ExplicitGoalAt (states A.prog w flip σ) A.prog.elected
      A.prog.declared A.term t

open Classical in
noncomputable def syncTime (A : SyncAlgo) (w : World) : ℕ :=
  if h : ∃ T, SyncTimeBound A w T then Nat.find h else 0

/-- The model of the explicit synchronous reader; `a` is the variant's assumption record,
supplied by the generator (2b). -/
noncomputable def modelExplicitSync (a : Assumptions) : Model where
  assumptions := a
  World := World
  Algo := SyncAlgo
  goal := SolvesSync
  Solves := SolvesSync
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours _ := 0
  bits A _ := Nat.clog 2 A.k
  time := syncTime
  admits _ w := Start w
  timeBounded A w := ∃ T, SyncTimeBound A w T
  teamAt _ w := w.n

/-- **Theorem 1 p. 6, as a statement**: no uniform program with a terminal marking solves
every admitted start with explicit termination. STATED ONLY. -/
def LowerExplicitSync (a : Assumptions) : Prop :=
  QuestionT (modelExplicitSync a) .finite .finite .finite .finite

/-! ## (3) The implicit fair asynchronous reader -/

structure AsyncAlgo where
  k : ℕ
  m : ℕ
  prog : Program k m

def SolvesAsync (A : AsyncAlgo) (w : World) : Prop :=
  (∃ σ : RoundSchedule (Fin w.n), IsSSync σ) ∧
    ∀ (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n)), IsSSync σ →
      Stationary.ImplicitGoal (states A.prog w flip σ) A.prog.elected A.prog.declared

def GoalAt (A : AsyncAlgo) (w : World) (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n))
    (T : ℕ) : Prop :=
  Stationary.ImplicitGoalAt (states A.prog w flip σ) A.prog.elected A.prog.declared T

def DoneBy (A : AsyncAlgo) (w : World) (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n))
    (T : ℕ) : Prop :=
  ∃ t ≤ T, GoalAt A w flip σ t

/-- `m` activation units suffice, uniformly over admitted schedules and reflection tuples. -/
def TimeBound (A : AsyncAlgo) (w : World) (m : ℕ) : Prop :=
  ∀ (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n)), IsSSync σ →
    ∀ T, MatterEpochs σ m 0 T → DoneBy A w flip σ T

open Classical in
noncomputable def asyncTime (A : AsyncAlgo) (w : World) : ℕ :=
  if h : ∃ m, TimeBound A w m then Nat.find h else 0

/-- The model of the implicit asynchronous reader (staged: scheduler decision pending). -/
noncomputable def modelImplicitAsync (a : Assumptions) : Model where
  assumptions := a
  World := World
  Algo := AsyncAlgo
  goal := SolvesAsync
  Solves := SolvesAsync
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours _ := 0
  bits A _ := Nat.clog 2 A.k
  time := asyncTime
  admits _ w := Start w
  timeBounded A w := ∃ m, TimeBound A w m
  teamAt _ w := w.n

/-! ## Schedules -/

theorem exists_matterEpoch {n : ℕ} {σ : RoundSchedule (Fin n)} (h : σ.Fair) (s : ℕ) :
    ∃ u, MatterEpoch σ s u := by
  choose r hr using fun i => h i s
  refine ⟨Finset.univ.sup r + s + 1, by omega, fun i => ⟨r i, (hr i).1, ?_, (hr i).2⟩⟩
  have := Finset.le_sup (f := r) (Finset.mem_univ i)
  omega

theorem exists_matterEpochs {n : ℕ} {σ : RoundSchedule (Fin n)} (h : σ.Fair) (m s : ℕ) :
    ∃ T, MatterEpochs σ m s T := by
  induction m generalizing s with
  | zero => exact ⟨s, le_rfl⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := exists_matterEpoch h s
    obtain ⟨T, hT⟩ := ih u
    exact ⟨T, u, hu, hT⟩

def allActive (n : ℕ) : RoundSchedule (Fin n) := fun _ => Set.univ

theorem allActive_fsync (n : ℕ) : IsFSync (allActive n) := fun _ => rfl

theorem exists_ssync {n : ℕ} (h : 0 < n) : ∃ σ : RoundSchedule (Fin n), IsSSync σ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
  ⟨allActive n, (allActive_fsync n).isSSync⟩

/-- The recorded `strong` reading (fair sequential) is admitted by the asynchronous reader. -/
theorem sequential_admitted {n : ℕ} {σ : RoundSchedule (Fin n)} (h : IsSequential σ) :
    IsSSync σ := h.isSSync

theorem allActive_two_ssync : IsSSync (allActive 2) := (allActive_fsync 2).isSSync

theorem allActive_two_not_sequential : ¬ IsSequential (allActive 2) := fun h =>
  not_isSequential_and_isFSync (a := (0 : Fin 2)) (b := 1) (by decide) _ ⟨h, allActive_fsync 2⟩

/-- A non-fair schedule: particle `1` is never activated. -/
def stuck : RoundSchedule (Fin 2) := fun _ => {0}

theorem stuck_not_ssync : ¬ IsSSync stuck := by
  rintro ⟨-, hf⟩
  obtain ⟨t, -, ht⟩ := hf 1 0
  exact absurd (Set.mem_singleton_iff.mp ht) (by decide)

/-! ## Admitted and rejected starts -/

private theorem connectedPrefix {n : ℕ} (point : Fin (n + 1) → Node)
    (edge : ∀ i : Fin n,
      lattice.Adj (point ⟨i.val, by omega⟩) (point ⟨i.val + 1, by omega⟩)) :
    ConnectedShape (Set.range point) := by
  let vertex (i : Fin (n + 1)) : Set.range point := ⟨point i, ⟨i, rfl⟩⟩
  have rooted (i : ℕ) (hi : i < n + 1) :
      (induced (Set.range point)).Reachable (vertex 0) (vertex ⟨i, hi⟩) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (SimpleGraph.induce_adj.mpr (edge ⟨i, by omega⟩)))
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨vertex 0⟩)
  intro x y
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨j, hj⟩ := y.property
  have hx : vertex i = x := Subtype.ext hi
  have hy : vertex j = y := Subtype.ext hj
  rw [← hx, ← hy]
  exact (rooted i.val i.isLt).symm.trans (rooted j.val j.isLt)

abbrev singletonW : World := ⟨1, fun _ => 0⟩

def ringPos : Fin 6 → Node := ![(0,-1), (1,-1), (1,0), (0,1), (-1,1), (-1,0)]

abbrev ringW : World := ⟨6, ringPos⟩

/-- Two consecutive blocks of the unfolded path of Fig. 2 p. 6. -/
def windowPos : Fin 12 → Node :=
  ![(0,0), (1,0), (1,1), (0,2), (-1,2), (-2,3),
    (-2,4), (-1,4), (-1,5), (-2,6), (-3,6), (-4,7)]

abbrev windowW : World := ⟨12, windowPos⟩

theorem singleton_start : Start singletonW :=
  ⟨by decide, fun _ _ _ => Subsingleton.elim _ _,
    connectedPrefix (n := 0) (fun _ => 0) fun i => Fin.elim0 i⟩

theorem ring_start : Start ringW := by
  refine ⟨by decide, ?_, ?_⟩
  · show ∀ i j : Fin 6, ringPos i = ringPos j → i = j
    decide
  · apply connectedPrefix (n := 5)
    intro i
    refine ⟨(![0, 1, 2, 3, 4] : Fin 5 → ZMod 6) i, ?_⟩
    revert i
    decide

theorem window_start : Start windowW := by
  refine ⟨by decide, ?_, ?_⟩
  · show ∀ i j : Fin 12, windowPos i = windowPos j → i = j
    decide
  · apply connectedPrefix (n := 11)
    intro i
    refine ⟨(![0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] : Fin 11 → ZMod 6) i, ?_⟩
    revert i
    decide

theorem window_is_induced_path :
    ∀ i j : Fin 12, lattice.Adj (windowPos i) (windowPos j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  change ∀ i j : Fin 12, (∃ d : ZMod 6, windowPos j = windowPos i + dirVec d) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val
  decide

theorem ring_center_is_hole : IsHoleNode (Set.range ringPos) (0 : Node) := by
  have h0 : (0 : Node) ∉ Set.range ringPos := by
    rintro ⟨i, hi⟩
    exact (by decide : ∀ j, ringPos j ≠ 0) i hi
  refine ⟨h0, (Set.finite_singleton (0 : Node)).subset ?_⟩
  intro y hy
  obtain ⟨hx, hy, ⟨walk⟩⟩ := hy
  cases walk with
  | nil => exact Set.mem_singleton _
  | cons adj tail =>
    rename_i v
    obtain ⟨d, hd⟩ := SimpleGraph.induce_adj.mp adj
    have hr : ∀ d : ZMod 6,
        ringPos ((![2, 3, 4, 5, 0, 1] : Fin 6 → Fin 6) ⟨d.val, d.val_lt⟩) = dirVec d := by
      decide
    change (v : Node) = 0 + dirVec d at hd
    exact (v.property ⟨_, (hr d).trans (by simpa using hd.symm)⟩).elim

theorem empty_not_start : ¬ Start ⟨0, Fin.elim0⟩ := fun h => absurd h.pos_n (by decide)

abbrev duplicateW : World := ⟨2, fun _ => 0⟩

theorem duplicate_not_start : ¬ Start duplicateW := fun h =>
  absurd (h.distinct (a₁ := 0) (a₂ := 1) rfl) (by decide)

def farPos : Fin 2 → Node := ![(0,0), (2,0)]

abbrev farPairW : World := ⟨2, farPos⟩

theorem farPair_not_start : ¬ Start farPairW := by
  rintro ⟨-, -, hc⟩
  have key : ∀ {a b : Set.range farPos} (p : (induced (Set.range farPos)).Walk a b),
      (a : Node) = (0, 0) → (b : Node) = (0, 0) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      rename_i u v _ _
      intro hu
      apply ih
      obtain ⟨d, hd⟩ := SimpleGraph.induce_adj.mp hadj
      obtain ⟨j, hj⟩ := v.property
      rw [hu] at hd
      rw [← hj] at hd ⊢
      clear hj
      revert hd
      revert d j
      decide
  obtain ⟨p⟩ := hc.preconnected ⟨(0, 0), ⟨0, rfl⟩⟩ ⟨(2, 0), ⟨1, rfl⟩⟩
  exact absurd (key p rfl) (by decide)

/-! ## Quiet programs and the model entry points -/

/-- A program that never changes state and never sends; `e` is its elected output. -/
def quiet (e : Bool) : Program 1 1 where
  init := 0
  pre s _ := (s, fun _ => none)
  recv s _ _ _ _ := (s, fun _ => none)
  elected _ := e
  declared _ := false

theorem recvAll_quiet (e : Bool) (o : Obs) (l : List (Port × Port × Fin 1)) (s : Fin 1) :
    recvAll (quiet e) o l (s, noOut) = (s, noOut) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨_, _, _⟩ := a
    simp only [recvAll]
    rw [show (quiet e).recv s o _ _ _ = (s, fun _ => none) from rfl, addSends_none]
    exact ih

theorem activate_quiet (e : Bool) (s : Fin 1) (inp : Input 1) :
    activate (quiet e) s inp = (s, none) := by
  have h : recvAll (quiet e) inp.1 (flatInbox inp.2)
      (((quiet e).pre s inp.1).1, addSends noOut ((quiet e).pre s inp.1).2) = (s, noOut) := by
    rw [show (quiet e).pre s inp.1 = (s, fun _ => none) from rfl, addSends_none]
    exact recvAll_quiet e _ _ s
  simp only [activate, h, emit, noOut]
  simp

/-- The terminal marking of a quiet program: every state is terminal iff `t`. -/
def quietTerm (e t : Bool) : Stationary.TerminalStates (activate (quiet e)) where
  terminal _ := t
  absorbs s _ inp := activate_quiet e s inp

theorem states_quiet (e : Bool) (w : World) (flip : Fin w.n → Bool)
    (σ : RoundSchedule (Fin w.n)) (t : ℕ) (i : Fin w.n) : states (quiet e) w flip σ t i = 0 :=
  Subsingleton.elim _ _

theorem quiet_implicitAt (w : World) (flip : Fin w.n → Bool) (σ : RoundSchedule (Fin w.n))
    (h1 : w.n = 1) (T : ℕ) :
    Stationary.ImplicitGoalAt (states (quiet true) w flip σ) (quiet true).elected
      (quiet true).declared T := by
  refine ⟨fun t _ p => Subsingleton.elim _ _, ⟨0, by omega⟩, fun q => ?_, fun _ _ h => ?_⟩
  · simp only [quiet, true_iff]
    exact Fin.ext (by omega)
  · exact absurd h (by simp [quiet])

theorem singleton_explicit_solved (a : Assumptions) :
    (modelExplicitSync a).Solves ⟨1, 1, quiet true, quietTerm true true⟩ singletonW :=
  ⟨⟨allActive 1, allActive_fsync 1⟩, fun flip σ _ =>
    ⟨0, quiet_implicitAt singletonW flip σ rfl 0, fun _ => rfl⟩⟩

theorem quietLeader_implicit_not_explicit (a : Assumptions) :
    (modelImplicitAsync a).Solves ⟨1, 1, quiet true⟩ singletonW ∧
      ¬ (modelExplicitSync a).Solves ⟨1, 1, quiet true, quietTerm true false⟩ singletonW := by
  refine ⟨⟨exists_ssync (by decide), fun flip σ _ =>
    ⟨0, quiet_implicitAt singletonW flip σ rfl 0⟩⟩, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨T, -, hT⟩ := h (fun _ => false) (allActive 1) (allActive_fsync 1)
  exact Bool.false_ne_true (hT 0)

theorem unresolved_not_implicit (a : Assumptions) :
    ¬ (modelImplicitAsync a).Solves ⟨1, 1, quiet false⟩ singletonW := by
  rintro ⟨-, h⟩
  obtain ⟨σ, hσ⟩ := exists_ssync (n := 1) (by decide)
  obtain ⟨T, -, p, hp, -⟩ := h (fun _ => false) σ hσ
  exact absurd ((hp p).mpr rfl) (by simp [quiet])

theorem singleton_admitted_sync (a : Assumptions) (A : SyncAlgo) :
    (modelExplicitSync a).admits A singletonW := singleton_start
theorem ring_admitted_sync (a : Assumptions) (A : SyncAlgo) :
    (modelExplicitSync a).admits A ringW := ring_start
theorem window_admitted_sync (a : Assumptions) (A : SyncAlgo) :
    (modelExplicitSync a).admits A windowW := window_start
theorem singleton_admitted_async (a : Assumptions) (A : AsyncAlgo) :
    (modelImplicitAsync a).admits A singletonW := singleton_start
theorem ring_admitted_async (a : Assumptions) (A : AsyncAlgo) :
    (modelImplicitAsync a).admits A ringW := ring_start
theorem window_admitted_async (a : Assumptions) (A : AsyncAlgo) :
    (modelImplicitAsync a).admits A windowW := window_start

/-- Every admitted start has an admitted run in both readers, and its actual trajectory starts
at the initial state and evolves by `activate` (`state_step`). -/
theorem admitted_runs_exist {w : World} (h : Start w) :
    (∃ σ : RoundSchedule (Fin w.n), IsFSync σ) ∧ ∃ σ : RoundSchedule (Fin w.n), IsSSync σ :=
  ⟨⟨allActive w.n, allActive_fsync w.n⟩, exists_ssync h.pos_n⟩

/-! ## A labelled two-particle message trace

Particle `0` at `(0,0)` (unreflected) and particle `1` at `(1,0)` (reflected). Port `0` of
particle `0` and port `3` of particle `1` are the two labels of their link. In state `0` a
particle sends payload `0` on its port `0` and moves to state `1`; a message received on port
`3` from sender port `0` moves the receiver to state `2`. Particle `1`'s port `0` is empty, so
its own send is dropped. -/

abbrev pingW : World := ⟨2, ![(0,0), (1,0)]⟩

def pingFlip : Fin 2 → Bool := ![false, true]

def ping : Program 3 1 where
  init := 0
  pre s _ := if s = 0 then (1, fun d => if d = 0 then some 0 else none) else (s, fun _ => none)
  recv s _ e d _ := (if e = 3 ∧ d = 0 then 2 else s, fun _ => none)
  elected _ := false
  declared _ := false

theorem ping_injective : Function.Injective pingW.pos := by
  show ∀ i j : Fin 2, pingW.pos i = pingW.pos j → i = j
  decide

theorem ping_nbr01 : nbr pingW pingFlip 0 0 = some 1 :=
  nbr_eq_some ping_injective (by decide)

theorem ping_nbr10 : nbr pingW pingFlip 1 3 = some 0 :=
  nbr_eq_some ping_injective (by decide)

theorem ping_nbr0 (e : Port) (he : e ≠ 0) : nbr pingW pingFlip 0 e = none :=
  nbr_eq_none (by revert e; decide)

theorem ping_nbr1 (e : Port) (he : e ≠ 3) : nbr pingW pingFlip 1 e = none :=
  nbr_eq_none (by revert e; decide)

/-- The two labels of the link, seen from both ends. -/
theorem ping_obs : obs pingW pingFlip 0 0 = some 3 ∧ obs pingW pingFlip 1 3 = some 0 := by
  simp only [obs, ping_nbr01, ping_nbr10, Option.map_some]
  decide

/-- Activation of `ping` with an empty inbox. -/
theorem activate_ping_empty (s : Fin 3) (o : Obs) :
    activate ping s (o, fun _ => []) = ((ping.pre s o).1, emit (addSends noOut (ping.pre s o).2)) := by
  simp [activate, flatInbox, ports, recvAll]

/-- The sending activation of particle `0`: payload `0` on port `0`. -/
theorem ping_out0 (o : Obs) :
    (activate ping 0 (o, fun _ => [])).2.getD noOut 0 = [0] := by
  rw [activate_ping_empty]
  have : ¬ ∀ d, addSends noOut (ping.pre 0 o).2 d = [] := fun h => by
    have := h 0
    simp [addSends, noOut, ping] at this
  simp only [emit, this, ite_false, Option.getD_some]
  simp [addSends, noOut, ping]

/-- Schedule: `{0}`, `{0}`, `{1}`, then everyone. -/
def pingSched : RoundSchedule (Fin 2) := fun t =>
  if t = 0 then {0} else if t = 1 then {0} else if t = 2 then {1} else Set.univ

theorem ping_chan0 (σ : RoundSchedule (Fin 2)) (e : Port) :
    (run ping pingW pingFlip σ 0).chan 1 e = [] := rfl

theorem ping_arrivals_other (σ : RoundSchedule (Fin 2)) (t : ℕ) (e : Port) (he : e ≠ 3) :
    arrivals ping pingW pingFlip (σ t) (run ping pingW pingFlip σ t) 1 e = [] := by
  simp [arrivals, ping_nbr1 e he]

/-- After round 0 (`{0}`): the message waits at port `3` of particle `1`, labelled with the
sender's port `0`. -/
theorem ping_round1 :
    (run ping pingW pingFlip pingSched 1).chan 1 3 = [(0, 0)] ∧
      states ping pingW pingFlip pingSched 1 1 = 0 := by
  have h0 : (0 : Fin 2) ∈ pingSched 0 := rfl
  have h1 : (1 : Fin 2) ∉ pingSched 0 := by
    simp [pingSched]
  have hb : backPort (pingFlip 1) (pingFlip 0) 3 = 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [chan_step, ite_eq_right h1, ping_chan0, List.nil_append]
    simp only [arrivals, ping_nbr10, ite_eq_left h0, hb, outOf]
    rw [show (run ping pingW pingFlip pingSched 0).state 0 = 0 from rfl,
      show input pingW pingFlip (run ping pingW pingFlip pingSched 0) 0 =
        (obs pingW pingFlip 0, fun _ => []) from rfl, ping_out0]
    rfl
  · rw [state_step, ite_eq_right h1]
    rfl

/-- Simultaneous activation: the message sent in the event is not visible in it. -/
theorem ping_no_same_event :
    (run ping pingW pingFlip (allActive 2) 1).chan 1 3 = [(0, 0)] ∧
      states ping pingW pingFlip (allActive 2) 1 1 = 1 := by
  have h0 : (0 : Fin 2) ∈ allActive 2 0 := trivial
  have h1 : (1 : Fin 2) ∈ allActive 2 0 := trivial
  have hb : backPort (pingFlip 1) (pingFlip 0) 3 = 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [chan_step, ite_eq_left h1, List.nil_append]
    simp only [arrivals, ping_nbr10, ite_eq_left h0, hb, outOf]
    rw [show (run ping pingW pingFlip (allActive 2) 0).state 0 = 0 from rfl,
      show input pingW pingFlip (run ping pingW pingFlip (allActive 2) 0) 0 =
        (obs pingW pingFlip 0, fun _ => []) from rfl, ping_out0]
    rfl
  · rw [state_step, ite_eq_left h1,
      show input pingW pingFlip (run ping pingW pingFlip (allActive 2) 0) 1 =
        (obs pingW pingFlip 1, fun _ => []) from rfl, activate_ping_empty]
    rfl

/-- Round 1 (`{0}`): the inactive receiver keeps the pending message and its state. -/
theorem ping_round2 :
    (run ping pingW pingFlip pingSched 2).chan 1 = (fun e => if e = 3 then [(0, 0)] else []) ∧
      states ping pingW pingFlip pingSched 2 1 = 0 := by
  have h0 : (0 : Fin 2) ∈ pingSched 1 := rfl
  have h1 : (1 : Fin 2) ∉ pingSched 1 := by simp [pingSched]
  have h1' : (1 : Fin 2) ∉ pingSched 0 := by simp [pingSched]
  have hb : backPort (pingFlip 1) (pingFlip 0) 3 = 0 := by decide
  have hs0 : states ping pingW pingFlip pingSched 1 0 = 1 := by
    rw [state_step, ite_eq_left (show (0 : Fin 2) ∈ pingSched 0 from rfl)]
    rfl
  refine ⟨funext fun e => ?_, ?_⟩
  · rw [chan_step, ite_eq_right h1]
    by_cases he : e = 3
    · subst he
      rw [ping_round1.1, ite_eq_left rfl]
      simp only [arrivals, ping_nbr10, ite_eq_left h0, hb, outOf]
      -- particle 0 is in state 1 and sends nothing
      have hin : (run ping pingW pingFlip pingSched 1).chan 0 = fun _ => [] := by
        funext e'
        rw [chan_step, ite_eq_left (show (0 : Fin 2) ∈ pingSched 0 from rfl), List.nil_append]
        by_cases he' : e' = 0
        · subst he'
          simp [arrivals, ping_nbr01, h1']
        · simp [arrivals, ping_nbr0 e' he']
      rw [show input pingW pingFlip (run ping pingW pingFlip pingSched 1) 0 =
          (obs pingW pingFlip 0, fun _ => []) from by rw [input, hin],
        show (run ping pingW pingFlip pingSched 1).state 0 = 1 from hs0,
        activate_ping_empty]
      simp [ping, emit, addSends, noOut]
    · rw [ite_eq_right he, ping_arrivals_other _ _ _ he, List.append_nil, chan_step, ite_eq_right h1',
        ping_chan0, List.nil_append, ping_arrivals_other _ _ _ he]
  · rw [state_step, ite_eq_right h1, ping_round1.2]

/-- Round 2 (`{1}`): the receiver consumes the message with both labels (state `2`), and
its own send on the empty port `0` is dropped. -/
theorem ping_round3 :
    states ping pingW pingFlip pingSched 3 1 = 2 ∧
      (run ping pingW pingFlip pingSched 3).chan 1 3 = [] := by
  have h1 : (1 : Fin 2) ∈ pingSched 2 := by simp [pingSched]
  have h0 : (0 : Fin 2) ∉ pingSched 2 := by simp [pingSched]
  refine ⟨?_, ?_⟩
  · rw [state_step, ite_eq_left h1, ping_round2.2,
      show input pingW pingFlip (run ping pingW pingFlip pingSched 2) 1 =
        (obs pingW pingFlip 1, fun e => if e = 3 then [(0, 0)] else []) from by
          rw [input, ping_round2.1]]
    decide
  · rw [chan_step, ite_eq_left h1, List.nil_append]
    simp [arrivals, ping_nbr10, h0]

end MobilityMatters.Assemble.Matter.StationaryDirectionRuntime
