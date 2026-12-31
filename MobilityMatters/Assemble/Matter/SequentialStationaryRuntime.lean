module

public import MobilityMatters.Assemble.Matter.ObjectView.Model
public import MobilityMatters.Assemble.Matter.ObjectView.Election
public import MobilityMatters.Assemble.Matter.PersistentOrientation

@[expose] public section

/-!
# Source runtime for `leader-election-amoebots / sequential-stationary` ([Briones2023Asynchronous])

Hub task #3734 (coordinator follow-up to #144, #275, #788/#789, #790; prerequisite of #945).
An opt-in leaf module: it adapts the object-aware engine of #144 (`ObjectView`) to the model of
[Briones2023Asynchronous], Theorem 3 (p. 14) and Corollary 4 (p. 15, the 2D case). It changes no
existing reading, edits no generated file and binds no survey row; the binding of the two rows
of #945 is the coordinator's generator 2b patch (posted on the task).

## The model and its source readings

* **Starts** (`Start`; §4 p. 7: "any connected system of initially contracted amoebots with
  well-initialized memories"; Thm 3 p. 14: "any connected and contractible system of `n`
  amoebots"). A world is a `MatterInstance`; it is admitted when it has a particle, every
  particle is contracted (`InitiallyContracted`), the bodies are physically valid and the
  occupied nodes are simply connected (`SimplyConnectedShape`: connected, no hole node, the 2D
  reading of "contractible", §3 p. 7). The field `object` of the instance is not read: leader
  election has no object, and the runtime runs the engine with `O = ∅`.
* **Persistent assorted frames** (p. 3: "its own local, persistent orientation"; p. 5:
  "assorted orientations"). A run fixes one `LocalOrientation` per particle, any rotation and
  any reflection, for the whole run (the engine's `frame` argument). This is #788's
  `FrameAllowed` at the orientation `none` (`frameAllowed_none`).
* **Public memory, Connected/Read/Write** (pp. 3-4). The public memory is `Fin k`, the same
  initial value for every particle ("well-initialized"). One activation is one atomic action of
  the strong sequential scheduler: the actor reads its own memory and its view (occupancy of
  each port = `Connected`, the neighbours' public memory = `Read`), and returns its new memory
  and one optional write per port (`Write`), committed by #144's `ObjectView.writeMem`. The
  volatile private memory of p. 3 lives inside `compute`.
* **Port labels of a link** (p. 3: "amoebots A and B connected via ports pA and pB are each
  assumed to know one another's orientations and labels for pA and pB"). #144's
  `ObjectView.view` does not carry this (**missing interface** of the atomic view, recorded on
  the task). The runtime's view `pview` is #144's view plus, at each occupied slot, the
  neighbour's own label of the shared edge and the relative-chirality bit (`link`,
  `link_back`). On programs that ignore it, a runtime step is exactly #144's
  `ObjectView.step` with the movement `stay` (`step_ofBlind`).
* **Stationary** (Table 1 p. 7, §4 p. 8 "Movement"). A program has no movement: every step is
  #144's commit with `Move.stay`, bodies never change (`run_body`) and the executed moves
  `ObjectView.Model.totalMoves` are `0` on every run (`totalMoves_eq_zero`). The model's
  `moves` is the least uniform bound on them, `0` (`moveCount_eq_zero`,
  `onMoves_time`).
* **Scheduler** (p. 4: "sequential, in which at most one amoebot can be active at a time";
  "unfair, in which the adversary may activate any enabled amoebot"). Admitted activation
  sequences are `Fair actor`: `IsSequential (actorSchedule actor)`, one particle per step,
  every particle infinitely often (`fair_iff`). Activating a disabled amoebot is a step whose
  action changes nothing, so a fair run is an unfair run of the paper with no-op steps
  inserted: the Lean reading has fewer runs, and is implied by the paper's (recorded
  mismatch, as in the generated model's notes).
* **Time** (p. 4: a round completes once every amoebot enabled at its start has acted or become
  disabled). Time is counted in `MatterEpochs` of `actorSchedule actor` (every particle
  activated once). Every epoch completes a paper round, so the `n` rounds of the proof of
  Thm 3 (p. 14) give `n` epochs. `TimeBound A w m`: the goal holds at every time after `m`
  epochs, uniformly over frames and admitted sequences; `epochTime` is the least such `m`.
* **Goal** (§4 p. 7: "eventually a single amoebot irreversibly declares itself the system's
  leader and no other amoebot ever does so"): `GoalIrrevocable` of the election run read off
  the memories (`elect`), with the witness time `T` in `GoalBy`.

Not modelled: the 3D FCC space of Theorem 3 (only Corollary 4's 2D lattice exists in the
library, engine finding F1), and termination (all amoebots disabled), which the goal of §4
does not ask.

## Status

| Source / item | Lean name | Status |
|---|---|---|
| starts (§4 p. 7, Thm 3 p. 14, §3 p. 7) | `Start` | DEFINED |
| persistent assorted frames (pp. 3, 5) | `frameAllowed_none` | PROVED |
| Connected/Read/Write view with link labels (pp. 3-4) | `link`, `pview`, `link_back` | DEFINED, PROVED |
| atomic strong-sequential action, runs | `Algo`, `step`, `run`, `step_idle` | DEFINED, PROVED |
| adapter: link-blind program = #144 `ObjectView.step` | `ofBlind`, `blindProgram`, `step_ofBlind` | PROVED |
| stationary: bodies fixed, zero executed moves | `run_body`, `totalMoves_eq_zero`, `moveCount_eq_zero`, `onMoves_time`, `onMoves_timeBounded` | PROVED |
| fair sequential activations (p. 4) | `Fair`, `fair_iff`, `roundRobin_fair`, `exists_fair` | PROVED |
| rounds as epochs, goal, model | `GoalBy`, `TimeBound`, `epochTime`, `Solves`, `model` | DEFINED |
| admitted instances (one particle, two-particle line) | `single_start`, `pair_start`, `single_admitted`, `pair_admitted` | PROVED |
| successful executions (sequential claim breaks the pair's symmetry) | `claim_goalBy`, `claim_solves_pair`, `claim_timeBound_pair`, `allLeader_solves_single` | PROVED |
| unsuccessful executions | `allLeader_two_leaders`, `allLeader_fails_pair`, `quiet_fails_pair` | PROVED |
| Thm 3 p. 14 / Cor 4 p. 15 (time `O(n)`, no moves) | — | NOT STATED here (generator 2b) |

No survey row is booked or restated by this file. The two row-0 hole lemmas
(`row_reach_east`, `row_no_hole`) repeat `reach_east_row`, `not_isHoleNode_row` of
`Assumptions/Goal/ShapeFormationAmoebots/Deterministic.lean`, whose import closure is too
large for this leaf.
-/

namespace MobilityMatters.Assemble.Matter.SequentialStationaryRuntime

open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.LeaderElectionAmoebots

/-! ## Frames and link labels -/

/-- Persistent frames at the orientation `none`: every frame tuple is allowed (#788). -/
theorem frameAllowed_none {P : Amoebot.Parts}
    (hP : P.orientation = Assumptions.Model.Orientation.None.meaning) {ι : Type}
    (frame : ι → LocalOrientation) : PersistentOrientation.FrameAllowed P frame := by
  unfold PersistentOrientation.FrameAllowed
  rw [hP]
  trivial

/-- The local label of a global direction in a frame. -/
def toLocal (o : LocalOrientation) (g : ZMod 6) : ZMod 6 :=
  if o.flip then o.rot - g else g - o.rot

theorem toGlobal_toLocal (o : LocalOrientation) (g : ZMod 6) : o.toGlobal (toLocal o g) = g := by
  obtain ⟨r, f⟩ := o
  cases f <;> simp [toLocal, LocalOrientation.toGlobal]

/-- What a link tells its endpoint: the neighbour's own label of the shared edge, and whether
the two frames have the same chirality. -/
abbrev Link := ZMod 6 × Bool

/-- The link behind slot `s` of particle `i` (p. 3), if the slot leads to a particle. -/
noncomputable def link {ι : Type} (frame : ι → LocalOrientation) (b : ι → Amp) (i : ι)
    (s : Slot) : Option Link :=
  (target (b i) (frame i) s).bind fun x =>
    (ObjectView.occupant b x).map fun j =>
      (toLocal (frame j) ((frame i).toGlobal s.2 + 3), (frame i).flip == (frame j).flip)

/-- The neighbour's label of a link points back along the same edge. -/
theorem link_back {ι : Type} {frame : ι → LocalOrientation} {b : ι → Amp} {i : ι} {s : Slot}
    {l : Link} (h : link frame b i s = some l) :
    ∃ j, (∃ x, target (b i) (frame i) s = some x ∧ ObjectView.occupant b x = some j) ∧
      (frame j).toGlobal l.1 = (frame i).toGlobal s.2 + 3 ∧
      l.2 = ((frame i).flip == (frame j).flip) := by
  unfold link at h
  cases hx : target (b i) (frame i) s with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    change (ObjectView.occupant b x).map _ = some l at h
    cases hj : ObjectView.occupant b x with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      have h' := Option.some.inj h
      subst h'
      exact ⟨j, ⟨x, rfl, hj⟩, toGlobal_toLocal _ _, rfl⟩

/-! ## Programs, view and runs -/

/-- The runtime's view: #144's cell at each slot, with the link labels of p. 3. -/
abbrev View (k : ℕ) := Slot → Option (ObjectView.Cell (Fin k) × Option Link)

/-- One uniform anonymous constant-memory stationary program: `k` public memory values, the
common initial value, the atomic action (new own memory, one optional write per slot) and the
leader readout. -/
structure Algo where
  k : ℕ
  init : Fin k
  compute : Fin k → View k → Fin k × (Slot → Option (Fin k))
  leader : Fin k → Bool

/-- The view of particle `i`: #144's view (object set `∅`) and the link labels. -/
noncomputable def pview {ι : Type} {k : ℕ} (frame : ι → LocalOrientation)
    (c : ObjectView.Config ι (Fin k)) (i : ι) : View k :=
  fun s => (ObjectView.view ∅ frame c i s).map fun cell => (cell, link frame c.body i s)

/-- One atomic activation of `i`: #144's commit with the movement `stay`. -/
noncomputable def step {ι : Type} [DecidableEq ι] (A : Algo) (frame : ι → LocalOrientation)
    (c : ObjectView.Config ι (Fin A.k)) (i : ι) : ObjectView.Config ι (Fin A.k) where
  body := ObjectView.moveBody ∅ frame c.body i .stay
  mem := ObjectView.writeMem c.body frame c.mem i (A.compute (c.mem i) (pview frame c i)).1
    (A.compute (c.mem i) (pview frame c i)).2

theorem step_body {ι : Type} [DecidableEq ι] (A : Algo) (frame : ι → LocalOrientation)
    (c : ObjectView.Config ι (Fin A.k)) (i : ι) : (step A frame c i).body = c.body := rfl

/-- A disabled activation (no change, no write) leaves the configuration unchanged. -/
theorem step_idle {ι : Type} [DecidableEq ι] {A : Algo} {frame : ι → LocalOrientation}
    {c : ObjectView.Config ι (Fin A.k)} {i : ι}
    (h : A.compute (c.mem i) (pview frame c i) = (c.mem i, fun _ => none)) :
    step A frame c i = c := by
  have hm : ObjectView.writeMem c.body frame c.mem i (c.mem i) (fun _ => none) = c.mem := by
    funext j
    by_cases hj : j = i
    · subst hj
      exact ObjectView.writeMem_self _ _ _ _ _ _
    · exact ObjectView.writeMem_unseen hj (fun s hs => by simp at hs)
  have e1 : (A.compute (c.mem i) (pview frame c i)).1 = c.mem i := by rw [h]
  have e2 : (A.compute (c.mem i) (pview frame c i)).2 = fun _ => none := by rw [h]
  show ObjectView.Config.mk (ObjectView.moveBody ∅ frame c.body i .stay)
      (ObjectView.writeMem c.body frame c.mem i (A.compute (c.mem i) (pview frame c i)).1
        (A.compute (c.mem i) (pview frame c i)).2) = c
  rw [e1, e2, hm]
  rfl

/-- The run from the instance's bodies and uniform initial memory, frames fixed. -/
noncomputable def run (A : Algo) (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) : ℕ → ObjectView.Config (Fin w.n) (Fin A.k)
  | 0 => ObjectView.Model.startOf w A.init
  | t + 1 => step A frame (run A w frame actor t) (actor t)

theorem run_succ (A : Algo) (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) (t : ℕ) :
    run A w frame actor (t + 1) = step A frame (run A w frame actor t) (actor t) := rfl

/-- Stationary: the bodies never change. -/
theorem run_body (A : Algo) (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) : ∀ t, (run A w frame actor t).body = w.init
  | 0 => rfl
  | t + 1 => by rw [run_succ, step_body]; exact run_body A w frame actor t

/-- Stationary: no executed move on any run (#144's count). -/
theorem totalMoves_eq_zero (A : Algo) (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) (T : ℕ) :
    ObjectView.Model.totalMoves (run A w frame actor) T = 0 := by
  unfold ObjectView.Model.totalMoves
  apply Finset.sum_eq_zero
  intro t _
  rw [run_body, run_body, ObjectView.movedCount_self]

/-! ## The adapter to #144's engine -/

/-- A program that ignores the link labels. -/
def ofBlind (k : ℕ) (init : Fin k)
    (f : Fin k → (Slot → Option (ObjectView.Cell (Fin k))) → Fin k × (Slot → Option (Fin k)))
    (leader : Fin k → Bool) : Algo :=
  ⟨k, init, fun q v => f q (fun s => (v s).map Prod.fst), leader⟩

/-- The same program as a #144 program that always stays. -/
def blindProgram (k : ℕ)
    (f : Fin k → (Slot → Option (ObjectView.Cell (Fin k))) → Fin k × (Slot → Option (Fin k))) :
    ObjectView.Program (Fin k) :=
  ⟨fun q v => ((f q v).1, (f q v).2, .stay)⟩

theorem pview_fst {ι : Type} {k : ℕ} (frame : ι → LocalOrientation)
    (c : ObjectView.Config ι (Fin k)) (i : ι) :
    (fun s => (pview frame c i s).map Prod.fst) = ObjectView.view ∅ frame c i := by
  funext s
  cases h : ObjectView.view ∅ frame c i s <;> simp [pview, h]

/-- **Adapter**: on link-blind programs a runtime step is #144's `ObjectView.step` (object set
`∅`, movement `stay`). -/
theorem step_ofBlind {ι : Type} [DecidableEq ι] (k : ℕ) (init : Fin k)
    (f : Fin k → (Slot → Option (ObjectView.Cell (Fin k))) → Fin k × (Slot → Option (Fin k)))
    (leader : Fin k → Bool) (frame : ι → LocalOrientation) (c : ObjectView.Config ι (Fin k))
    (i : ι) :
    step (ofBlind k init f leader) frame c i = ObjectView.step ∅ frame (blindProgram k f) c i := by
  have h := pview_fst frame c i
  show ObjectView.Config.mk (ObjectView.moveBody ∅ frame c.body i .stay)
      (ObjectView.writeMem c.body frame c.mem i
        (f (c.mem i) (fun s => (pview frame c i s).map Prod.fst)).1
        (f (c.mem i) (fun s => (pview frame c i s).map Prod.fst)).2) =
    ObjectView.Config.mk (ObjectView.moveBody ∅ frame c.body i .stay)
      (ObjectView.writeMem c.body frame c.mem i (f (c.mem i) (ObjectView.view ∅ frame c i)).1
        (f (c.mem i) (ObjectView.view ∅ frame c i)).2)
  rw [h]

/-! ## Fair sequential activations -/

/-- An admitted activation sequence: one particle per step, every particle infinitely often. -/
def Fair {n : ℕ} (actor : ℕ → Fin n) : Prop :=
  IsSequential (ObjectView.Model.actorSchedule actor)

theorem fair_iff {n : ℕ} (actor : ℕ → Fin n) : Fair actor ↔ ∀ i T, ∃ t ≥ T, actor t = i := by
  constructor
  · rintro ⟨-, h⟩ i T
    obtain ⟨t, ht, hi⟩ := h i T
    exact ⟨t, ht, (Set.mem_singleton_iff.mp hi).symm⟩
  · intro h
    refine ⟨fun t => ⟨actor t, rfl⟩, fun i T => ?_⟩
    obtain ⟨t, ht, hi⟩ := h i T
    exact ⟨t, ht, Set.mem_singleton_iff.mpr hi.symm⟩

/-- Round robin. -/
def roundRobin {n : ℕ} (h : 0 < n) : ℕ → Fin n := fun t => ⟨t % n, Nat.mod_lt _ h⟩

theorem roundRobin_fair {n : ℕ} (h : 0 < n) : Fair (roundRobin h) := by
  rw [fair_iff]
  intro i T
  refine ⟨i.val + n * T, ?_, Fin.ext ?_⟩
  · have := Nat.mul_le_mul_right T (show 1 ≤ n from h)
    omega
  · show (i.val + n * T) % n = i.val
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt i.isLt

theorem exists_fair {n : ℕ} (h : 0 < n) : ∃ actor : ℕ → Fin n, Fair actor :=
  ⟨roundRobin h, roundRobin_fair h⟩

/-! ## Starts, goal, time, moves and the model -/

/-- An admitted start (§4 p. 7, Thm 3 p. 14). -/
structure Start (w : MatterInstance) : Prop where
  pos : 0 < w.n
  contracted : InitiallyContracted w.init
  valid : w.PhysicallyValid
  shape : SimplyConnectedShape w.occupied

/-- The election run read off the public memories. -/
noncomputable def elect (A : Algo) (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) : ElectionRun (Fin w.n) :=
  ObjectView.Election.electionRun (fun q => A.leader q = true) (run A w frame actor)

/-- `GoalIrrevocable` with the witness time `T`. -/
def GoalBy {ι : Type} (r : ElectionRun ι) (T : ℕ) : Prop :=
  ∃ a, (∀ t ≥ T, r.leader t a) ∧ ∀ t q, r.leader t q → q = a

theorem goalBy_irrevocable {ι : Type} {r : ElectionRun ι} {T : ℕ} (h : GoalBy r T) :
    GoalIrrevocable r := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, T, h1, h2⟩

theorem goalBy_mono {ι : Type} {r : ElectionRun ι} {T T' : ℕ} (h : GoalBy r T) (hT : T ≤ T') :
    GoalBy r T' := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, fun t ht => h1 t (le_trans hT ht), h2⟩

/-- Every admitted run elects irrevocably, under every fixed frame tuple. -/
def Solves (A : Algo) (w : MatterInstance) : Prop :=
  (∃ actor : ℕ → Fin w.n, Fair actor) ∧
    ∀ (frame : Fin w.n → LocalOrientation) (actor : ℕ → Fin w.n), Fair actor →
      GoalIrrevocable (elect A w frame actor)

/-- `m` epochs suffice, uniformly over frames and admitted activation sequences. -/
def TimeBound (A : Algo) (w : MatterInstance) (m : ℕ) : Prop :=
  ∀ (frame : Fin w.n → LocalOrientation) (actor : ℕ → Fin w.n), Fair actor →
    ∀ T, MatterEpochs (ObjectView.Model.actorSchedule actor) m 0 T →
      GoalBy (elect A w frame actor) T

open Classical in
noncomputable def epochTime (A : Algo) (w : MatterInstance) : ℕ :=
  if h : ∃ m, TimeBound A w m then Nat.find h else 0

/-- At most `B` executed moves on every admitted run. -/
def MovesBound (A : Algo) (w : MatterInstance) (B : ℕ) : Prop :=
  ∀ (frame : Fin w.n → LocalOrientation) (actor : ℕ → Fin w.n), Fair actor →
    ∀ T, ObjectView.Model.totalMoves (run A w frame actor) T ≤ B

open Classical in
noncomputable def moveCount (A : Algo) (w : MatterInstance) : ℕ :=
  if h : ∃ B, MovesBound A w B then Nat.find h else 0

theorem movesBound_zero (A : Algo) (w : MatterInstance) : MovesBound A w 0 :=
  fun frame actor _ T => (totalMoves_eq_zero A w frame actor T).le

open Classical in
theorem moveCount_eq_zero (A : Algo) (w : MatterInstance) : moveCount A w = 0 := by
  unfold moveCount
  split_ifs with h
  · exact (Nat.find_eq_zero h).mpr (movesBound_zero A w)
  · rfl

/-- The model of [Briones2023Asynchronous] (2D, Cor. 4); `a` is the variant's assumption
record, supplied by the generator (2b). -/
noncomputable def model (a : Assumptions) : Model where
  assumptions := a
  World := MatterInstance
  Algo := Algo
  goal := Solves
  Solves := Solves
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours _ := 0
  bits A _ := Nat.clog 2 A.k
  time := epochTime
  admits _ w := Start w
  timeBounded A w := ∃ m, TimeBound A w m
  teamAt _ w := w.n
  moves := moveCount
  movesBounded A w := ∃ B, MovesBound A w B

theorem onMoves_time (a : Assumptions) (A : Algo) (w : MatterInstance) :
    (model a).onMoves.time A w = 0 := moveCount_eq_zero A w

theorem onMoves_timeBounded (a : Assumptions) (A : Algo) (w : MatterInstance) :
    (model a).onMoves.timeBounded A w := ⟨0, movesBound_zero A w⟩

theorem admitted_runs_exist {w : MatterInstance} (h : Start w) :
    ∃ actor : ℕ → Fin w.n, Fair actor := exists_fair h.pos

/-! ## Admitted instances -/

theorem row_reach_east {S : Set Node} (hS : ∀ p ∈ S, p.2 = 0) {a b : ℤ} (hb : b ≠ 0) (k : ℕ)
    (h₁ : (a, b) ∉ S) (h₂ : (a + k, b) ∉ S) :
    (lattice.induce Sᶜ).Reachable ⟨(a, b), h₁⟩ ⟨(a + k, b), h₂⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (a + k, b) ∉ S := fun h => hb (hS _ h)
    refine (ih hk).trans (SimpleGraph.Adj.reachable ?_)
    show lattice.Adj (a + k, b) (a + ((k + 1 : ℕ) : ℤ), b)
    exact ⟨0, by simp [dirVec]; ring⟩

theorem row_no_hole {S : Set Node} (hS : ∀ p ∈ S, p.2 = 0) (x : Node) : ¬ IsHoleNode S x := by
  rintro ⟨hx, hfin⟩
  obtain ⟨a, b⟩ := x
  obtain ⟨b', hb', h', hreach⟩ : ∃ b' : ℤ, ∃ _ : b' ≠ 0, ∃ h' : (a, b') ∉ S,
      (lattice.induce Sᶜ).Reachable ⟨(a, b), hx⟩ ⟨(a, b'), h'⟩ := by
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, one_ne_zero, fun h => one_ne_zero (hS _ h), SimpleGraph.Adj.reachable ?_⟩
      show lattice.Adj (a, 0) (a, 1)
      exact ⟨1, by simp [dirVec]⟩
    · exact ⟨b, hb, hx, SimpleGraph.Reachable.refl _⟩
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((a + k, b') : Node)) _ _ hfin
  · intro i j hij
    simpa using hij
  · intro k
    have hk : (a + k, b') ∉ S := fun h => hb' (hS _ h)
    exact ⟨hx, hk, hreach.trans (row_reach_east hS hb' k h' hk)⟩

theorem line_start (n : ℕ) (hn : 1 ≤ n) : Start (lineInstance n) where
  pos := hn
  contracted _ := rfl
  valid := lineInstance_physicallyValid n
  shape := by
    rw [lineInstance_occupied]
    exact ⟨lineNodes_connected n hn, row_no_hole (by rintro p ⟨i, -, rfl⟩; rfl)⟩

theorem single_start : Start (lineInstance 1) := line_start 1 le_rfl

theorem pair_start : Start (lineInstance 2) := line_start 2 (by decide)

theorem single_admitted (a : Assumptions) (A : Algo) : (model a).admits A (lineInstance 1) :=
  single_start

theorem pair_admitted (a : Assumptions) (A : Algo) : (model a).admits A (lineInstance 2) :=
  pair_start

/-! ## A successful execution: sequential claim on the pair

State `0` is idle, `1` leader, `2` follower. An idle actor becomes leader and writes
"follower" through every port; any other state is disabled. On the two-particle line the
first actor wins: the sequential atomic write breaks the symmetry that no program could break
without neighbour writes (engine finding E1, `T275.rows_false`), under every frame tuple and
every activation sequence. -/

def claim : Algo where
  k := 3
  init := 0
  compute q _ := if q = 0 then (1, fun _ => some 2) else (q, fun _ => none)
  leader q := decide (q = 1)

theorem claim_compute_ne {q : Fin 3} (h : q ≠ 0) (v : View 3) :
    claim.compute q v = (q, fun _ => none) := by
  simp [claim, h]

/-- The two particles of the line see each other, under any frames. -/
theorem pair_sees (frame : Fin 2 → LocalOrientation) (i j : Fin 2) (hij : i ≠ j) :
    ∃ s, ObjectView.Sees (lineInstance 2).init frame i j s := by
  refine ⟨(false, toLocal (frame i) (if i = 0 then 0 else 3)), ((j.val : ℤ), 0), ?_, ?_⟩
  · simp only [target, origin, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      toGlobal_toLocal]
    revert i j
    decide
  · simp [lineInstance, Amp.occupied]

def claimMem {n : ℕ} (a : Fin n) : Fin n → Fin 3 := fun j => if j = a then 1 else 2

theorem claim_run_one (frame : Fin (lineInstance 2).n → LocalOrientation)
    (actor : ℕ → Fin (lineInstance 2).n) :
    (run claim (lineInstance 2) frame actor 1).mem = claimMem (actor 0) := by
  funext j
  show ObjectView.writeMem (lineInstance 2).init frame (fun _ => (0 : Fin 3)) (actor 0)
      (claim.compute (0 : Fin 3) (pview frame (run claim (lineInstance 2) frame actor 0) (actor 0))).1
      (claim.compute (0 : Fin 3) (pview frame (run claim (lineInstance 2) frame actor 0) (actor 0))).2 j =
    claimMem (actor 0) j
  have hc : ∀ v, claim.compute (0 : Fin 3) v = ((1 : Fin 3), fun _ => some (2 : Fin 3)) :=
    fun v => by simp [claim]
  rw [hc]
  unfold claimMem
  split_ifs with hj
  · subst hj
    exact ObjectView.writeMem_self _ _ _ _ _ _
  · obtain ⟨s, hs⟩ := pair_sees frame (actor 0) j (Ne.symm hj)
    exact ObjectView.writeMem_seen hj hs rfl (fun _ _ _ => rfl)

theorem claim_run_stable (frame : Fin (lineInstance 2).n → LocalOrientation)
    (actor : ℕ → Fin (lineInstance 2).n) (t : ℕ)
    (ht : 1 ≤ t) : run claim (lineInstance 2) frame actor t = run claim (lineInstance 2) frame actor 1 := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [show run claim (lineInstance 2) frame actor (t + 1) =
      step claim frame (run claim (lineInstance 2) frame actor t) (actor t) from rfl, ih]
    apply step_idle
    apply claim_compute_ne
    rw [claim_run_one]
    unfold claimMem
    split_ifs <;> decide

theorem claim_goalBy (frame : Fin (lineInstance 2).n → LocalOrientation)
    (actor : ℕ → Fin (lineInstance 2).n) :
    GoalBy (elect claim (lineInstance 2) frame actor) 1 := by
  refine ⟨actor 0, fun t ht => ?_, fun t q hq => ?_⟩
  · show claim.leader ((run claim (lineInstance 2) frame actor t).mem (actor 0)) = true
    rw [claim_run_stable frame actor t ht, claim_run_one]
    simp [claimMem, claim]
  · change claim.leader ((run claim (lineInstance 2) frame actor t).mem q) = true at hq
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · change claim.leader (0 : Fin 3) = true at hq
      exact absurd hq (by decide)
    · rw [claim_run_stable frame actor t ht, claim_run_one] at hq
      by_contra hne
      exact hne (by simpa [claimMem, claim] using hq)

theorem claim_solves_pair : Solves claim (lineInstance 2) :=
  ⟨exists_fair (by decide), fun frame actor _ => goalBy_irrevocable (claim_goalBy frame actor)⟩

/-- One epoch suffices on the pair: the time reading is not vacuous. -/
theorem claim_timeBound_pair : TimeBound claim (lineInstance 2) 1 := by
  rintro frame actor - T ⟨u, ⟨-, hall⟩, huT⟩
  obtain ⟨r, -, hru, -⟩ := hall (0 : Fin 2)
  exact goalBy_mono (claim_goalBy frame actor) (by change u ≤ T at huT; omega)

theorem claim_timeBounded_pair (a : Assumptions) :
    (model a).timeBounded claim (lineInstance 2) := ⟨1, claim_timeBound_pair⟩

/-! ## Unsuccessful executions -/

/-- Everybody declares itself leader at once and never changes. -/
def allLeader : Algo where
  k := 1
  init := 0
  compute q _ := (q, fun _ => none)
  leader _ := true

/-- On the pair, both particles are leaders at time `0` of every run. -/
theorem allLeader_two_leaders (frame : Fin (lineInstance 2).n → LocalOrientation)
    (actor : ℕ → Fin (lineInstance 2).n) :
    (elect allLeader (lineInstance 2) frame actor).leader 0 (0 : Fin 2) ∧
      (elect allLeader (lineInstance 2) frame actor).leader 0 (1 : Fin 2) := ⟨rfl, rfl⟩

theorem allLeader_fails_pair : ¬ Solves allLeader (lineInstance 2) := by
  rintro ⟨-, h⟩
  obtain ⟨a, -, -, honly⟩ := h (fun _ => ⟨0, false⟩) (roundRobin (by decide))
    (roundRobin_fair _)
  have h0 := honly 0 (0 : Fin 2) rfl
  have h1 := honly 0 (1 : Fin 2) rfl
  exact absurd (h0.trans h1.symm) (show (0 : Fin 2) ≠ 1 by decide)

theorem allLeader_solves_single : Solves allLeader (lineInstance 1) :=
  ⟨exists_fair (by decide), fun _ _ _ =>
    ⟨(0 : Fin 1), 0, fun _ _ => rfl, fun _ q _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩

/-- Nobody ever declares: no leader on the pair. -/
def quiet : Algo where
  k := 1
  init := 0
  compute q _ := (q, fun _ => none)
  leader _ := false

theorem quiet_fails_pair : ¬ Solves quiet (lineInstance 2) := by
  rintro ⟨-, h⟩
  obtain ⟨a, T, hl, -⟩ := h (fun _ => ⟨0, false⟩) (roundRobin (by decide)) (roundRobin_fair _)
  exact Bool.false_ne_true (hl T le_rfl)

end MobilityMatters.Assemble.Matter.SequentialStationaryRuntime
