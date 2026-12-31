module

public import MobilityMatters.Common.Async

@[expose] public section

/-!
# The asynchronous semantics with the Look-time frame (GR-async bridge, task #376)

`Common/Async.lean` stores in `AState.seen` only the configuration an entity saw
at its last *Look*, and its *Move* applies the adversary's choice **of the Move
time**.  In the asynchronous model of [Flocchini1999Hard], §2 and
[Prencipe2007Impossibility], §2 the *Move* of a robot is computed from a
**stale** snapshot: what the robot moves on is the frame of its *Look*.  The
plane event runs (`Assemble/Plane/Compose.lean`, PE3) already evaluate a *Move*
in the frame fixed at the *Look*.  This file gives the shared bridge the same
semantics, in a leaf module (option (B) of the task contract, coordinator ruling
of 2 Dec 2026): `Common/Async.lean` itself has about 2,200 dependent modules and
is not edited.

* `LState`: the state carries, for every entity, the snapshot, the action, and
  the **Look-time frame**: the configuration it saw *and* the adversary's choice
  at its *Look* (`seen : ι → Option ((ι → Pos × Light) × Adv)`).
* `LState.run`: a *Look* stores the snapshot, the configuration and the
  adversary's choice; a *Compute* uses the stored snapshot; a *Move* applies the
  **stored** (Look-time) adversary's choice to the **stored** configuration --
  the adversary's choice of the Move time is ignored.
* `LAsyncExecution` and its `state`, `Ordered`, `Fair`.

## Results

| Statement | Lean name | Status |
|---|---|---|
| projection to `AState` commutes with one event when the stored choice is the current one | `LState.run_toA` | PROVED |
| the stored frame comes from the last *Look* of the entity | `LAsyncExecution.seen_spec` | PROVED |
| the Look-time run agrees with `AState.run` when the choice is constant on every Look→Move cycle | `LAsyncExecution.state_toA_of_cycleConstant` | PROVED |
| the round expansion has constant choice on every cycle | `Execution.toAsync_cycleConstant` | PROVED |
| the expansion has the round configurations at the round boundaries | `Execution.toAsyncL_conf` | PROVED |
| FSYNC / SSYNC are special cases of the Look-time ASYNC | `Execution.fsync_is_asyncL`, `Execution.ssync_is_asyncL` | PROVED |
| sanity: a robot moves on a stale view (Look-time frame), in a fair run, and the Move-time semantics would differ | `Sanity.stale_view_move_admitted` | PROVED |

Not formalised here: the *order* (`Ordered`) of the sanity run's infinite
event sequence (the semantics enforces the order of the events it acts on, as
in `Common/Async.lean`); the migration of the consumers of `Common/Async.lean`,
which move to this file in their own tasks.

[Flocchini1999Hard]: https://doi.org/10.1023/A:1009009113242
[Prencipe2007Impossibility]: https://doi.org/10.1016/j.icma.2007.04.005
-/

namespace MobilityMatters.Common.Async

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The state with the Look-time frame -/

/-- The **state** of an asynchronous execution with the Look-time frame.

* `conf` is the current configuration;
* `snap` is the snapshot each entity holds;
* `act` is the action each entity holds;
* `seen` is the **frame** of the last *Look* of each entity: the configuration it
  saw and the adversary's choice at that *Look*.  Its *Move* is evaluated in that
  frame, however stale it is. -/
structure LState (sys : System ι) (S : Type*) where
  /-- the current configuration -/
  conf : Configuration sys S
  /-- the snapshot each entity holds -/
  snap : ι → Option sys.Snap
  /-- the action each entity holds -/
  act : ι → Option sys.Act
  /-- the configuration and the adversary's choice at the last Look of each entity -/
  seen : ι → Option ((ι → sys.Pos × sys.Light) × sys.Adv)

/-- The **effect of an event** with the Look-time frame.  The adversary's choice
`adv` is the one of the time of the event; it is used by a *Look* (for the
snapshot, and it is stored), and it is **ignored** by a *Move*, which applies
the choice stored at the entity's last *Look*. -/
noncomputable def LState.run {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : LState sys S) (e : Event ι) : LState sys S :=
  letI := Classical.decEq ι
  match e with
  | .idle => s
  | .look i =>
    { s with
      snap := Function.update s.snap i (some (sys.look adv (fun j => (s.conf j).1) i))
      seen := Function.update s.seen i (some ((fun j => (s.conf j).1), adv)) }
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
    | some a, some (cf, b) =>
      { s with
        conf := Function.update s.conf i ((sys.move b cf i a, (s.conf i).1.2), (s.conf i).2)
        act := Function.update s.act i none }
    | _, _ => s

/-- The **projection** to the state of `Common/Async.lean`: forget the stored
adversary's choice. -/
def LState.toA {sys : System ι} {S : Type*} (s : LState sys S) : AState sys S :=
  ⟨s.conf, s.snap, s.act, fun i => (s.seen i).map Prod.fst⟩

/-- An event other than a *Look* of `i` leaves the frame of `i` unchanged. -/
theorem LState.run_seen_of_ne {sys : System ι} {S : Type*} (alg : Algorithm sys S)
    (adv : sys.Adv) (s : LState sys S) (e : Event ι) (i : ι) (he : e ≠ .look i) :
    (s.run alg adv e).seen i = s.seen i := by
  classical
  cases e with
  | idle => rfl
  | look j =>
    have hji : i ≠ j := fun h => he (h ▸ rfl)
    simp only [LState.run]
    exact Function.update_of_ne hji _ _
  | compute j =>
    simp only [LState.run]
    split <;> rfl
  | move j =>
    simp only [LState.run]
    split <;> rfl

/-- A *Look* of `i` stores the current configuration and the current choice. -/
theorem LState.run_look_seen {sys : System ι} {S : Type*} (alg : Algorithm sys S)
    (adv : sys.Adv) (s : LState sys S) (i : ι) :
    (s.run alg adv (.look i)).seen i = some ((fun j => (s.conf j).1), adv) := by
  classical
  simp only [LState.run]
  exact Function.update_self _ _ _

/-- **One event.**  The Look-time semantics and the semantics of
`Common/Async.lean` agree on an event whenever, for a *Move*, the stored choice
is the current one. -/
theorem LState.run_toA {sys : System ι} {S : Type*} (alg : Algorithm sys S) (adv : sys.Adv)
    (s : LState sys S) (e : Event ι)
    (h : ∀ i cf b, e = .move i → s.act i ≠ none → s.seen i = some (cf, b) → b = adv) :
    (s.run alg adv e).toA = s.toA.run alg adv e := by
  classical
  cases e with
  | idle => rfl
  | look i =>
    simp only [LState.run, AState.run, LState.toA]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  | compute i =>
    simp only [LState.run, AState.run, LState.toA]
    cases hs : s.snap i <;> rfl
  | move i =>
    simp only [LState.run, AState.run, LState.toA]
    cases ha : s.act i with
    | none => simp
    | some a =>
      cases hs : s.seen i with
      | none => simp
      | some p =>
        obtain ⟨cf, b⟩ := p
        have hb : b = adv := h i cf b rfl (by simp [ha]) hs
        subst hb
        simp

/-! ## The execution -/

/-- An **asynchronous execution with the Look-time frame**: a starting
configuration, the event at each time, and the adversary's choice at each time. -/
structure LAsyncExecution (sys : System ι) {S : Type*} (alg : Algorithm sys S) where
  /-- the configuration at the beginning of the execution -/
  c₀ : Configuration sys S
  /-- the event at each time -/
  ev : ℕ → Event ι
  /-- the adversary's choice at each time -/
  adv : ℕ → sys.Adv

/-- The **state** of the execution after `t` events. -/
noncomputable def LAsyncExecution.state {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) : ℕ → LState sys S
  | 0 => ⟨e.c₀, fun _ => none, fun _ => none, fun _ => none⟩
  | t + 1 => (e.state t).run alg (e.adv t) (e.ev t)

/-- The **configuration** of the execution after `t` events. -/
noncomputable def LAsyncExecution.conf {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) (t : ℕ) : Configuration sys S :=
  (e.state t).conf

/-- The execution is ordered. -/
def LAsyncExecution.Ordered {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) : Prop :=
  MobilityMatters.Common.Async.Ordered e.ev

/-- The execution is fair. -/
def LAsyncExecution.Fair {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) : Prop :=
  MobilityMatters.Common.Async.Fair e.ev

/-- The same data read with the Move-time semantics of `Common/Async.lean`. -/
def LAsyncExecution.toA {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) : AsyncExecution sys alg :=
  ⟨e.c₀, e.ev, e.adv⟩

/-- The same data read with the Look-time semantics. -/
def AsyncExecution.toL {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : AsyncExecution sys alg) : LAsyncExecution sys alg :=
  ⟨e.c₀, e.ev, e.adv⟩

/-- The adversary's choice is **constant on every cycle**: the choice at a *Look*
of an entity is the choice at the next *Move* of that entity that follows with
no other *Look* of it in between. -/
def CycleConstant {A : Type*} (ev : ℕ → Event ι) (adv : ℕ → A) : Prop :=
  ∀ t' t i, t' < t → ev t' = .look i → ev t = .move i →
    (∀ u, t' < u → u < t → ev u ≠ .look i) → adv t' = adv t

/-- **The stored frame** of an entity comes from its last *Look*: the frame of
`i` at the time `t` was stored at a *Look* of `i` at a time `t' < t`, with the
choice of the time `t'`, and `i` does not look between `t'` and `t`. -/
theorem LAsyncExecution.seen_spec {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : LAsyncExecution sys alg) :
    ∀ t i cf b, (e.state t).seen i = some (cf, b) →
      ∃ t' < t, e.ev t' = .look i ∧ b = e.adv t' ∧ ∀ u, t' < u → u < t → e.ev u ≠ .look i := by
  intro t
  induction t with
  | zero => intro i cf b h; simp [LAsyncExecution.state] at h
  | succ t ih =>
    intro i cf b h
    by_cases hl : e.ev t = .look i
    · have h' : (e.state (t + 1)).seen i = some ((fun j => ((e.state t).conf j).1), e.adv t) := by
        show ((e.state t).run alg (e.adv t) (e.ev t)).seen i = _
        rw [hl]
        exact LState.run_look_seen alg _ _ i
      rw [h'] at h
      have hb : b = e.adv t := by
        have := congrArg (Option.map Prod.snd) h
        simpa using this.symm
      exact ⟨t, Nat.lt_succ_self t, hl, hb, fun u h1 h2 => absurd h2 (by omega)⟩
    · have h' : (e.state (t + 1)).seen i = (e.state t).seen i :=
        LState.run_seen_of_ne alg _ _ _ i hl
      rw [h'] at h
      obtain ⟨t', ht', hl', hb, hno⟩ := ih i cf b h
      refine ⟨t', by omega, hl', hb, fun u h1 h2 => ?_⟩
      by_cases hu : u = t
      · subst hu; exact hl
      · exact hno u h1 (by omega)

/-- **The agreement.**  When the adversary's choice is constant on every cycle,
the Look-time semantics and the Move-time semantics of `Common/Async.lean`
produce the same states (up to the stored choice). -/
theorem LAsyncExecution.state_toA_of_cycleConstant {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : LAsyncExecution sys alg) (h : CycleConstant e.ev e.adv) :
    ∀ t, (e.state t).toA = e.toA.state t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((e.state t).run alg (e.adv t) (e.ev t)).toA = (e.toA.state t).run alg (e.adv t) (e.ev t)
    rw [← ih]
    apply LState.run_toA
    intro i cf b hm _ hs
    obtain ⟨t', ht', hl, hb, hno⟩ := e.seen_spec t i cf b hs
    rw [hb]
    exact h t' t i ht' hl hm hno

/-- The configurations agree under the same hypothesis. -/
theorem LAsyncExecution.conf_eq_of_cycleConstant {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : LAsyncExecution sys alg) (h : CycleConstant e.ev e.adv)
    (t : ℕ) : e.conf t = (e.toA.state t).conf := by
  have := congrArg AState.conf (e.state_toA_of_cycleConstant h t)
  simpa [LState.toA, LAsyncExecution.conf] using this

/-! ## The events of the round expansion -/

section Expansion

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Classical

theorem slotEvent_eq_look {σ : RoundSchedule ι} {t p j : ℕ} {i : ι}
    (h : slotEvent σ t p j = .look i) : p = 0 ∧ ent (ι := ι) j = i := by
  unfold slotEvent at h
  simp only at h
  split_ifs at h
  · match p, h with
    | 0, h => exact ⟨rfl, by simpa using h⟩
    | 1, h => simp at h
    | n + 2, h => simp at h

theorem slotEvent_eq_move {σ : RoundSchedule ι} {t p j : ℕ} {i : ι}
    (h : slotEvent σ t p j = .move i) : 2 ≤ p ∧ ent (ι := ι) j = i ∧ ent (ι := ι) j ∈ σ t := by
  unfold slotEvent at h
  simp only at h
  split_ifs at h with hm
  · match p, h with
    | 0, h => simp at h
    | 1, h => simp at h
    | n + 2, h => exact ⟨by omega, by simpa using h, hm⟩

theorem N_pos : 0 < N (ι := ι) := by simp [N, Fintype.card_pos]

/-- A *Look* of `i` in the expansion is at the slot `idx i` of its round. -/
theorem expandEvent_eq_look {σ : RoundSchedule ι} {s : ℕ} {i : ι}
    (h : expandEvent σ s = .look i) : s % roundLength (ι := ι) = idx i := by
  unfold expandEvent at h
  simp only at h
  split_ifs at h with h1 h2
  · obtain ⟨-, he⟩ := slotEvent_eq_look h
    exact ent_inj h1 (idx_lt i) (by rw [he, ent_idx])
  · exact absurd (slotEvent_eq_look h).1 (by norm_num)
  · exact absurd (slotEvent_eq_look h).1 (by norm_num)

/-- A *Move* of `i` in the expansion is at the slot `2 N + idx i` of a round in
which `i` is activated. -/
theorem expandEvent_eq_move {σ : RoundSchedule ι} {s : ℕ} {i : ι}
    (h : expandEvent σ s = .move i) :
    s % roundLength (ι := ι) = 2 * N (ι := ι) + idx i ∧ i ∈ σ (s / roundLength (ι := ι)) := by
  have hlt : s % roundLength (ι := ι) < 3 * N (ι := ι) := Nat.mod_lt _ (roundLength_pos (ι := ι))
  unfold expandEvent at h
  simp only at h
  split_ifs at h with h1 h2
  · exact absurd (slotEvent_eq_move h).1 (by norm_num)
  · exact absurd (slotEvent_eq_move h).1 (by norm_num)
  · obtain ⟨-, he, hm⟩ := slotEvent_eq_move h
    have hk : s % roundLength (ι := ι) - 2 * N (ι := ι) < N (ι := ι) := by
      simp only [roundLength] at hlt ⊢; omega
    have := ent_inj hk (idx_lt i) (by rw [he, ent_idx])
    refine ⟨by omega, ?_⟩
    rw [he] at hm
    exact hm

end Expansion

end MobilityMatters.Common.Async

/-! ## The bridge: the rounds are special cases of the Look-time ASYNC -/

namespace MobilityMatters.Common

open Async
open MobilityMatters.Schedule

/-- The **asynchronous expansion** of a round execution, read with the Look-time
frame: the same data as `Execution.toAsync`. -/
noncomputable def Execution.toAsyncL {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) : LAsyncExecution sys alg :=
  e.toAsync.toL

section Bridge

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Classical

/-- In the round expansion the adversary's choice is **constant on every
cycle**: a *Move* of `i` and the last *Look* of `i` before it are in the same
round. -/
theorem Execution.toAsync_cycleConstant {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : CycleConstant e.toAsync.ev e.toAsync.adv := by
  intro t' t i htt hl hm hno
  change expandEvent e.sched t' = .look i at hl
  change expandEvent e.sched t = .move i at hm
  change e.adv (t' / roundLength (ι := ι)) = e.adv (t / roundLength (ι := ι))
  obtain ⟨hmod, hmem⟩ := expandEvent_eq_move hm
  set L := roundLength (ι := ι) with hL
  set r := t / L with hr
  have hdm : L * r + t % L = t := Nat.div_add_mod t L
  have hLpos : 0 < L := roundLength_pos (ι := ι)
  have hidx := idx_lt i
  have hNpos : 0 < N (ι := ι) := N_pos
  have hmodlt : t % L < L := Nat.mod_lt _ hLpos
  -- the Look of `i` in the round `r`
  have hlook : e.toAsync.ev (roundStart (ι := ι) r + idx i) = .look i := by
    change expandEvent e.sched (roundStart (ι := ι) r + idx i) = .look i
    rw [expandEvent_round_look e.sched r (idx i) hidx,
      slotEvent_look e.sched r (idx i) (by rw [ent_idx]; exact hmem), ent_idx]
  have hrs : roundStart (ι := ι) r = L * r := rfl
  have hge : L * r + idx i ≤ t' := by
    by_contra hcon
    exact hno (roundStart (ι := ι) r + idx i) (by rw [hrs]; omega) (by rw [hrs]; omega) hlook
  have hdiv : t' / L = r := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul, Nat.mul_comm]; omega
  rw [hdiv]

/-- The Look-time expansion has the same states as the Move-time expansion. -/
theorem Execution.toAsyncL_state {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (t : ℕ) : (e.toAsyncL.state t).toA = e.toAsync.state t :=
  e.toAsyncL.state_toA_of_cycleConstant e.toAsync_cycleConstant t

/-- The Look-time expansion of a round execution has, at the end of every round,
the configuration of the round execution. -/
theorem Execution.toAsyncL_conf {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) :
    ∀ t, (e.toAsyncL.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1) := by
  intro t
  have h := congrArg AState.conf (e.toAsyncL_state (roundStart (ι := ι) (t + 1)))
  rw [← e.toAsync_conf t]
  simpa [LState.toA] using h

/-- **FSYNC is a special case of the Look-time ASYNC.** -/
theorem Execution.fsync_is_asyncL {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (h : IsFSync e.sched) :
    e.toAsyncL.Fair ∧
      (∀ t, (e.toAsyncL.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1)) :=
  ⟨(e.fsync_is_async h).1, e.toAsyncL_conf⟩

/-- **SSYNC is a special case of the Look-time ASYNC.** -/
theorem Execution.ssync_is_asyncL {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (h : IsSSync e.sched) :
    e.toAsyncL.Fair ∧
      (∀ t, (e.toAsyncL.state (roundStart (ι := ι) (t + 1))).conf = e.conf (t + 1)) :=
  ⟨(e.ssync_is_async h).1, e.toAsyncL_conf⟩

end Bridge

end MobilityMatters.Common

/-! ## Sanity: a robot moves on a stale view -/

namespace MobilityMatters.Common.Async.Sanity

open MobilityMatters.Common.Async

/-- Two robots on the naturals.  A robot sees the whole configuration; its action
is a destination; the adversary's choice `true` lets the robot reach its
destination, `false` stops it where it stood in the frame. -/
def sys : System (Fin 2) where
  Pos := ℕ
  Light := Unit
  Snap := Fin 2 → ℕ × Unit
  Act := ℕ
  Adv := Bool
  look := fun _ cf _ => cf
  move := fun b cf i a => if b then a else (cf i).1

/-- The algorithm: go to the sum of the two positions plus one. -/
def alg : Algorithm sys Unit where
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), (v 0).1 + (v 1).1 + 1)

/-- The event pattern of one period: robot `0` looks, then robot `1` performs a
whole cycle, then robot `0` computes and moves -- on its stale view. -/
def pattern : ℕ → Event (Fin 2)
  | 0 => .look 0
  | 1 => .look 1
  | 2 => .compute 1
  | 3 => .move 1
  | 4 => .compute 0
  | _ => .move 0

/-- The stale-view run: robots at `0` and `1`, the pattern repeated forever; the
adversary stops nobody, except at the *Move* times of robot `0`. -/
def run : LAsyncExecution sys alg where
  c₀ := fun i => ((i.val, ()), ())
  ev := fun t => pattern (t % 6)
  adv := fun t => decide (t % 6 ≠ 5)

/-- The position of the robot `i` in a state, as a natural number. -/
def pos (s : LState sys Unit) (i : Fin 2) : ℕ := (s.conf i).1.1

/-- The position of the robot `i` in a state of the Move-time semantics. -/
def posA (s : AState sys Unit) (i : Fin 2) : ℕ := (s.conf i).1.1

theorem run_fair : run.Fair := by
  intro i
  have key : ∀ k : ℕ, k < 6 → ∀ T, run.ev (6 * T + k) = pattern k := by
    intro k hk T
    show pattern ((6 * T + k) % 6) = pattern k
    congr 1
    omega
  refine ⟨fun T => ?_, fun T => ?_, fun T => ?_⟩ <;> fin_cases i
  · exact ⟨6 * T + 0, by omega, key 0 (by norm_num) T⟩
  · exact ⟨6 * T + 1, by omega, key 1 (by norm_num) T⟩
  · exact ⟨6 * T + 4, by omega, key 4 (by norm_num) T⟩
  · exact ⟨6 * T + 2, by omega, key 2 (by norm_num) T⟩
  · exact ⟨6 * T + 5, by omega, key 5 (by norm_num) T⟩
  · exact ⟨6 * T + 3, by omega, key 3 (by norm_num) T⟩

/-- **Sanity: a robot moves on a stale view, and the run is admitted.**  In the
fair run `run`:

* at its *Move* (time `5`) robot `0` holds the frame of its *Look* at time `0`:
  the configuration `(0, 1)` and the choice `true`;
* that view is **stale**: robot `1` has moved to `2` meanwhile;
* robot `0` moves to `2` -- the destination computed from the stale view `(0, 1)`,
  not the `3` a fresh view `(0, 2)` would give -- because the Look-time choice
  `true` is applied;
* the Move-time semantics of `Common/Async.lean`, on the same data, applies the
  choice `false` of the Move time and leaves robot `0` at `0`. -/
theorem stale_view_move_admitted :
    run.Fair ∧
    (run.state 5).seen 0 = some ((fun j => (run.c₀ j).1), true) ∧
    (fun j => ((run.state 5).conf j).1) ≠ (fun j => (run.c₀ j).1) ∧
    pos (run.state 6) 0 = 2 ∧
    pos (run.state 5) 0 + pos (run.state 5) 1 + 1 = 3 ∧
    posA (run.toA.state 6) 0 = 0 := by
  refine ⟨run_fair, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [LAsyncExecution.state, LState.run, AsyncExecution.state, AState.run, run,
    LAsyncExecution.toA, pattern, alg, sys, pos, posA, Function.update, funext_iff, Fin.forall_fin_two]

end MobilityMatters.Common.Async.Sanity
