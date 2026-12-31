module

public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The event model of asynchronous Look–Compute–Move (generic core)

The generic part of the true ASYNC model of `Assemble/PlaneAsync.lean` (the design is in
`proof/plane-async-prototype.md`): phases, events, states, runs, fairness, goals, epochs, and
the embedding of round executions (`roundRun`).  It depends only on the round engine, so that
the plane assembler (`Assemble/Plane.lean`) can read the runs of its `async` scheduler value as
event runs (migration of 11 Nov 2026, `proof/plane-async-migration.md`).
-/

namespace MobilityMatters.Assemble.PlaneEvents

open Classical
open MobilityMatters.Common MobilityMatters.Schedule

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Paths, phases, events, states -/

/-- The **paths** of a system: `on x y z` says that the point `z` lies on the path that a robot
at `x` follows towards the target `y`.  In the plane the path is the segment. -/
structure Paths (sys : System (Fin n)) where
  /-- `z` lies on the path from `x` towards `y` -/
  on : sys.Pos → sys.Pos → sys.Pos → Prop
  /-- **The light a *Compute* leaves** (11 Nov 2026): from the snapshot of the *Compute*, the
  light the robot shows and the light the algorithm computed.  The default writes the computed
  light, as the *Compute* of the round engine (`Common.step`) does; the plane writes the shown
  light back for a program that **keeps** it (FCOM `Keep`, [Masuzawa2026Disorientation] §2.1:
  "Keep denotes the empty update and leaves the entire light unchanged"). -/
  write : sys.Snap → sys.Light → sys.Light → sys.Light := fun _ _ l => l

/-- The paths **write the computed light** (the default `write`): the *Compute* of an event run
is then the *Compute* of the round engine. -/
def Paths.Plain {sys : System (Fin n)} (paths : Paths sys) : Prop :=
  ∀ v o l, paths.write v o l = l

/-- The **phase** of a robot. -/
inductive Phase (sys : System (Fin n)) where
  /-- waiting: the robot holds nothing -/
  | idle : Phase sys
  /-- the robot holds a snapshot: the adversary's choice at the *Look* and the positions and
  colours it saw -/
  | looked (adv : sys.Adv) (seen : Fin n → sys.Pos × sys.Light) : Phase sys
  /-- the robot has computed and is moving towards its target -/
  | moving (target : sys.Pos) : Phase sys

/-- An **event** of an ASYNC run. -/
inductive Ev (n : ℕ) (Q : Type*) where
  /-- nothing happens -/
  | idle : Ev n Q
  /-- *Look* of robot `i` -/
  | look (i : Fin n) : Ev n Q
  /-- end of the *Compute* of robot `i`, and start of its *Move* -/
  | compute (i : Fin n) : Ev n Q
  /-- robot `i` advances to the point `q` of its path -/
  | progress (i : Fin n) (q : Q) : Ev n Q
  /-- end of the *Move* of robot `i` -/
  | arrive (i : Fin n) : Ev n Q

/-- The **state** of an ASYNC run: the configuration (positions, colours, internal states) and
the phase of every robot. -/
structure EState (sys : System (Fin n)) (S : Type*) where
  /-- positions, colours and internal states -/
  conf : Configuration sys S
  /-- the phase of each robot -/
  phase : Fin n → Phase sys

variable {sys : System (Fin n)} {S : Type*}

/-- The positions and colours of a configuration. -/
def EState.seen (s : EState sys S) : Fin n → sys.Pos × sys.Light := fun j => (s.conf j).1

theorem EState.ext' {s t : EState sys S} (h1 : s.conf = t.conf) (h2 : s.phase = t.phase) :
    s = t := by
  cases s; cases t; simp_all

/-- The **effect of an event**. -/
noncomputable def EState.run (alg : Algorithm sys S) (paths : Paths sys) (adv : sys.Adv)
    (s : EState sys S) : Ev n sys.Pos → EState sys S
  | .idle => s
  | .look i =>
    match s.phase i with
    | .idle => { s with phase := Function.update s.phase i (.looked adv s.seen) }
    | _ => s
  | .compute i =>
    match s.phase i with
    | .looked a cf =>
      let out := alg.compute (s.conf i).2 (sys.look a cf i)
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2 out.2.1), out.1)
        phase := Function.update s.phase i (.moving (sys.move a cf i out.2.2)) }
    | _ => s
  | .progress i q =>
    match s.phase i with
    | .moving y =>
      if paths.on (s.conf i).1.1 y q then
        { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) }
      else s
    | _ => s
  | .arrive i =>
    match s.phase i with
    | .moving y =>
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle }
    | _ => s

/-- An **ASYNC run**: the initial configuration (every robot waiting), the event at every time
and the adversary's choice at every time. -/
structure ERun (sys : System (Fin n)) {S : Type*} (alg : Algorithm sys S) (paths : Paths sys) where
  /-- the initial configuration -/
  c₀ : Configuration sys S
  /-- the event at each time -/
  ev : ℕ → Ev n sys.Pos
  /-- the adversary's choice at each time -/
  adv : ℕ → sys.Adv

variable {alg : Algorithm sys S} {paths : Paths sys}

/-- The state of a run after `t` events. -/
noncomputable def ERun.state (r : ERun sys alg paths) : ℕ → EState sys S
  | 0 => ⟨r.c₀, fun _ => .idle⟩
  | t + 1 => (r.state t).run alg paths (r.adv t) (r.ev t)

/-- The positions of a run at time `t`. -/
noncomputable def ERun.pos (r : ERun sys alg paths) (t : ℕ) : Fin n → sys.Pos :=
  fun i => ((r.state t).conf i).1.1

/-- Robot `i` **looks** at time `t` (the event is a *Look* and the robot is waiting). -/
def ERun.Looks (r : ERun sys alg paths) (t : ℕ) (i : Fin n) : Prop :=
  r.ev t = .look i ∧ (r.state t).phase i = .idle

/-- Robot `i` **completes a cycle** at time `t` (the event ends its *Move*). -/
def ERun.Completes (r : ERun sys alg paths) (t : ℕ) (i : Fin n) : Prop :=
  r.ev t = .arrive i ∧ ∃ y, (r.state t).phase i = .moving y

/-- **Fairness**: every robot completes infinitely many cycles. -/
def ERun.Fair (r : ERun sys alg paths) : Prop :=
  ∀ i T, ∃ t ≥ T, r.Completes t i

/-! ## Goals and epochs -/

/-- A goal **holds from time `T`**: there is a witness `x` (the gathering point, the final
configuration, ...) such that the configuration satisfies `G x` at every time from `T` on. -/
def ERun.HoldsFrom {X : Type*} (r : ERun sys alg paths)
    (G : X → (Fin n → sys.Pos × sys.Light) → Prop) (T : ℕ) : Prop :=
  ∃ x, ∀ t ≥ T, G x (r.state t).seen

/-- An **epoch** of an event run: the times `s, …, u - 1` contain a *Look* of every robot and a
later completed cycle of it. -/
def ERun.Epoch (r : ERun sys alg paths) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- The times `s, …, t - 1` contain `m` consecutive epochs. -/
def ERun.EpochsBetween (r : ERun sys alg paths) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.Epoch s u ∧ r.EpochsBetween m u t

/-- The goal is **done within `m` epochs**: it holds from every time by which `m` epochs have
been completed. -/
def ERun.DoneWithin {X : Type*} (r : ERun sys alg paths)
    (G : X → (Fin n → sys.Pos × sys.Light) → Prop) (m : ℕ) : Prop :=
  ∀ T, r.EpochsBetween m 0 T → r.HoldsFrom G T

/-! ## Round executions are ASYNC runs

Round `t` of a round execution occupies the times `3 n t, …, 3 n t + 3 n - 1`: first the active
robots look (slots `0, …, n - 1`), then they compute (slots `n, …, 2 n - 1`), then they arrive
(slots `2 n, …, 3 n - 1`).  Every *Look* of the round sees the configuration of the beginning of
the round, and every *Move* is computed from it, which is the atomic round of
`Common.step`.

The *Compute* of an event run writes the light `paths.write` chooses (11 Nov 2026: the plane's
FCOM `Keep`); the round that matches it is `stepW`, which writes the same light.  When the paths
write the computed light (`Paths.Plain`, the default), `stepW` is `Common.step`
(`stepW_plain`), and every round execution is a round execution with the paths
(`Execution.toW`). -/

/-- The event of slot `k` of a round with the active set `A`. -/
noncomputable def slotEv {Q : Type*} (A : Set (Fin n)) (k : ℕ) : Ev n Q :=
  if h : k < n then (if (⟨k, h⟩ : Fin n) ∈ A then .look ⟨k, h⟩ else .idle)
  else if h : k < 2 * n then
    (if (⟨k - n, by omega⟩ : Fin n) ∈ A then .compute ⟨k - n, by omega⟩ else .idle)
  else if h : k < 3 * n then
    (if (⟨k - 2 * n, by omega⟩ : Fin n) ∈ A then .arrive ⟨k - 2 * n, by omega⟩ else .idle)
  else .idle

/-- The output of the *Compute* of robot `i` in a round from the configuration `c`. -/
noncomputable def outAt (alg : Algorithm sys S) (adv : sys.Adv) (c : Configuration sys S)
    (i : Fin n) : S × sys.Light × sys.Act :=
  alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)

/-- The light that the *Compute* of robot `i` leaves in a round from the configuration `c`:
the light `paths.write` chooses from the snapshot, the robot's light and the computed light. -/
noncomputable def lightAt (alg : Algorithm sys S) (paths : Paths sys) (adv : sys.Adv)
    (c : Configuration sys S) (i : Fin n) : sys.Light :=
  paths.write (sys.look adv (fun j => (c j).1) i) (c i).1.2 (outAt alg adv c i).2.1

/-- **One round with the paths' light**: `Common.step`, except that an active robot leaves the
light `lightAt` (the light `paths.write` chooses). -/
noncomputable def stepW (alg : Algorithm sys S) (paths : Paths sys) (A : Set (Fin n))
    (adv : sys.Adv) (c : Configuration sys S) : Configuration sys S :=
  fun i => if i ∈ A then
    ((sys.move adv (fun j => (c j).1) i (outAt alg adv c i).2.2, lightAt alg paths adv c i),
      (outAt alg adv c i).1)
  else c i

/-- **With paths that write the computed light, the round is `Common.step`.** -/
theorem stepW_plain (hP : paths.Plain) (A : Set (Fin n)) (adv : sys.Adv)
    (c : Configuration sys S) : stepW alg paths A adv c = step sys alg A adv c := by
  funext i
  by_cases hA : i ∈ A <;> simp [stepW, step, hA, lightAt, outAt, hP _ _ _]

/-- A **round execution with the paths' light**: the configurations are produced by `stepW`. -/
structure WExecution (sys : System (Fin n)) {S : Type*} (alg : Algorithm sys S)
    (paths : Paths sys) where
  /-- the configuration at the beginning of round `t` -/
  conf : ℕ → Configuration sys S
  /-- the round schedule -/
  sched : RoundSchedule (Fin n)
  /-- the adversary's choice in each round -/
  adv : ℕ → sys.Adv
  /-- the configurations are produced by `stepW` -/
  step_eq : ∀ t, conf (t + 1) = stepW alg paths (sched t) (adv t) (conf t)

/-- **A round execution is a round execution with paths that write the computed light.** -/
def _root_.MobilityMatters.Common.Execution.toW (e : Execution sys alg) (hP : paths.Plain) :
    WExecution sys alg paths where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := fun t => by rw [e.step_eq t, stepW_plain hP]

/-- **With paths that write the computed light, a round execution with the paths' light is a
round execution** of `Common/Round.lean`. -/
def WExecution.toExec (e : WExecution sys alg paths) (hP : paths.Plain) : Execution sys alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := fun t => by rw [e.step_eq t, stepW_plain hP]

/-- The ASYNC run of a round execution with the paths' light. -/
noncomputable def WExecution.run (e : WExecution sys alg paths) : ERun sys alg paths where
  c₀ := e.conf 0
  ev := fun m => slotEv (e.sched (m / (3 * n))) (m % (3 * n))
  adv := fun m => e.adv (m / (3 * n))

/-- The ASYNC run of a round execution. -/
noncomputable def roundRun (e : Execution sys alg) (paths : Paths sys) : ERun sys alg paths where
  c₀ := e.conf 0
  ev := fun m => slotEv (e.sched (m / (3 * n))) (m % (3 * n))
  adv := fun m => e.adv (m / (3 * n))

/-- The ASYNC run of a round execution is the run of the round execution with the paths. -/
theorem roundRun_eq_run (e : Execution sys alg) (hP : paths.Plain) :
    roundRun e paths = (e.toW hP).run := rfl

theorem div_slot (hn : 0 < n) (t k : ℕ) (hk : k < 3 * n) : (3 * n * t + k) / (3 * n) = t := by
  have h3 : 0 < 3 * n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ h3, Nat.div_eq_of_lt hk, Nat.zero_add]

theorem mod_slot (_hn : 0 < n) (t k : ℕ) (hk : k < 3 * n) : (3 * n * t + k) % (3 * n) = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem WExecution.run_ev (e : WExecution sys alg paths) (hn : 0 < n) (t k : ℕ)
    (hk : k < 3 * n) : e.run.ev (3 * n * t + k) = slotEv (e.sched t) k := by
  simp only [WExecution.run, div_slot hn t k hk, mod_slot hn t k hk]

theorem WExecution.run_adv (e : WExecution sys alg paths) (hn : 0 < n) (t k : ℕ)
    (hk : k < 3 * n) : e.run.adv (3 * n * t + k) = e.adv t := by
  simp only [WExecution.run, div_slot hn t k hk]

theorem roundRun_ev (e : Execution sys alg) (hn : 0 < n) (t k : ℕ) (hk : k < 3 * n) :
    (roundRun e paths).ev (3 * n * t + k) = slotEv (e.sched t) k := by
  simp only [roundRun, div_slot hn t k hk, mod_slot hn t k hk]

theorem roundRun_adv (e : Execution sys alg) (hn : 0 < n) (t k : ℕ) (hk : k < 3 * n) :
    (roundRun e paths).adv (3 * n * t + k) = e.adv t := by
  simp only [roundRun, div_slot hn t k hk]

/-- The state after the first `r` look slots of a round. -/
noncomputable def lookState (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S)
    (r : ℕ) : EState sys S :=
  ⟨c, fun i => if i.val < r ∧ i ∈ A then .looked adv (fun j => (c j).1) else .idle⟩

/-- The state after the look slots and the first `r` compute slots of a round. -/
noncomputable def computeState (alg : Algorithm sys S) (paths : Paths sys) (A : Set (Fin n))
    (adv : sys.Adv) (c : Configuration sys S) (r : ℕ) : EState sys S :=
  ⟨fun i => if i.val < r ∧ i ∈ A then
      (((c i).1.1, lightAt alg paths adv c i), (outAt alg adv c i).1) else c i,
   fun i => if i ∈ A then
      (if i.val < r then .moving (sys.move adv (fun j => (c j).1) i (outAt alg adv c i).2.2)
       else .looked adv (fun j => (c j).1))
    else .idle⟩

/-- The state after the look and compute slots and the first `r` arrive slots of a round. -/
noncomputable def arriveState (alg : Algorithm sys S) (paths : Paths sys) (A : Set (Fin n))
    (adv : sys.Adv) (c : Configuration sys S) (r : ℕ) : EState sys S :=
  ⟨fun i => if i ∈ A then
      (if i.val < r then
        ((sys.move adv (fun j => (c j).1) i (outAt alg adv c i).2.2, lightAt alg paths adv c i),
          (outAt alg adv c i).1)
       else (((c i).1.1, lightAt alg paths adv c i), (outAt alg adv c i).1))
    else c i,
   fun i => if i ∈ A ∧ ¬ i.val < r then
      .moving (sys.move adv (fun j => (c j).1) i (outAt alg adv c i).2.2) else .idle⟩

theorem lookState_zero (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) :
    lookState A adv c 0 = ⟨c, fun _ => .idle⟩ := by
  simp [lookState]

theorem run_lookState (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) (r : ℕ)
    (hr : r < n) :
    (lookState A adv c r).run alg paths adv (slotEv A r) = lookState A adv c (r + 1) := by
  by_cases hA : (⟨r, hr⟩ : Fin n) ∈ A
  · have hev : (slotEv A r : Ev n sys.Pos) = .look ⟨r, hr⟩ := by
      simp [slotEv, hr, hA]
    rw [hev]
    have hph : (lookState A adv c r).phase ⟨r, hr⟩ = .idle := by
      simp [lookState]
    simp only [EState.run, hph]
    refine EState.ext' rfl ?_
    simp only [lookState]
    funext i
    by_cases hi : i = ⟨r, hr⟩
    · subst hi; simp [hA]; rfl
    · rw [Function.update_of_ne hi]
      have hv : i.val ≠ r := fun h => hi (Fin.ext h)
      by_cases hlt : i.val < r
      · simp [hlt, show i.val < r + 1 by omega]
      · simp [hlt, show ¬ i.val < r + 1 by omega]
  · have hev : (slotEv A r : Ev n sys.Pos) = .idle := by
      simp [slotEv, hr, hA]
    rw [hev]
    simp only [EState.run]
    refine EState.ext' rfl ?_
    simp only [lookState]
    funext i
    by_cases hi : i = ⟨r, hr⟩
    · subst hi; simp [hA]
    · have hv : i.val ≠ r := fun h => hi (Fin.ext h)
      by_cases hlt : i.val < r
      · simp [hlt, show i.val < r + 1 by omega]
      · simp [hlt, show ¬ i.val < r + 1 by omega]

theorem lookState_n_eq (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) :
    lookState A adv c n = computeState alg paths A adv c 0 := by
  apply EState.ext'
  · funext i; simp [lookState, computeState]
  · funext i
    by_cases hA : i ∈ A <;> simp [lookState, computeState, hA]

theorem run_computeState (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) (r : ℕ)
    (hr : r < n) :
    (computeState alg paths A adv c r).run alg paths adv (slotEv A (n + r)) =
      computeState alg paths A adv c (r + 1) := by
  have h1 : ¬ n + r < n := by omega
  have h2 : n + r < 2 * n := by omega
  have hk : (⟨n + r - n, by omega⟩ : Fin n) = ⟨r, hr⟩ := Fin.ext (by simp)
  by_cases hA : (⟨r, hr⟩ : Fin n) ∈ A
  · have hev : (slotEv A (n + r) : Ev n sys.Pos) = .compute ⟨r, hr⟩ := by
      simp only [slotEv, h1, h2, dite_false, dite_true, hk, hA, ite_true]
    rw [hev]
    have hph : (computeState alg paths A adv c r).phase ⟨r, hr⟩ =
        .looked adv (fun j => (c j).1) := by
      simp [computeState, hA]
    have hc : (computeState alg paths A adv c r).conf ⟨r, hr⟩ = c ⟨r, hr⟩ := by
      simp [computeState]
    simp only [EState.run, hph, hc]
    apply EState.ext' <;> simp only [computeState]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA, outAt, lightAt]
      · rw [Function.update_of_ne hi]
        have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA, outAt]
      · rw [Function.update_of_ne hi]
        have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
  · have hev : (slotEv A (n + r) : Ev n sys.Pos) = .idle := by
      simp only [slotEv, h1, h2, dite_false, dite_true, hk, hA, ite_false]
    rw [hev]
    simp only [EState.run]
    apply EState.ext' <;> simp only [computeState]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA]
      · have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA]
      · have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]

theorem computeState_n_eq (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) :
    computeState alg paths A adv c n = arriveState alg paths A adv c 0 := by
  apply EState.ext' <;> simp only [computeState, arriveState]
  · funext i
    by_cases hA : i ∈ A <;> simp [hA, i.isLt]
  · funext i
    by_cases hA : i ∈ A <;> simp [hA, i.isLt]

theorem run_arriveState (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) (r : ℕ)
    (hr : r < n) :
    (arriveState alg paths A adv c r).run alg paths adv (slotEv A (2 * n + r)) =
      arriveState alg paths A adv c (r + 1) := by
  have h1 : ¬ 2 * n + r < n := by omega
  have h2 : ¬ 2 * n + r < 2 * n := by omega
  have h3 : 2 * n + r < 3 * n := by omega
  have hk : (⟨2 * n + r - 2 * n, by omega⟩ : Fin n) = ⟨r, hr⟩ := Fin.ext (by simp)
  by_cases hA : (⟨r, hr⟩ : Fin n) ∈ A
  · have hev : (slotEv A (2 * n + r) : Ev n sys.Pos) = .arrive ⟨r, hr⟩ := by
      simp only [slotEv, h1, h2, h3, dite_false, dite_true, hk, hA, ite_true]
    rw [hev]
    have hph : (arriveState alg paths A adv c r).phase ⟨r, hr⟩ =
        .moving (sys.move adv (fun j => (c j).1) ⟨r, hr⟩ (outAt alg adv c ⟨r, hr⟩).2.2) := by
      simp [arriveState, hA]
    simp only [EState.run, hph]
    apply EState.ext' <;> simp only [arriveState]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA]
      · rw [Function.update_of_ne hi]
        have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
  · have hev : (slotEv A (2 * n + r) : Ev n sys.Pos) = .idle := by
      simp only [slotEv, h1, h2, h3, dite_false, dite_true, hk, hA, ite_false]
    rw [hev]
    simp only [EState.run]
    apply EState.ext' <;> simp only [arriveState]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA]
      · have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]
    · funext i
      by_cases hi : i = ⟨r, hr⟩
      · subst hi; simp [hA]
      · have hv : i.val ≠ r := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < r
        · simp [hlt, show i.val < r + 1 by omega]
        · simp [hlt, show ¬ i.val < r + 1 by omega]

theorem arriveState_n_eq (A : Set (Fin n)) (adv : sys.Adv) (c : Configuration sys S) :
    arriveState alg paths A adv c n = ⟨stepW alg paths A adv c, fun _ => .idle⟩ := by
  apply EState.ext' <;> simp only [arriveState]
  · funext i
    by_cases hA : i ∈ A <;> simp [hA, i.isLt, stepW]
  · funext i; simp [i.isLt]

/-- **The bridge, inside a round.**  At the slot `k` of round `t` the event run of a round
execution is in the state the three phase lemmas describe. -/
theorem WExecution.run_state_slot (e : WExecution sys alg paths) (hn : 0 < n) (t : ℕ)
    (h0 : e.run.state (3 * n * t) = ⟨e.conf t, fun _ => .idle⟩) :
    (∀ r ≤ n, e.run.state (3 * n * t + r) =
      lookState (e.sched t) (e.adv t) (e.conf t) r) ∧
    (∀ r ≤ n, e.run.state (3 * n * t + (n + r)) =
      computeState alg paths (e.sched t) (e.adv t) (e.conf t) r) ∧
    (∀ r ≤ n, e.run.state (3 * n * t + (2 * n + r)) =
      arriveState alg paths (e.sched t) (e.adv t) (e.conf t) r) := by
  have hL : ∀ r ≤ n, e.run.state (3 * n * t + r) =
      lookState (e.sched t) (e.adv t) (e.conf t) r := by
    intro r hr
    induction r with
    | zero => rw [Nat.add_zero, h0, lookState_zero]
    | succ r ih =>
      have hr' : r < n := by omega
      rw [show 3 * n * t + (r + 1) = (3 * n * t + r) + 1 by ring]
      simp only [ERun.state]
      rw [ih (by omega), e.run_ev hn t r (by omega), e.run_adv hn t r (by omega)]
      exact run_lookState _ _ _ r hr'
  have hC : ∀ r ≤ n, e.run.state (3 * n * t + (n + r)) =
      computeState alg paths (e.sched t) (e.adv t) (e.conf t) r := by
    intro r hr
    induction r with
    | zero => rw [Nat.add_zero, hL n le_rfl, lookState_n_eq]
    | succ r ih =>
      have hr' : r < n := by omega
      rw [show 3 * n * t + (n + (r + 1)) = (3 * n * t + (n + r)) + 1 by ring]
      simp only [ERun.state]
      rw [ih (by omega), e.run_ev hn t (n + r) (by omega), e.run_adv hn t (n + r) (by omega)]
      exact run_computeState _ _ _ r hr'
  have hM : ∀ r ≤ n, e.run.state (3 * n * t + (2 * n + r)) =
      arriveState alg paths (e.sched t) (e.adv t) (e.conf t) r := by
    intro r hr
    induction r with
    | zero =>
      rw [Nat.add_zero, show 2 * n = n + n by ring, hC n le_rfl, computeState_n_eq]
    | succ r ih =>
      have hr' : r < n := by omega
      rw [show 3 * n * t + (2 * n + (r + 1)) = (3 * n * t + (2 * n + r)) + 1 by ring]
      simp only [ERun.state]
      rw [ih (by omega), e.run_ev hn t (2 * n + r) (by omega),
        e.run_adv hn t (2 * n + r) (by omega)]
      exact run_arriveState _ _ _ r hr'
  exact ⟨hL, hC, hM⟩

/-- **Every round execution with the paths' light is an ASYNC run**: at the time `3 n t` its
event run has the configuration of round `t`, and every robot waits. -/
theorem WExecution.run_state (e : WExecution sys alg paths) (hn : 0 < n) (t : ℕ) :
    e.run.state (3 * n * t) = ⟨e.conf t, fun _ => .idle⟩ := by
  induction t with
  | zero => simp [ERun.state, WExecution.run]
  | succ t ih =>
    have h := (e.run_state_slot hn t ih).2.2 n le_rfl
    rw [arriveState_n_eq, ← e.step_eq t] at h
    rw [show 3 * n * (t + 1) = 3 * n * t + (2 * n + n) by ring, h]

/-- The positions of the event run at the time `3 n t` are the positions of round `t`. -/
theorem WExecution.run_seen (e : WExecution sys alg paths) (hn : 0 < n) (t : ℕ) :
    (e.run.state (3 * n * t)).seen = fun i => (e.conf t i).1 := by
  rw [e.run_state hn t]; rfl

/-- A robot active in round `t` looks at the slot `i` of the round. -/
theorem WExecution.run_looks (e : WExecution sys alg paths) (hn : 0 < n) (t : ℕ) (i : Fin n)
    (hi : i ∈ e.sched t) : e.run.Looks (3 * n * t + i.val) i := by
  have hst := (e.run_state_slot hn t (e.run_state hn t)).1 i.val (le_of_lt i.isLt)
  refine ⟨?_, ?_⟩
  · rw [e.run_ev hn t i.val (by omega)]
    simp [slotEv, i.isLt, hi]
  · rw [hst]; simp [lookState]

/-- A robot active in round `t` completes its cycle at the slot `2 n + i` of the round. -/
theorem WExecution.run_completes (e : WExecution sys alg paths) (hn : 0 < n) (t : ℕ)
    (i : Fin n) (hi : i ∈ e.sched t) : e.run.Completes (3 * n * t + (2 * n + i.val)) i := by
  have hst := (e.run_state_slot hn t (e.run_state hn t)).2.2 i.val (le_of_lt i.isLt)
  refine ⟨?_, ?_⟩
  · rw [e.run_ev hn t (2 * n + i.val) (by omega)]
    have h1 : ¬ 2 * n + i.val < n := by omega
    have h2 : ¬ 2 * n + i.val < 2 * n := by omega
    have h3 : 2 * n + i.val < 3 * n := by omega
    have hk : (⟨2 * n + i.val - 2 * n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
    simp only [slotEv, h1, h2, h3, dite_false, dite_true, hk, hi, ite_true]
  · rw [hst]; simp [arriveState, hi]

/-- **A fair round schedule gives a fair ASYNC run.** -/
theorem WExecution.run_fair (e : WExecution sys alg paths) (hn : 0 < n)
    (hfair : e.sched.Fair) : e.run.Fair := by
  intro i T
  obtain ⟨t, ht, hi⟩ := hfair i T
  refine ⟨3 * n * t + (2 * n + i.val), ?_, e.run_completes hn t i hi⟩
  have : t ≤ 3 * n * t := by nlinarith
  omega

/-- The event run of a round execution with the paths' light uses the adversary's choices of
the rounds only. -/
theorem WExecution.run_adv_ok (e : WExecution sys alg paths) {Ok : sys.Adv → Prop}
    (h : ∀ t, Ok (e.adv t)) : ∀ m, Ok (e.run.adv m) :=
  fun m => h (m / (3 * n))

/-! ### The round executions of `Common/Round.lean` (paths that write the computed light) -/

/-- **Every round execution is an ASYNC run**: at the time `3 n t` the event run of a round
execution has the configuration of round `t`, and every robot waits. -/
theorem roundRun_state (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) (t : ℕ) :
    (roundRun e paths).state (3 * n * t) = ⟨e.conf t, fun _ => .idle⟩ :=
  (e.toW hP).run_state hn t

/-- The positions of the event run of a round execution at the time `3 n t` are the positions
of round `t`. -/
theorem roundRun_seen (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) (t : ℕ) :
    ((roundRun e paths).state (3 * n * t)).seen = fun i => (e.conf t i).1 :=
  (e.toW hP).run_seen hn t

/-- In the event run of a round execution, a robot active in round `t` looks at the slot `i` of
the round. -/
theorem roundRun_looks (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) (t : ℕ)
    (i : Fin n) (hi : i ∈ e.sched t) : (roundRun e paths).Looks (3 * n * t + i.val) i :=
  (e.toW hP).run_looks hn t i hi

/-- In the event run of a round execution, a robot active in round `t` completes its cycle at
the slot `2 n + i` of the round. -/
theorem roundRun_completes (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) (t : ℕ)
    (i : Fin n) (hi : i ∈ e.sched t) :
    (roundRun e paths).Completes (3 * n * t + (2 * n + i.val)) i :=
  (e.toW hP).run_completes hn t i hi

/-- **A fair round schedule gives a fair ASYNC run.** -/
theorem roundRun_fair (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n)
    (hfair : e.sched.Fair) : (roundRun e paths).Fair :=
  (e.toW hP).run_fair hn hfair

/-! ## Goals and time transfer -/

/-- The goal of a round execution **holds from round `T`**. -/
def RoundHoldsFrom {X : Type*} (e : Execution sys alg)
    (G : X → (Fin n → sys.Pos × sys.Light) → Prop) (T : ℕ) : Prop :=
  ∃ x, ∀ t ≥ T, G x (fun i => (e.conf t i).1)

/-- The goal of a round execution with the paths' light **holds from round `T`**. -/
def WExecution.HoldsFrom {X : Type*} (e : WExecution sys alg paths)
    (G : X → (Fin n → sys.Pos × sys.Light) → Prop) (T : ℕ) : Prop :=
  ∃ x, ∀ t ≥ T, G x (fun i => (e.conf t i).1)

/-- **A goal that holds from an event time holds from the matching round.** -/
theorem WExecution.run_holdsFrom {X : Type*} (e : WExecution sys alg paths) (hn : 0 < n)
    {G : X → (Fin n → sys.Pos × sys.Light) → Prop} {A T : ℕ} (hAT : A ≤ 3 * n * T)
    (h : e.run.HoldsFrom G A) : e.HoldsFrom G T := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun t ht => ?_⟩
  have := hx (3 * n * t) (le_trans hAT (Nat.mul_le_mul_left _ ht))
  rwa [e.run_seen hn t] at this

/-- **A goal that holds from an event time holds from the matching round.** -/
theorem roundRun_holdsFrom {X : Type*} (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n)
    {G : X → (Fin n → sys.Pos × sys.Light) → Prop} {A T : ℕ} (hAT : A ≤ 3 * n * T)
    (h : (roundRun e paths).HoldsFrom G A) : RoundHoldsFrom e G T :=
  (e.toW hP).run_holdsFrom hn hAT h

/-- **ASYNC solvability implies solvability on the rounds; an impossibility on the rounds is an
ASYNC impossibility.**  If every fair event run from `c₀` meets the goal, so does every round
execution from `c₀` with a fair schedule. -/
theorem round_solves_of_event {X : Type*} (hP : paths.Plain) (hn : 0 < n)
    {G : X → (Fin n → sys.Pos × sys.Light) → Prop} {c₀ : Configuration sys S}
    (h : ∀ r : ERun sys alg paths, r.c₀ = c₀ → r.Fair → ∃ T, r.HoldsFrom G T)
    (e : Execution sys alg) (h0 : e.conf 0 = c₀) (hfair : e.sched.Fair) :
    ∃ T, RoundHoldsFrom e G T := by
  obtain ⟨A, hA⟩ := h (roundRun e paths) h0 (roundRun_fair e hP hn hfair)
  refine ⟨A, roundRun_holdsFrom e hP hn ?_ hA⟩
  have : A ≤ 3 * n * A := by nlinarith
  exact this

/-- The contrapositive: **a round execution that never meets the goal is an ASYNC run that
never meets it**, so impossibilities proved on round runs remain ASYNC impossibilities. -/
theorem not_solves_of_round {X : Type*} (hP : paths.Plain) (hn : 0 < n)
    {G : X → (Fin n → sys.Pos × sys.Light) → Prop} (e : Execution sys alg)
    (hfair : e.sched.Fair) (hbad : ¬ ∃ T, RoundHoldsFrom e G T) :
    ∃ r : ERun sys alg paths, r.c₀ = e.conf 0 ∧ r.Fair ∧ ¬ ∃ T, r.HoldsFrom G T := by
  refine ⟨roundRun e paths, rfl, roundRun_fair e hP hn hfair, fun ⟨A, hA⟩ => hbad ?_⟩
  have : A ≤ 3 * n * A := by nlinarith
  exact ⟨A, roundRun_holdsFrom e hP hn this hA⟩

/-- The event run of a round execution uses the adversary's choices of the rounds only: a
constraint on the choices (the frames an axis allows, ...) that the round execution meets is met
by its event run. -/
theorem roundRun_adv_ok (e : Execution sys alg) {Ok : sys.Adv → Prop} (h : ∀ t, Ok (e.adv t)) :
    ∀ m, Ok ((roundRun e paths).adv m) :=
  fun m => h (m / (3 * n))

/-- **ASYNC solvability implies round solvability, under a constraint on the adversary.**  If
every fair event run from `c₀` whose adversary's choices satisfy `Ok` meets the goal, then so
does every round execution from `c₀` with a fair schedule whose choices satisfy `Ok`. -/
theorem round_solves_of_event_ok {X : Type*} (hP : paths.Plain) (hn : 0 < n)
    {Ok : sys.Adv → Prop}
    {G : X → (Fin n → sys.Pos × sys.Light) → Prop} {c₀ : Configuration sys S}
    (h : ∀ r : ERun sys alg paths, r.c₀ = c₀ → r.Fair → (∀ m, Ok (r.adv m)) →
      ∃ T, r.HoldsFrom G T)
    (e : Execution sys alg) (h0 : e.conf 0 = c₀) (hfair : e.sched.Fair)
    (hok : ∀ t, Ok (e.adv t)) : ∃ T, RoundHoldsFrom e G T := by
  obtain ⟨A, hA⟩ := h (roundRun e paths) h0 (roundRun_fair e hP hn hfair)
    (roundRun_adv_ok e hok)
  have : A ≤ 3 * n * A := by nlinarith
  exact ⟨A, roundRun_holdsFrom e hP hn this hA⟩

/-! ## The robot of an event, crashes, and epochs of the correct robots -/

/-- The robot an event belongs to (`none` for `idle`). -/
def Ev.robot {Q : Type*} : Ev n Q → Option (Fin n)
  | .idle => none
  | .look i => some i
  | .compute i => some i
  | .progress i _ => some i
  | .arrive i => some i

/-- An epoch counted on a set `C` of robots: within the times `s, …, u - 1` every robot of `C`
looks and then completes a cycle. -/
def ERun.EpochOn (r : ERun sys alg paths) (C : Set (Fin n)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i ∈ C, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- The times `s, …, t - 1` contain `m` consecutive epochs of the robots of `C`. -/
def ERun.EpochsOn (r : ERun sys alg paths) (C : Set (Fin n)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.EpochOn C s u ∧ r.EpochsOn C m u t

/-- `m + 1` consecutive epochs contain `m`. -/
theorem ERun.EpochsOn.pred {r : ERun sys alg paths} {C : Set (Fin n)} :
    ∀ {m s t : ℕ}, r.EpochsOn C (m + 1) s t → r.EpochsOn C m s t
  | 0, _, _, ⟨_, hu, hut⟩ => hu.1.trans hut
  | _ + 1, _, _, ⟨u, hu, hrest⟩ => ⟨u, hu, ERun.EpochsOn.pred hrest⟩

/-- Fewer epochs are contained in the same times. -/
theorem ERun.EpochsOn.mono {r : ERun sys alg paths} {C : Set (Fin n)} {m m' s t : ℕ}
    (hm : m ≤ m') (h : r.EpochsOn C m' s t) : r.EpochsOn C m s t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- On all the robots, the epochs are those of `ERun.Epoch`. -/
theorem ERun.epochOn_univ (r : ERun sys alg paths) (s u : ℕ) :
    r.EpochOn Set.univ s u ↔ r.Epoch s u := by
  simp [ERun.EpochOn, ERun.Epoch]

/-! ## Programs that never move -/

/-- The invariant of a program that never moves: every robot is at `P`, and every snapshot and
every target records `P`. -/
def StayInv (s : EState sys S) (P : Fin n → sys.Pos) : Prop :=
  ∀ i, (s.conf i).1.1 = P i ∧ (∀ a cf, s.phase i = .looked a cf → (cf i).1 = P i) ∧
    (∀ y, s.phase i = .moving y → y = P i)

theorem stayInv_run (s : EState sys S) (adv : sys.Adv) (ev : Ev n sys.Pos) (P : Fin n → sys.Pos)
    (hstay : ∀ a cf i st, sys.move a cf i (alg.compute st (sys.look a cf i)).2.2 = (cf i).1)
    (hpath : ∀ x z, paths.on x x z → z = x) (h : StayInv s P) :
    StayInv (s.run alg paths adv ev) P := by
  intro i
  obtain ⟨hp, hl, hm⟩ := h i
  rcases ev with _ | j | j | ⟨j, q⟩ | j
  · exact ⟨hp, hl, hm⟩
  · simp only [EState.run]
    split
    · next hph =>
      dsimp only
      refine ⟨hp, fun a cf h' => ?_, fun y h' => ?_⟩
      · by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Phase.looked.injEq] at h'
          obtain ⟨-, rfl⟩ := h'
          exact hp
        · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
      · by_cases hij : i = j
        · subst hij; simp at h'
        · rw [Function.update_of_ne hij] at h'; exact hm y h'
    · exact ⟨hp, hl, hm⟩
  · simp only [EState.run]
    split
    · next a cf hph =>
      dsimp only
      have hcf := (h j).2.1 a cf hph
      have h1 := Function.update_apply s.conf j
        (((s.conf j).1.1, paths.write (sys.look a cf j) (s.conf j).1.2
            (alg.compute (s.conf j).2 (sys.look a cf j)).2.1),
          (alg.compute (s.conf j).2 (sys.look a cf j)).1) i
      by_cases hij : i = j
      · subst hij
        refine ⟨?_, fun a' cf' h' => by simp at h', fun y h' => ?_⟩
        · rw [h1, if_pos rfl]; exact hp
        · simp only [Function.update_self, Phase.moving.injEq] at h'
          rw [← h', hstay, hcf]
      · refine ⟨by rw [h1, if_neg hij]; exact hp, fun a' cf' h' => ?_, fun y h' => ?_⟩
        · rw [Function.update_of_ne hij] at h'; exact hl a' cf' h'
        · rw [Function.update_of_ne hij] at h'; exact hm y h'
    · exact ⟨hp, hl, hm⟩
  · simp only [EState.run]
    split
    · next y hph =>
      split
      · next hon =>
        dsimp only
        have h1 := Function.update_apply s.conf j ((q, (s.conf j).1.2), (s.conf j).2) i
        by_cases hij : i = j
        · subst hij
          have hy := hm y hph
          rw [hy, hp] at hon
          exact ⟨by rw [h1, if_pos rfl]; exact hpath _ _ hon, hl, hm⟩
        · exact ⟨by rw [h1, if_neg hij]; exact hp, hl, hm⟩
      · exact ⟨hp, hl, hm⟩
    · exact ⟨hp, hl, hm⟩
  · simp only [EState.run]
    split
    · next y hph =>
      dsimp only
      have h1 := Function.update_apply s.conf j ((y, (s.conf j).1.2), (s.conf j).2) i
      by_cases hij : i = j
      · subst hij
        exact ⟨by rw [h1, if_pos rfl]; exact hm y hph, fun a cf h' => by simp at h',
          fun y' h' => by simp at h'⟩
      · refine ⟨by rw [h1, if_neg hij]; exact hp, fun a cf h' => ?_, fun y' h' => ?_⟩
        · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
        · rw [Function.update_of_ne hij] at h'; exact hm y' h'
    · exact ⟨hp, hl, hm⟩

/-- **A program whose target is always its own position never moves** in an event run: if the
*Move* of every snapshot ends at the robot's own position in the snapshot, and a path from a
point to itself stays at it, then every robot stays at its starting position for ever. -/
theorem ERun.pos_const (r : ERun sys alg paths)
    (hstay : ∀ a cf i st, sys.move a cf i (alg.compute st (sys.look a cf i)).2.2 = (cf i).1)
    (hpath : ∀ x z, paths.on x x z → z = x) :
    ∀ t, StayInv (r.state t) (fun i => ((r.state 0).conf i).1.1) := by
  intro t
  induction t with
  | zero => intro i; exact ⟨rfl, fun a cf h => by simp [ERun.state] at h,
      fun y h => by simp [ERun.state] at h⟩
  | succ t ih => exact stayInv_run _ _ _ _ hstay hpath ih

/-! ## One event, read on one robot -/

/-- **How one event changes a robot's position**: it stays, or the robot is moving towards a
target `y` and its new position lies on its path towards `y` or is `y`. -/
theorem EState.pos_run (s : EState sys S) (adv : sys.Adv) (ev : Ev n sys.Pos) (j : Fin n) :
    ((s.run alg paths adv ev).conf j).1.1 = (s.conf j).1.1 ∨
      ∃ y, s.phase j = .moving y ∧ (paths.on (s.conf j).1.1 y ((s.run alg paths adv ev).conf j).1.1
        ∨ ((s.run alg paths adv ev).conf j).1.1 = y) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · simp only [EState.run]
    split <;> exact Or.inl rfl
  · simp only [EState.run]
    split
    · next a cf hph =>
      left
      dsimp only
      have h1 := Function.update_apply s.conf i
        (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
          (alg.compute (s.conf i).2 (sys.look a cf i)).1) j
      rw [h1]
      split_ifs with hji
      · subst hji; rfl
      · rfl
    · exact Or.inl rfl
  · simp only [EState.run]
    split
    · next y hph =>
      split
      · next hon =>
        dsimp only
        have h1 := Function.update_apply s.conf i ((q, (s.conf i).1.2), (s.conf i).2) j
        by_cases hji : j = i
        · subst hji
          right
          refine ⟨y, hph, Or.inl ?_⟩
          rw [h1, if_pos rfl]
          exact hon
        · left
          rw [h1, if_neg hji]
      · exact Or.inl rfl
    · exact Or.inl rfl
  · simp only [EState.run]
    split
    · next y hph =>
      dsimp only
      have h1 := Function.update_apply s.conf i ((y, (s.conf i).1.2), (s.conf i).2) j
      by_cases hji : j = i
      · subst hji
        right
        refine ⟨y, hph, Or.inr ?_⟩
        rw [h1, if_pos rfl]
      · left
        rw [h1, if_neg hji]
    · exact Or.inl rfl

/-- **How one event changes a robot's phase**: it is unchanged, or the robot becomes idle, or
it takes the snapshot of the current configuration with the current choice of the adversary,
or it turns a snapshot it held into the target that the algorithm computes from it. -/
theorem EState.phase_run (s : EState sys S) (adv : sys.Adv) (ev : Ev n sys.Pos) (j : Fin n) :
    (s.run alg paths adv ev).phase j = s.phase j ∨ (s.run alg paths adv ev).phase j = .idle ∨
      (s.run alg paths adv ev).phase j = .looked adv s.seen ∨
      ∃ a cf, s.phase j = .looked a cf ∧ (s.run alg paths adv ev).phase j =
        .moving (sys.move a cf j (alg.compute (s.conf j).2 (sys.look a cf j)).2.2) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · simp only [EState.run]
    split
    · dsimp only
      by_cases hji : j = i
      · subst hji
        right; right; left
        exact Function.update_self _ _ _
      · left
        exact Function.update_of_ne hji _ _
    · exact Or.inl rfl
  · simp only [EState.run]
    split
    · next a cf hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        right; right; right
        exact ⟨a, cf, hph, Function.update_self _ _ _⟩
      · left
        exact Function.update_of_ne hji _ _
    · exact Or.inl rfl
  · simp only [EState.run]
    split
    · split <;> exact Or.inl rfl
    · exact Or.inl rfl
  · simp only [EState.run]
    split
    · dsimp only
      by_cases hji : j = i
      · subst hji
        right; left
        exact Function.update_self _ _ _
      · left
        exact Function.update_of_ne hji _ _
    · exact Or.inl rfl

/-- **The end of a *Move* puts the robot at its target.** -/
theorem EState.pos_arrive (s : EState sys S) (adv : sys.Adv) (j : Fin n) {y : sys.Pos}
    (h : s.phase j = .moving y) :
    ((s.run alg paths adv (.arrive j)).conf j).1.1 = y := by
  simp only [EState.run, h]
  have h1 := Function.update_apply s.conf j ((y, (s.conf j).1.2), (s.conf j).2) j
  rw [h1, if_pos rfl]

end MobilityMatters.Assemble.PlaneEvents
