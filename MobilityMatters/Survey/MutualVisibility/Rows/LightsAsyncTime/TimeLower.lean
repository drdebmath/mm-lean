module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncTime

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: every solver needs at least one epoch on some admitted instance

Stub of hub task #921 (split), proved in hub task #1703.

| Source | Lean name | Status |
|---|---|---|
| [Sharma2021Constant] lower bound Ω(1) epochs (trivial, survey row `lb_Sharma2021Constant_1`) | `obligation_lb_Sharma2021Constant_lights_async_time_1_discharged` | PROVED |
| (helper) an admitted event run of every program of `model_lights_async_time`, halting honoured | `plane_admitted` | PROVED |

**The argument.**  Three robots start on a line at `0`, `v`, `2 v` (`v = (1, 0)`): an injective
start, admitted for every program (team any).  For every program there is an **admitted event run**
from this start (`rrRun`): the robots take turns, robot `(t / 3) mod n` looks at `t ≡ 0`, computes
at `t ≡ 1` and arrives at `t ≡ 2 (mod 3)`; once a robot's *Compute* halts (`PlaneAxes.terminate`,
the program's `halt`), all its later turns are idle.  The run starts at the instance, its frames
are the global frame (scale `1`), nobody crashes, every robot that never terminates completes
infinitely many cycles, and a terminated robot has no later event, so it meets
`Parts.eventAdmitted`.  If the time of the program on this instance were `0` and bounded, the
bound `0` would hold (`leastBound`), and `0` epochs are contained in the times `0 … 0`
(`EpochsOn … 0 0 0`), so the goal would hold from time `0` on this run; but at time `0` the middle
robot lies on the open segment between the two others, so they do not see each other.  Hence some
admitted instance has unbounded time or time `≥ 1`.  The bound is the trivial one of the survey;
no source argument beyond this is needed.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.TimeLower

open MobilityMatters.Formalization

/-! ## A round-robin event run that honours termination (any system) -/

/-- The robot whose turn it is at event time `t`: turns of three events, robots in cyclic order. -/
def turn {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n := ⟨(t / 3) % n, Nat.mod_lt _ hn⟩

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The event at time `t`, given the halted flags `f`: idle for a halted robot, else the
*Look*, *Compute* or *Arrive* of the robot whose turn it is. -/
def rrEv {n : ℕ} (hn : 0 < n) {Q : Type*} (f : Fin n → Bool) (t : ℕ) : Ev n Q :=
  if f (turn hn t) = true then .idle
  else if t % 3 = 0 then .look (turn hn t)
  else if t % 3 = 1 then .compute (turn hn t)
  else .arrive (turn hn t)

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The *Compute* of robot `i` in the state `s` halts (by the test `stop` on its snapshot). -/
def haltNow {n : ℕ} {sys : System (Fin n)} {S : Type*}
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (s : EState sys S) (i : Fin n) : Bool :=
  match s.phase i with
  | .looked a cf => stop a cf i
  | _ => false

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The states of the round-robin run, with the halted flags. -/
noncomputable def rrSim {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) : ℕ → EState sys S × (Fin n → Bool)
  | 0 => (⟨c₀, fun _ => .idle⟩, fun _ => false)
  | t + 1 =>
    ((rrSim hn alg paths stop c₀ a t).1.run alg paths a
        (rrEv hn (rrSim hn alg paths stop c₀ a t).2 t),
      fun j => (rrSim hn alg paths stop c₀ a t).2 j ||
        decide (j = turn hn t ∧ t % 3 = 1 ∧
          haltNow stop (rrSim hn alg paths stop c₀ a t).1 j = true))

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The round-robin event run. -/
noncomputable def rrRun {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) : ERun sys alg paths where
  c₀ := c₀
  ev t := rrEv hn (rrSim hn alg paths stop c₀ a t).2 t
  adv _ := a

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- For every `t`, the state of the round-robin run `rrRun hn alg paths stop c₀ a` at `t` is the state component of the iterative simulation `rrSim hn alg paths stop c₀ a t`. The hypothesis `hn : 0 < n` and the arguments `alg`, `paths`, `stop`, `c₀` and `a` are those of both runs. -/
theorem rrRun_state {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) :
    ∀ t, (rrRun hn alg paths stop c₀ a).state t = (rrSim hn alg paths stop c₀ a t).1
  | 0 => rfl
  | t + 1 => by
    show ((rrRun hn alg paths stop c₀ a).state t).run alg paths a
      (rrEv hn (rrSim hn alg paths stop c₀ a t).2 t) = _
    rw [rrRun_state hn alg paths stop c₀ a t]
    rfl

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The phase of robot `i` in the state of `rrRun hn alg paths stop c₀ a` at time `t` is the phase of `i` in the state component of `rrSim hn alg paths stop c₀ a t`. The hypothesis `hn : 0 < n` and the arguments `alg`, `paths`, `stop`, `c₀` and `a` are those of both runs. -/
theorem rrRun_phase {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) (t : ℕ) (i : Fin n) :
    ((rrRun hn alg paths stop c₀ a).state t).phase i =
      (rrSim hn alg paths stop c₀ a t).1.phase i := by
  rw [rrRun_state]

/-- If `h : t % 3 ≠ 2`, then `turn hn (t + 1) = turn hn t`: within a three-event turn the robot does not change, and only the event after the `arrive` step (`t % 3 = 2`) passes the turn to the next robot. The hypothesis `hn : 0 < n` makes the cyclic index well-defined. -/
theorem turn_succ {n : ℕ} (hn : 0 < n) (t : ℕ) (h : t % 3 ≠ 2) :
    turn hn (t + 1) = turn hn t := by
  apply Fin.ext
  show (t + 1) / 3 % n = t / 3 % n
  rw [show (t + 1) / 3 = t / 3 by omega]

/-- If `hs : s < 3`, then `turn hn (3 * m + s) = ⟨m % n, Nat.mod_lt _ hn⟩`: in the `m`-th block of three events, at offset `s`, the robot is `m % n`. The hypothesis `hn : 0 < n` makes the cyclic index well-defined. -/
theorem turn_eq {n : ℕ} (hn : 0 < n) (m s : ℕ) (hs : s < 3) :
    turn hn (3 * m + s) = ⟨m % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  show (3 * m + s) / 3 % n = m % n
  rw [show (3 * m + s) / 3 = m by omega]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If the halted flag `f (turn hn t)` is `true`, then the event `rrEv hn f t` is `.idle`, for any event payload type `Q`. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_flag {n : ℕ} (hn : 0 < n) {Q : Type*} {f : Fin n → Bool} {t : ℕ}
    (h : f (turn hn t) = true) : (rrEv hn f t : Ev n Q) = .idle := by
  simp [rrEv, h]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If the halted flag `f (turn hn t)` is `false` (`h`) and `h0 : t % 3 = 0`, then the event `rrEv hn f t` is `.look (turn hn t)`, for any event payload type `Q`. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_look {n : ℕ} (hn : 0 < n) {Q : Type*} {f : Fin n → Bool} {t : ℕ}
    (h : f (turn hn t) = false) (h0 : t % 3 = 0) :
    (rrEv hn f t : Ev n Q) = .look (turn hn t) := by
  simp [rrEv, h, h0]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If the halted flag `f (turn hn t)` is `false` (`h`) and `h1 : t % 3 = 1`, then the event `rrEv hn f t` is `.compute (turn hn t)`, for any event payload type `Q`. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_compute' {n : ℕ} (hn : 0 < n) {Q : Type*} {f : Fin n → Bool} {t : ℕ}
    (h : f (turn hn t) = false) (h1 : t % 3 = 1) :
    (rrEv hn f t : Ev n Q) = .compute (turn hn t) := by
  simp [rrEv, h, h1]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If the halted flag `f (turn hn t)` is `false` (`h`) and `h2 : t % 3 = 2`, then the event `rrEv hn f t` is `.arrive (turn hn t)`, for any event payload type `Q`. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_arrive {n : ℕ} (hn : 0 < n) {Q : Type*} {f : Fin n → Bool} {t : ℕ}
    (h : f (turn hn t) = false) (h2 : t % 3 = 2) :
    (rrEv hn f t : Ev n Q) = .arrive (turn hn t) := by
  simp [rrEv, h, h2]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- Conversely, if the event `rrEv hn f t` is `.compute i` (for any event payload type `Q`), then the halted flag `f (turn hn t)` is `false`, `t % 3 = 1`, and `turn hn t = i`. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_compute {n : ℕ} (hn : 0 < n) {Q : Type*} {f : Fin n → Bool} {t : ℕ} {i : Fin n}
    (h : (rrEv hn f t : Ev n Q) = .compute i) :
    f (turn hn t) = false ∧ t % 3 = 1 ∧ turn hn t = i := by
  unfold rrEv at h
  by_cases hf : f (turn hn t) = true
  · simp [hf] at h
  · have hf' : f (turn hn t) = false := by simpa using hf
    by_cases h0 : t % 3 = 0
    · simp [hf', h0] at h
    · by_cases h1 : t % 3 = 1
      · simp [hf', h1] at h
        exact ⟨hf', h1, h⟩
      · simp [hf', h0, h1] at h

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If the robot of the event `rrEv hn f t` is `some i`, then `turn hn t = i` and the halted flag `f (turn hn t)` is `false`: a non-idle event is addressed to the robot whose turn it is, and only when that robot has not halted. The hypothesis `hn : 0 < n` makes the turn well-defined. -/
theorem rrEv_robot {n : ℕ} (hn : 0 < n) {Q : Type*} (f : Fin n → Bool) (t : ℕ) (i : Fin n)
    (h : (rrEv hn f t : Ev n Q).robot = some i) :
    turn hn t = i ∧ f (turn hn t) = false := by
  unfold rrEv at h
  by_cases hf : f (turn hn t) = true
  · simp [hf, Ev.robot] at h
  · have hf' : f (turn hn t) = false := by simpa using hf
    refine ⟨?_, hf'⟩
    by_cases h0 : t % 3 = 0
    · simpa [hf', h0, Ev.robot] using h
    · by_cases h1 : t % 3 = 1
      · simpa [hf', h0, h1, Ev.robot] using h
      · simpa [hf', h0, h1, Ev.robot] using h

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If `haltNow stop s i = true`, then robot `i` in state `s` is in the `looked` phase: there exist `a` and `cf` with `s.phase i = .looked a cf` and `stop a cf i = true`. In particular `haltNow` is `true` only in the `looked` phase. -/
theorem haltNow_true {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool}
    {s : EState sys S} {i : Fin n} (h : haltNow stop s i = true) :
    ∃ a cf, s.phase i = .looked a cf ∧ stop a cf i = true := by
  unfold haltNow at h
  cases hp : s.phase i with
  | idle => rw [hp] at h; exact absurd h Bool.false_ne_true
  | looked a cf => rw [hp] at h; exact ⟨a, cf, rfl, h⟩
  | moving y => rw [hp] at h; exact absurd h Bool.false_ne_true

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- If `h : s.phase i = .idle`, then running the event `.look i` with adversary `a` updates only the phase of `i`, from `.idle` to `.looked a s.seen`; the phase of every other robot is unchanged (`Function.update s.phase i (.looked a s.seen)`). -/
theorem phase_look {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : Paths sys} (s : EState sys S) (a : sys.Adv) {i : Fin n} (h : s.phase i = .idle) :
    (s.run alg paths a (.look i)).phase = Function.update s.phase i (.looked a s.seen) := by
  simp only [EState.run, h]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem phase_compute {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : Paths sys} (s : EState sys S) (a : sys.Adv) {i : Fin n} {a' : sys.Adv}
    {cf : Fin n → sys.Pos × sys.Light} (h : s.phase i = .looked a' cf) :
    ∃ y, (s.run alg paths a (.compute i)).phase = Function.update s.phase i (.moving y) :=
  ⟨sys.move a' cf i (alg.compute (s.conf i).2 (sys.look a' cf i)).2.2, by
    simp only [EState.run, h]⟩

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem phase_arrive {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : Paths sys} (s : EState sys S) (a : sys.Adv) {i : Fin n} {y : sys.Pos}
    (h : s.phase i = .moving y) :
    (s.run alg paths a (.arrive i)).phase = Function.update s.phase i .idle := by
  simp only [EState.run, h]

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- The phases of the round-robin run: a robot that has not halted waits, except the robot whose
turn it is, which has looked after the first event of its turn and moves after the second. -/
def RRInv {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (p : EState sys S × (Fin n → Bool)) (t : ℕ) : Prop :=
  ∀ j, p.2 j = false →
    (j ≠ turn hn t → p.1.phase j = .idle) ∧
    (j = turn hn t → t % 3 = 0 → p.1.phase j = .idle) ∧
    (j = turn hn t → t % 3 = 1 → ∃ a cf, p.1.phase j = .looked a cf) ∧
    (j = turn hn t → t % 3 = 2 → ∃ y, p.1.phase j = .moving y)

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem rrInv_step {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool) (a : sys.Adv)
    (p : EState sys S × (Fin n → Bool)) (t : ℕ) (hI : RRInv hn p t) :
    RRInv hn (p.1.run alg paths a (rrEv hn p.2 t),
      fun j => p.2 j || decide (j = turn hn t ∧ t % 3 = 1 ∧ haltNow stop p.1 j = true))
      (t + 1) := by
  intro j hj
  have hj0 : p.2 j = false := (Bool.or_eq_false_iff.mp hj).1
  dsimp only
  by_cases hf : p.2 (turn hn t) = true
  · have hji : j ≠ turn hn t := by
      rintro rfl
      rw [hj0] at hf
      exact Bool.false_ne_true hf
    have hst : (p.1.run alg paths a (rrEv hn p.2 t)).phase j = .idle := by
      rw [rrEv_flag hn hf]
      exact (hI j hj0).1 hji
    exact ⟨fun _ => hst, fun _ _ => hst,
      fun hjt h1 => absurd (hjt.trans (turn_succ hn t (by omega))) hji,
      fun hjt h2 => absurd (hjt.trans (turn_succ hn t (by omega))) hji⟩
  · have hf' : p.2 (turn hn t) = false := by simpa using hf
    have hI' := hI (turn hn t) hf'
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2
    · have hid : p.1.phase (turn hn t) = .idle := hI'.2.1 rfl h0
      have hph : (p.1.run alg paths a (rrEv hn p.2 t)).phase =
          Function.update p.1.phase (turn hn t) (.looked a p.1.seen) := by
        rw [rrEv_look hn hf' h0]
        exact phase_look p.1 a hid
      have hT : turn hn (t + 1) = turn hn t := turn_succ hn t (by omega)
      rw [hph, hT]
      by_cases hji : j = turn hn t
      · subst hji
        rw [Function.update_self]
        exact ⟨fun h => absurd rfl h, fun _ h => absurd h (by omega),
          fun _ _ => ⟨a, p.1.seen, rfl⟩, fun _ h => absurd h (by omega)⟩
      · rw [Function.update_of_ne hji]
        have hidj : p.1.phase j = .idle := (hI j hj0).1 hji
        exact ⟨fun _ => hidj, fun h => absurd h hji, fun h => absurd h hji,
          fun h => absurd h hji⟩
    · obtain ⟨a', cf, hlk⟩ : ∃ a' cf, p.1.phase (turn hn t) = .looked a' cf := hI'.2.2.1 rfl h1
      obtain ⟨y, hph0⟩ := phase_compute (alg := alg) (paths := paths) p.1 a hlk
      have hph : (p.1.run alg paths a (rrEv hn p.2 t)).phase =
          Function.update p.1.phase (turn hn t) (.moving y) := by
        rw [rrEv_compute' hn hf' h1]
        exact hph0
      have hT : turn hn (t + 1) = turn hn t := turn_succ hn t (by omega)
      rw [hph, hT]
      by_cases hji : j = turn hn t
      · subst hji
        rw [Function.update_self]
        exact ⟨fun h => absurd rfl h, fun _ h => absurd h (by omega),
          fun _ h => absurd h (by omega), fun _ _ => ⟨y, rfl⟩⟩
      · rw [Function.update_of_ne hji]
        have hidj : p.1.phase j = .idle := (hI j hj0).1 hji
        exact ⟨fun _ => hidj, fun h => absurd h hji, fun h => absurd h hji,
          fun h => absurd h hji⟩
    · obtain ⟨y, hmv⟩ : ∃ y, p.1.phase (turn hn t) = .moving y := hI'.2.2.2 rfl h2
      have hph : (p.1.run alg paths a (rrEv hn p.2 t)).phase =
          Function.update p.1.phase (turn hn t) .idle := by
        rw [rrEv_arrive hn hf' h2]
        exact phase_arrive p.1 a hmv
      have hall : (p.1.run alg paths a (rrEv hn p.2 t)).phase j = .idle := by
        rw [hph]
        by_cases hji : j = turn hn t
        · rw [hji, Function.update_self]
        · rw [Function.update_of_ne hji]
          exact (hI j hj0).1 hji
      exact ⟨fun _ => hall, fun _ _ => hall, fun _ h => absurd h (by omega),
        fun _ h => absurd h (by omega)⟩

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem rrInv_all {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) :
    ∀ t, RRInv hn (rrSim hn alg paths stop c₀ a t) t
  | 0 => fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | t + 1 => rrInv_step hn alg paths stop a _ t (rrInv_all hn alg paths stop c₀ a t)

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem rr_flag_mono {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) (j : Fin n) (t : ℕ)
    (h : (rrSim hn alg paths stop c₀ a t).2 j = true) :
    ∀ s, (rrSim hn alg paths stop c₀ a (t + s)).2 j = true
  | 0 => h
  | s + 1 => by
    show ((rrSim hn alg paths stop c₀ a (t + s)).2 j || _) = true
    rw [rr_flag_mono hn alg paths stop c₀ a j t h s]
    rfl

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem rr_flag_origin {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) (j : Fin n) :
    ∀ t, (rrSim hn alg paths stop c₀ a t).2 j = true →
      ∃ t' < t, (rrSim hn alg paths stop c₀ a t').2 j = false ∧ j = turn hn t' ∧
        t' % 3 = 1 ∧ haltNow stop (rrSim hn alg paths stop c₀ a t').1 j = true
  | 0, h => (Bool.false_ne_true h).elim
  | t + 1, h => by
    cases hj : (rrSim hn alg paths stop c₀ a t).2 j with
    | true =>
      obtain ⟨t', ht', rest⟩ := rr_flag_origin hn alg paths stop c₀ a j t hj
      exact ⟨t', by omega, rest⟩
    | false =>
      have h' : ((rrSim hn alg paths stop c₀ a t).2 j || decide (j = turn hn t ∧ t % 3 = 1 ∧
          haltNow stop (rrSim hn alg paths stop c₀ a t).1 j = true)) = true := h
      rw [hj, Bool.false_or] at h'
      obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h'
      exact ⟨t, by omega, hj, h1, h2, h3⟩

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
theorem rr_completes {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) (i : Fin n) (t : ℕ) (hturn : turn hn t = i)
    (h2 : t % 3 = 2) (hf : (rrSim hn alg paths stop c₀ a t).2 i = false) :
    (rrRun hn alg paths stop c₀ a).Completes t i := by
  subst hturn
  refine ⟨rrEv_arrive hn hf h2, ?_⟩
  rw [rrRun_state]
  exact (rrInv_all hn alg paths stop c₀ a t (turn hn t) hf).2.2.2 rfl h2

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- **Fairness**: a robot that never halts completes a cycle in each of its turns. -/
theorem rr_fair {n : ℕ} (hn : 0 < n) {sys : System (Fin n)} {S : Type*}
    (alg : Algorithm sys S) (paths : Paths sys)
    (stop : sys.Adv → (Fin n → sys.Pos × sys.Light) → Fin n → Bool)
    (c₀ : Configuration sys S) (a : sys.Adv) (i : Fin n)
    (hflag : ∀ t, (rrSim hn alg paths stop c₀ a t).2 i = false) (T : ℕ) :
    ∃ t ≥ T, (rrRun hn alg paths stop c₀ a).Completes t i := by
  refine ⟨3 * (i.val + n * T) + 2, ?_,
    rr_completes hn alg paths stop c₀ a i _ ?_ (by omega) (hflag _)⟩
  · have := Nat.le_mul_of_pos_left T hn
    omega
  · rw [turn_eq hn _ 2 (by norm_num)]
    apply Fin.ext
    show (i.val + n * T) % n = i.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-! ## The run in the model `model_lights_async_time` -/

open MobilityMatters.AtlasAxis MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The termination test of a plane program: the variant routes termination and the program
answers the view of the snapshot with `halt`. -/
noncomputable def planeStop {k : ℕ} (axes : PlaneAxes) (alg : PlaneAlgo axes k) :
    (PlaneAlgo.system axes alg).Adv →
      (Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light) →
        Fin k → Bool :=
  fun a cf i => axes.terminate &&
    alg.halt (planeSnapshot.view (axes.memory.access) ((PlaneAlgo.system axes alg).look a cf i))

open MobilityMatters.Plane in
/-- The adversary's choice: every robot uses the global frame (scale `1`), full travel. -/
noncomputable def adv0 (k : ℕ) : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩

open MobilityMatters.AtlasAxis MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
  MobilityMatters.Survey.MutualVisibility.Models in
theorem plane_halts_of_flag {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes_lights_async_time k)
    (c₀ : Configuration (PlaneAlgo.system axes_lights_async_time alg)
      (planeState axes_lights_async_time.memory)) (i : Fin k) (t : ℕ)
    (h : (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k) t).2 i = true) :
    PlaneEventRun.Halts (rrRun hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k)) i := by
  obtain ⟨t', -, hf, hjt, h1, hstop⟩ := rr_flag_origin hk _ _ _ c₀ (adv0 k) i t h
  obtain ⟨a', cf, hph, hs⟩ := haltNow_true hstop
  simp only [planeStop, Bool.and_eq_true] at hs
  obtain ⟨hterm, hhalt⟩ := hs
  subst hjt
  exact ⟨t', hterm, rrEv_compute' hk hf h1, a', cf,
    (rrRun_phase hk _ _ _ c₀ (adv0 k) t' _).trans hph, hhalt⟩

open MobilityMatters.AtlasAxis MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
  MobilityMatters.Survey.MutualVisibility.Models in
theorem plane_noev {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes_lights_async_time k)
    (c₀ : Configuration (PlaneAlgo.system axes_lights_async_time alg)
      (planeState axes_lights_async_time.memory)) (i : Fin k) (t : ℕ)
    (ht : PlaneEventRun.HaltsAt (rrRun hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k)) t i) (t' : ℕ) (ht' : t' > t) :
    ((rrRun hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k)).ev t').robot ≠ some i := by
  obtain ⟨hterm, hev, a', cf, hph0, hhalt⟩ := ht
  obtain ⟨hf, h1, hturn⟩ := rrEv_compute hk hev
  have hph := (rrRun_phase hk _ _ _ c₀ (adv0 k) t i).symm.trans hph0
  have hstop : haltNow (planeStop axes_lights_async_time alg)
      (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
        (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
        (adv0 k) t).1 i = true := by
    simp [haltNow, hph, planeStop, hterm, hhalt]
  have hnext : (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k) (t + 1)).2 i = true := by
    show ((rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
      (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
      (adv0 k) t).2 i || decide (i = turn hk t ∧ t % 3 = 1 ∧
        haltNow (planeStop axes_lights_async_time alg)
          (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
            (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
            (adv0 k) t).1 i = true)) = true
    simp [hturn, h1, hstop]
  have hmono := rr_flag_mono hk _ _ _ c₀ (adv0 k) i (t + 1) hnext (t' - (t + 1))
  rw [show t + 1 + (t' - (t + 1)) = t' by omega] at hmono
  intro hrob
  obtain ⟨hti, hfl⟩ := rrEv_robot hk _ t' i hrob
  rw [hti, hmono] at hfl
  exact absurd hfl (by decide)

open MobilityMatters.AtlasAxis MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
  MobilityMatters.Survey.MutualVisibility.Models in
/-- **Every program of the model has an admitted event run from every start**: the round-robin
run, with the global frames and no crash. -/
theorem plane_admitted {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes_lights_async_time k)
    (c₀ : Configuration (PlaneAlgo.system axes_lights_async_time alg)
      (planeState axes_lights_async_time.memory)) :
    parts_lights_async_time.eventAdmitted axes_lights_async_time c₀
      (rrRun hk (PlaneAlgo.algorithm axes_lights_async_time alg)
        (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
        (adv0 k))
      ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩ := by
  refine ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ hni T => ?_,
    fun i t ht t' ht' => plane_noev hk alg c₀ i t ht t' ht'⟩
  · exact PlaneUnit.withUnit_intro (fun m i => Subgroup.mem_top _)
      (PlaneUnit.holds_of_one _ (fun m i => rfl))
  · have hflag : ∀ t, (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
        (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
        (adv0 k) t).2 i = false := by
      intro t
      cases h : (rrSim hk (PlaneAlgo.algorithm axes_lights_async_time alg)
        (planePaths axes_lights_async_time alg) (planeStop axes_lights_async_time alg) c₀
        (adv0 k) t).2 i with
      | false => rfl
      | true => exact absurd (plane_halts_of_flag hk alg c₀ i t h) hni
    exact rr_fair hk _ _ _ c₀ (adv0 k) i hflag T

/-! ## Three robots on a line -/

open MobilityMatters.Plane in
/-- The unit vector of the first axis. -/
noncomputable def vE : P := !₂[1, 0]

open MobilityMatters.Plane in
/-- The start: three robots at `0`, `v`, `2 v`. -/
noncomputable def startPts : Fin 3 → P := fun i => ((i : ℕ) : ℝ) • vE

open MobilityMatters.Plane in
theorem vE_ne : vE ≠ 0 := by
  intro h
  have h2 : ‖(!₂[(1 : ℝ), 0] : P)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h3 : (!₂[(1 : ℝ), 0] : P) = 0 := h
  rw [h3, norm_zero] at h2
  norm_num at h2

theorem startPts_injective : Function.Injective startPts :=
  fun _ _ h => Fin.ext (Nat.cast_injective (smul_left_injective ℝ vE_ne h))

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The instance: three robots on a line. -/
noncomputable def inst3 : PlaneInstance 3 := ⟨startPts, 0⟩

open MobilityMatters.Survey.MutualVisibility.Models in
/-- The admitted world of the three robots on a line. -/
noncomputable def w3 : model_lights_async_time.World :=
  ⟨⟨3, inst3⟩, (show (2 : ℕ) ≤ 3 by norm_num), trivial, startPts_injective⟩

/-! ## The bound -/

open MobilityMatters.AtlasAxis MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
  MobilityMatters.Survey.MutualVisibility.Models in
/-- **No program meets the goal from time `0` on the three robots on a line**: the bound `0`
epochs fails on the round-robin run. -/
theorem key (prog : PlaneProgram axes_lights_async_time 3) :
    ¬ (parts_lights_async_time.events axes_lights_async_time).timeBound 3 prog w3.1 0 := by
  intro hb
  have hadm := plane_admitted (k := 3) (by norm_num) (prog.at w3.1.2.pattern)
    (PlaneInstance.initialConf axes_lights_async_time (prog.at w3.1.2.pattern) rfl w3.1.2)
  have hg := hb rfl _ _ hadm 0 (le_refl 0)
  obtain ⟨-, -, hsee⟩ := hg
  have h1 := hsee 0 le_rfl 0 (Finset.mem_univ _) 2 (Finset.mem_univ _) (by decide) 1
    (by decide) (by decide)
  apply h1
  show ((1 : ℕ) : ℝ) • vE ∈ openSegment ℝ (((0 : ℕ) : ℝ) • vE) (((2 : ℕ) : ℝ) • vE)
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [smul_smul, smul_smul, ← add_smul]
  norm_num

/-- `leastBound B ≥ 1` when the bound `0` fails. -/
theorem leastBound_pos {B : ℕ → Prop} (h0 : ¬ B 0) :
    ¬ (∃ m, B m) ∨ 1 ≤ MobilityMatters.Assemble.Plane.Compose.leastBound B := by
  classical
  by_cases hex : ∃ m, B m
  · right
    unfold MobilityMatters.Assemble.Plane.Compose.leastBound
    rw [dite_cond_eq_true (eq_true hex)]
    exact Nat.one_le_iff_ne_zero.mpr (fun h => h0 ((Nat.find_eq_zero hex).mp h))
  · exact Or.inl hex

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose in
/-- On an allowed team the uniform run is the program of that team. -/
theorem uniformRun_ok {axes : PlaneAxes} {goal : PlaneGoal} (R : Readings axes)
    (hidle : R.AdmitsIdle goal) (u : UniformAlgo R goal) (k : ℕ) (hk : TeamOk goal.team k) :
    uniformRun axes goal R hidle u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
  MobilityMatters.Survey.MutualVisibility.Models in
theorem lb_main :
    Claims.mutual_visibility.obligation_lb_Sharma2021Constant_lights_async_time_1_at_model := by
  intro alg _
  have hok : TeamOk goal_lights_async_time.team 3 := (show (2 : ℕ) ≤ 3 by norm_num)
  have hev : (parts_lights_async_time.readings axes_lights_async_time
      goal_lights_async_time).events := ⟨rfl, rfl⟩
  have hrun := uniformRun_ok (parts_lights_async_time.readings axes_lights_async_time
      goal_lights_async_time)
    (parts_lights_async_time.admitsIdle axes_lights_async_time goal_lights_async_time rfl)
    alg 3 hok
  refine ⟨w3, ?_, ?_⟩
  · change (modelOf axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)).admits
      (uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time goal_lights_async_time rfl)
        alg () 3) w3
    rw [hrun]
    rfl
  · change ¬ (modelOf axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)).timeBounded
      (uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time goal_lights_async_time rfl)
        alg () 3) w3 ∨
      1 ≤ (modelOf axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)).time
      (uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time goal_lights_async_time rfl)
        alg () 3) w3
    rw [hrun]
    change ¬ (if (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).events then
        ∃ m, (parts_lights_async_time.events axes_lights_async_time).timeBound 3 (alg.1.run 3)
          w3.1 m
      else ∃ m, TimeBound (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time) (alg.1.run 3) w3.1 m) ∨
      1 ≤ (if (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).events then
        leastBound ((parts_lights_async_time.events axes_lights_async_time).timeBound 3
          (alg.1.run 3) w3.1)
      else leastBound (TimeBound (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time) (alg.1.run 3) w3.1))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hev), ite_eq_left_of_eq_true _ _ (eq_true hev)]
    exact leastBound_pos (key (alg.1.run 3))

/-- every solver needs at least one epoch on some admitted instance -/
theorem obligation_lb_Sharma2021Constant_lights_async_time_1_discharged :
    Claims.mutual_visibility.obligation_lb_Sharma2021Constant_lights_async_time_1_at_model := by
  exact lb_main

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.TimeLower
