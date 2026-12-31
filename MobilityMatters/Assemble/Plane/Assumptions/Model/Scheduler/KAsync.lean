module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Scheduler `k-async` (bounded asynchrony) of the plane engine (hub task #368, PE5, #189 C1)

**k-ASYNC**: the runs are the event runs of `Assemble/PlaneEventModel.lean` (as for `async`), and
in addition, between a robot's *Look* and the end of its *Move*, every other robot starts (looks)
at most `k` times.

Sources.
* [Katreniak2011Convergence] p. 128: "from the moment one robot observes ... to the moment it
  finishes its movement, no other robot performs more than k starts of the full activation
  cycles" (Thm 7, p. 135, is the case k = 1).
* [Kirkpatrick2024Separating] (arXiv 2105.13042v1) Sect. 2.3.1, p. 10: "at most k activations of
  one robot can occur within a single active interval of another".
Both read a start as a *Look*, and the active interval of a robot as the times from its *Look* to
the end of its *Move*.

The reading.  `ERun.ActiveOn r i a b`: robot `i` looks at time `a` and is not waiting at any of the
times `a + 1, …, b` (it is inside the cycle it started at `a`; a robot that never completes the
cycle stays active, so the interval is open-ended).  `ERun.KBounded k r`: for any two different
robots `i ≠ j` and any active interval `[a, b]` of `i`, robot `j` looks at most `k` times in
`a + 1, …, b`.  With crashes, `PlaneEventRun.KBoundedOn k r d` quantifies over the robots `i` that
do not crash (a crashed robot frozen inside a cycle would otherwise bound the others for ever);
the two sources have no crashes, and without crashes the two forms agree (`kBoundedOn_iff`).

The routing (coordinator 2b, 11 Dec 2026): `meaning k` sets the field `eventRun` of the
scheduler meaning to `KBoundedOn k`, which `Parts.eventAdmitted` (`Assemble/Plane/Compose.lean`)
conjoins to the core admission (`eventAdmitted_iff`); its round reading and event guard are those
of `async` (`meaning_round`, `meaning_eventGuard`).  The axis value is `PlaneScheduler.kAsync k`
(`Assemble/Plane/Core.lean`); the survey has no `k-async` value yet (#189 C8), so no generated
variant reads it.

| source | Lean name | status |
|---|---|---|
| Katreniak2011Convergence p.128; Kirkpatrick2024Separating Sect. 2.3.1 p.10 (definition) | `PlaneEvents.ERun.KBounded`, `PlaneEventRun.KBounded`, `PlaneEventRun.KBoundedOn` | DEFINITION |
| crash-aware and plain forms agree without crashes | `PlaneEventRun.kBoundedOn_of_kBounded`, `PlaneEventRun.kBounded_of_kBoundedOn`, `PlaneEventRun.kBoundedOn_iff` | PROVED |
| k-ASYNC ⊆ k'-ASYNC for k ≤ k' | `PlaneEvents.ERun.KBounded.mono`, `PlaneEventRun.KBoundedOn.mono` | PROVED |
| SSYNC (indeed every round run: FSYNC, SSYNC, sequential) ⊆ 1-ASYNC | `PlaneEvents.WExecution.run_kBounded_one`, `PlaneEvents.roundRun_kBounded_one` | PROVED |
| SSYNC ⊆ k-ASYNC for k ≥ 1 | `PlaneEvents.WExecution.run_kBounded`, `PlaneEvents.roundRun_kBounded` | PROVED |
| k-ASYNC ⊆ ASYNC | `KAsync.async_of_kAsync`, `KAsync.async_of_kAsync_admitted` | PROVED |
| the admission of `kAsync k` is the core one and `KBoundedOn k` | `KAsync.eventAdmitted_iff` | PROVED |
| scheduler value `kAsync k` | `KAsync.meaning`, `PlaneScheduler.kAsync` | DEFINITION (routed 11 Dec 2026) |

Not stated: 0-ASYNC excludes every round run in which two robots are active in the same round
(the second robot looks inside the first one's active interval), so the inclusion of SSYNC needs
`k ≥ 1`.
-/

namespace MobilityMatters.Assemble.PlaneEvents

open Classical
open MobilityMatters.Common MobilityMatters.Schedule

set_option linter.unusedSectionVars false

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- Robot `i` is **active on** `[a, b]`: it looks at time `a` and does not wait at any of the
times `a + 1, …, b` (it is inside the cycle it started at `a`). -/
def ERun.ActiveOn (r : ERun sys alg paths) (i : Fin n) (a b : ℕ) : Prop :=
  r.Looks a i ∧ a ≤ b ∧ ∀ t, a < t → t ≤ b → (r.state t).phase i ≠ .idle

/-- **k-bounded asynchrony** ([Katreniak2011Convergence] p. 128; [Kirkpatrick2024Separating]
Sect. 2.3.1 p. 10): within an active interval of a robot, every other robot looks at most `k`
times. -/
def ERun.KBounded (k : ℕ) (r : ERun sys alg paths) : Prop :=
  ∀ i j : Fin n, ∀ a b : ℕ, i ≠ j → r.ActiveOn i a b →
    ((Finset.Ioc a b).filter (fun t => r.Looks t j)).card ≤ k

/-- A larger bound admits more runs. -/
theorem ERun.KBounded.mono {k k' : ℕ} {r : ERun sys alg paths} (h : r.KBounded k)
    (hk : k ≤ k') : r.KBounded k' :=
  fun i j a b hij hi => (h i j a b hij hi).trans hk

/-- A slot event that is a *Look* of `j` sits at the slot `j`. -/
theorem slotEv_eq_look {Q : Type*} {A : Set (Fin n)} {m : ℕ} {j : Fin n}
    (h : (slotEv A m : Ev n Q) = .look j) : m = j.val := by
  unfold slotEv at h
  split_ifs at h
  cases h
  rfl

/-- In the event run of a round execution, a *Look* of `j` is at the slot `j` of its round. -/
theorem WExecution.run_ev_look_mod (e : WExecution sys alg paths) {m : ℕ} {j : Fin n}
    (h : e.run.ev m = .look j) : m % (3 * n) = j.val := by
  simp only [WExecution.run] at h
  exact slotEv_eq_look h

/-- **Every round run is 1-ASYNC** (so SSYNC, FSYNC and sequential runs are): a robot's active
interval ends inside its round, and in a round every other robot looks at most once. -/
theorem WExecution.run_kBounded_one (e : WExecution sys alg paths) (hn : 0 < n) :
    e.run.KBounded 1 := by
  intro i j a b _ hact
  obtain ⟨hla, -, hph⟩ := hact
  have h3 : 0 < 3 * n := by omega
  have hda := Nat.div_add_mod a (3 * n)
  have hma := Nat.mod_lt a h3
  have key : ∀ t ∈ (Finset.Ioc a b).filter (fun t => e.run.Looks t j),
      t = 3 * n * (a / (3 * n)) + j.val := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Ioc] at ht
    obtain ⟨⟨hat, htb⟩, hlt⟩ := ht
    have hm := e.run_ev_look_mod hlt.1
    have hdt := Nat.div_add_mod t (3 * n)
    have ht' : t = 3 * n * (t / (3 * n)) + j.val := by omega
    have hqt : a / (3 * n) ≤ t / (3 * n) := Nat.div_le_div_right hat.le
    rcases Nat.eq_or_lt_of_le hqt with h | h
    · rw [h]; exact ht'
    · exfalso
      have hmul : 3 * n * (a / (3 * n) + 1) ≤ 3 * n * (t / (3 * n)) :=
        Nat.mul_le_mul_left (3 * n) h
      have hB : 3 * n * (a / (3 * n) + 1) = 3 * n * (a / (3 * n)) + 3 * n := by ring
      apply hph (3 * n * (a / (3 * n) + 1)) (by omega) (by omega)
      rw [e.run_state hn]
  exact Finset.card_le_one.mpr fun x hx y hy => (key x hx).trans (key y hy).symm

/-- Every round run is k-ASYNC for `k ≥ 1`. -/
theorem WExecution.run_kBounded (e : WExecution sys alg paths) (hn : 0 < n) {k : ℕ}
    (hk : 1 ≤ k) : e.run.KBounded k :=
  (e.run_kBounded_one hn).mono hk

/-- **The event run of a round execution is 1-ASYNC** (paths that write the computed light). -/
theorem roundRun_kBounded_one (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) :
    (roundRun e paths).KBounded 1 := by
  rw [roundRun_eq_run e hP]
  exact (e.toW hP).run_kBounded_one hn

/-- The event run of a round execution is k-ASYNC for `k ≥ 1`. -/
theorem roundRun_kBounded (e : Execution sys alg) (hP : paths.Plain) (hn : 0 < n) {k : ℕ}
    (hk : 1 ≤ k) : (roundRun e paths).KBounded k :=
  (roundRun_kBounded_one e hP hn).mono hk

end MobilityMatters.Assemble.PlaneEvents

namespace MobilityMatters.Assemble.Plane

open Classical
open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Plane

/-- **k-bounded asynchrony** of an event run of the plane. -/
def PlaneEventRun.KBounded {m : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes m} (k : ℕ)
    (r : PlaneEventRun axes alg) : Prop :=
  PlaneEvents.ERun.KBounded k r

/-- **k-bounded asynchrony with crashes**: the active intervals of the robots that do not crash
bound the *Looks* of every other robot. -/
def PlaneEventRun.KBoundedOn {m : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes m} (k : ℕ)
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r) : Prop :=
  ∀ i j : Fin m, ∀ a b : ℕ, i ∉ d.crashed → i ≠ j → PlaneEvents.ERun.ActiveOn r i a b →
    ((Finset.Ioc a b).filter (fun t => PlaneEvents.ERun.Looks r t j)).card ≤ k

theorem PlaneEventRun.kBoundedOn_of_kBounded {m : ℕ} {axes : PlaneAxes}
    {alg : PlaneAlgo axes m} {k : ℕ} {r : PlaneEventRun axes alg} (d : PlaneEventCrash r)
    (h : r.KBounded k) : r.KBoundedOn k d :=
  fun i j a b _ hij hi => h i j a b hij hi

theorem PlaneEventRun.kBounded_of_kBoundedOn {m : ℕ} {axes : PlaneAxes}
    {alg : PlaneAlgo axes m} {k : ℕ} {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (hd : d.crashed = ∅) (h : r.KBoundedOn k d) : r.KBounded k :=
  fun i j a b hij hi => h i j a b (by rw [hd]; exact Set.notMem_empty i) hij hi

/-- Without crashes the crash-aware form is the plain one. -/
theorem PlaneEventRun.kBoundedOn_iff {m : ℕ} {axes : PlaneAxes}
    {alg : PlaneAlgo axes m} {k : ℕ} {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (hd : d.crashed = ∅) : r.KBoundedOn k d ↔ r.KBounded k :=
  ⟨kBounded_of_kBoundedOn hd, kBoundedOn_of_kBounded d⟩

theorem PlaneEventRun.KBoundedOn.mono {m : ℕ} {axes : PlaneAxes}
    {alg : PlaneAlgo axes m} {k k' : ℕ} {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (h : r.KBoundedOn k d) (hk : k ≤ k') : r.KBoundedOn k' d :=
  fun i j a b hc hij hi => (h i j a b hc hij hi).trans hk

end MobilityMatters.Assemble.Plane

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.KAsync

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Scheduler `k-async`**: the round reading and the event guard of `async`, and the run
constraint `PlaneEventRun.KBoundedOn k`, which `Parts.eventAdmitted` conjoins to the core admission
(`Scheduler.Meaning.eventRun`, coordinator 2b of 11 Dec 2026). -/
def meaning (k : ℕ) : Meaning where
  round := fun e => PlaneAsync.holdsRun e
  eventGuard := (PlaneScheduler.async = .async)
  eventDec := inferInstance
  eventRun := some (fun r d => PlaneEventRun.KBoundedOn k r d)

/-- The plain reading of the event guard. -/
theorem eventGuard_iff (k : ℕ) : (meaning k).eventGuard ↔ True := by
  simp [meaning]

/-- The round reading of `k-async` is that of `async`. -/
theorem meaning_round (k : ℕ) :
    @Meaning.round (meaning k) = @Meaning.round Async.meaning := rfl

/-- The event guard of `k-async` is that of `async`. -/
theorem meaning_eventGuard (k : ℕ) : (meaning k).eventGuard = Async.meaning.eventGuard := rfl

/-- **The k-ASYNC admission**: an event run is admitted by parts with the scheduler `k-async` iff
it is admitted by the core admission (that of `async`) and it is k-bounded. -/
theorem eventAdmitted_iff {X : Compose.Parts} {k : ℕ} (hX : X.scheduler = meaning k)
    {m : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes m}
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r} :
    X.eventAdmitted axes c₀ r d ↔ X.eventAdmittedCore axes c₀ r d ∧ r.KBoundedOn k d := by
  unfold Compose.Parts.eventAdmitted
  rw [hX]
  rfl

/-- **k-ASYNC ⊆ ASYNC** at the admission: an event run admitted under `k-async` is admitted by
the same parts under `async`. -/
theorem async_of_kAsync_admitted {X : Compose.Parts} {k : ℕ} (hX : X.scheduler = meaning k)
    {m : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes m}
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (h : X.eventAdmitted axes c₀ r d) :
    ({ X with scheduler := Async.meaning } : Compose.Parts).eventAdmitted axes c₀ r d :=
  ((eventAdmitted_iff hX).1 h).1

/-- **k-ASYNC ⊆ ASYNC**: an event run admitted by `async` (`Adm`) and k-bounded is admitted
by `async`. -/
theorem async_of_kAsync {m : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes m} {k : ℕ}
    {Adm : ∀ r : PlaneEventRun axes alg, PlaneEventCrash r → Prop}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (h : Adm r d ∧ r.KBoundedOn k d) : Adm r d :=
  h.1

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.KAsync
