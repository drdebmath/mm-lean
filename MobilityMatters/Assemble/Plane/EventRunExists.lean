module

public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Existence of admitted plane event runs

Each turn gives one robot a Look, Compute and full Move in consecutive event slots.
A terminating Compute leaves the robot's position unchanged and the scheduler skips all
its subsequent events. The fixed identity frames are available in every frames group,
and an empty crash set fits every fault budget.

| source | Lean name | status |
|---|---|---|
| Hub audit #189, engine finding PE6 | `exists_admitted_eventRun` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

abbrev TurnState (alg : PlaneAlgo axes k) :=
  EState (PlaneAlgo.system axes alg) (planeState axes.memory)

def turnAdv (k : ℕ) : PlaneAdv k :=
  ⟨fun _ => compassFrame, fun _ => 1⟩

def turnHalts (s : TurnState alg) (i : Fin k) : Bool :=
  axes.terminate && alg.halt (planeSnapshot.view axes.memory.access
    ((PlaneAlgo.system axes alg).look (turnAdv k) s.seen i))

/-- At turn boundaries, a waiting robot has phase `.idle`. A robot that terminated at Compute
keeps its `.moving` phase because the scheduler omits its Arrive. -/
def turnEvent (s : TurnState alg) (i : Fin k) (slot : ℕ) :
    Ev k (PlaneAlgo.system axes alg).Pos := by
  classical
  exact if s.phase i = .idle then
    match slot with
    | 0 => .look i
    | 1 => .compute i
    | 2 => if turnHalts s i then .idle else .arrive i
    | _ => .idle
  else .idle

def applyEvent (s : TurnState alg) (ev : Ev k (PlaneAlgo.system axes alg).Pos) :
    TurnState alg :=
  s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (turnAdv k) ev

def afterLook (s : TurnState alg) (i : Fin k) : TurnState alg :=
  applyEvent s (turnEvent s i 0)

def afterCompute (s : TurnState alg) (i : Fin k) : TurnState alg :=
  applyEvent (afterLook s i) (turnEvent s i 1)

def afterTurn (s : TurnState alg) (i : Fin k) : TurnState alg :=
  applyEvent (afterCompute s i) (turnEvent s i 2)

private theorem phase_afterLook (s : TurnState alg) (i : Fin k) (h : s.phase i = .idle) :
    (afterLook s i).phase i = .looked (turnAdv k) s.seen := by
  simp [afterLook, applyEvent, turnEvent, h, EState.run]

private theorem phase_afterCompute (s : TurnState alg) (i : Fin k) (h : s.phase i = .idle) :
    ∃ y, (afterCompute s i).phase i = .moving y := by
  simp [afterCompute, applyEvent, turnEvent, h, EState.run, phase_afterLook s i h]

private theorem phase_afterTurn_self (s : TurnState alg) (i : Fin k) (h : s.phase i = .idle) :
    (afterTurn s i).phase i ≠ .idle ↔ turnHalts s i = true := by
  obtain ⟨y, hy⟩ := phase_afterCompute s i h
  cases hh : turnHalts s i <;> simp [afterTurn, applyEvent, turnEvent, h, hh, EState.run, hy]

private theorem afterTurn_inactive (s : TurnState alg) (i : Fin k) (h : s.phase i ≠ .idle) :
    afterTurn s i = s := by
  simp [afterTurn, afterCompute, afterLook, applyEvent, turnEvent, h, EState.run]

private theorem phase_afterTurn_of_ne (s : TurnState alg) {i j : Fin k} (hji : j ≠ i) :
    (afterTurn s i).phase j = s.phase j := by
  by_cases hi : s.phase i = .idle
  · have hl : (afterLook s i).phase j = s.phase j := by
      simp [afterLook, applyEvent, turnEvent, hi, EState.run, Function.update_of_ne hji]
    have hc : (afterCompute s i).phase j = s.phase j := by
      simpa [afterCompute, applyEvent, turnEvent, hi, EState.run, Function.update_of_ne hji,
        phase_afterLook s i hi] using hl
    obtain ⟨y, hy⟩ := phase_afterCompute s i hi
    cases hh : turnHalts s i <;>
      simpa [afterTurn, applyEvent, turnEvent, hi, hh, EState.run, hy,
        Function.update_of_ne hji] using hc
  · rw [afterTurn_inactive s i hi]

private theorem turnEvent_robot (s : TurnState alg) {i j : Fin k} {u : ℕ} (hu : u < 3)
    (h : (turnEvent s i u).robot = some j) : i = j ∧ s.phase i = .idle := by
  by_cases hi : s.phase i = .idle
  · have hs : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hs with rfl | rfl | rfl
    · exact ⟨by simpa [turnEvent, hi, Ev.robot] using h, hi⟩
    · exact ⟨by simpa [turnEvent, hi, Ev.robot] using h, hi⟩
    · cases hh : turnHalts s i
      · exact ⟨by simpa [turnEvent, hi, hh, Ev.robot] using h, hi⟩
      · simp [turnEvent, hi, hh, Ev.robot] at h
  · simp [turnEvent, hi, Ev.robot] at h

private theorem turnEvent_compute (s : TurnState alg) {i j : Fin k} {u : ℕ} (hu : u < 3)
    (h : turnEvent s i u = .compute j) : u = 1 ∧ i = j ∧ s.phase i = .idle := by
  obtain ⟨rfl, hi⟩ := turnEvent_robot s hu (congrArg Ev.robot h)
  refine ⟨?_, rfl, hi⟩
  have hs : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases hs with rfl | rfl | rfl
  · simp [turnEvent, hi] at h
  · rfl
  · cases hh : turnHalts s i <;> simp [turnEvent, hi, hh] at h

def turnRobot (hk : 0 < k) (m : ℕ) : Fin k :=
  ⟨m % k, Nat.mod_lt _ hk⟩

def turnState (hk : 0 < k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ℕ → TurnState alg
  | 0 => ⟨c₀, fun _ => .idle⟩
  | m + 1 => afterTurn (turnState hk c₀ m) (turnRobot hk m)

def serialRun (hk : 0 < k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    PlaneEventRun axes alg where
  c₀ := c₀
  ev := fun t => turnEvent (turnState hk c₀ (t / 3)) (turnRobot hk (t / 3)) (t % 3)
  adv := fun _ => turnAdv k

section SerialRun

variable (hk : 0 < k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))

private theorem serialRun_event (m u : ℕ) (hu : u < 3) :
    (serialRun hk c₀).ev (3 * m + u) =
      turnEvent (turnState hk c₀ m) (turnRobot hk m) u := by
  have hdiv : (3 * m + u) / 3 = m := by omega
  have hmod : (3 * m + u) % 3 = u := by omega
  simp only [serialRun, hdiv, hmod]

private theorem serialRun_states (m : ℕ) :
    (serialRun hk c₀).state (3 * m) = turnState hk c₀ m ∧
    (serialRun hk c₀).state (3 * m + 1) = afterLook (turnState hk c₀ m) (turnRobot hk m) ∧
    (serialRun hk c₀).state (3 * m + 2) = afterCompute (turnState hk c₀ m) (turnRobot hk m) := by
  induction m with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · rw [ERun.state, serialRun_event hk c₀ 0 0 (by decide)]
      rfl
    · rw [ERun.state, serialRun_event hk c₀ 0 1 (by decide),
        ERun.state, serialRun_event hk c₀ 0 0 (by decide)]
      rfl
  | succ m ih =>
    have hstart : (serialRun hk c₀).state (3 * (m + 1)) = turnState hk c₀ (m + 1) := by
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, ERun.state, ih.2.2,
        serialRun_event hk c₀ m 2 (by decide)]
      rfl
    have hlook : (serialRun hk c₀).state (3 * (m + 1) + 1) =
        afterLook (turnState hk c₀ (m + 1)) (turnRobot hk (m + 1)) := by
      have hev := serialRun_event hk c₀ (m + 1) 0 (by decide)
      rw [Nat.add_zero] at hev
      rw [ERun.state, hstart, hev]
      rfl
    refine ⟨hstart, hlook, ?_⟩
    rw [ERun.state, hlook, serialRun_event hk c₀ (m + 1) 1 (by decide)]
    rfl

private theorem serialRun_haltsAt (m : ℕ) (i : Fin k) :
    (serialRun hk c₀).HaltsAt (3 * m + 1) i ↔
      turnRobot hk m = i ∧ (turnState hk c₀ m).phase i = .idle ∧
        turnHalts (turnState hk c₀ m) i = true := by
  constructor
  · rintro ⟨ht, he, a, cf, hphase, hh⟩
    rw [serialRun_event hk c₀ m 1 (by decide)] at he
    obtain ⟨_, rfl, hi⟩ := turnEvent_compute _ (by decide) he
    rw [(serialRun_states hk c₀ m).2.1, phase_afterLook _ _ hi] at hphase
    cases hphase
    exact ⟨rfl, hi, by simp [turnHalts, ht, hh]⟩
  · rintro ⟨rfl, hi, hh⟩
    simp only [turnHalts, Bool.and_eq_true] at hh
    obtain ⟨ht, hhalt⟩ := hh
    refine ⟨ht, ?_, turnAdv k, (turnState hk c₀ m).seen, ?_, hhalt⟩
    · rw [serialRun_event hk c₀ m 1 (by decide)]
      simp [turnEvent, hi]
    · rw [(serialRun_states hk c₀ m).2.1, phase_afterLook _ _ hi]

private theorem serialRun_phase_succ (m : ℕ) (i : Fin k) :
    (turnState hk c₀ (m + 1)).phase i ≠ .idle ↔
      (turnState hk c₀ m).phase i ≠ .idle ∨ (serialRun hk c₀).HaltsAt (3 * m + 1) i := by
  rw [serialRun_haltsAt]
  change (afterTurn (turnState hk c₀ m) (turnRobot hk m)).phase i ≠ .idle ↔ _
  by_cases hj : i = turnRobot hk m
  · subst i
    by_cases hi : (turnState hk c₀ m).phase (turnRobot hk m) = .idle
    · simp [hi, phase_afterTurn_self _ _ hi]
    · simp [afterTurn_inactive _ _ hi, hi]
  · rw [phase_afterTurn_of_ne _ hj]
    simp [Ne.symm hj]

private theorem serialRun_fair (i : Fin k) (h : ¬ (serialRun hk c₀).Halts i) (T : ℕ) :
    ∃ t ≥ T, (serialRun hk c₀).Completes t i := by
  have hphase (m : ℕ) : (turnState hk c₀ m).phase i = .idle := by
    induction m with
    | zero => rfl
    | succ m ih =>
      by_contra hn
      rcases (serialRun_phase_succ hk c₀ m i).mp hn with hm | hm
      · exact hm ih
      · exact h ⟨3 * m + 1, hm⟩
  let m := i.val + T * k
  have hi : turnRobot hk m = i := by
    apply Fin.ext
    change (i.val + T * k) % k = i.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hm : T ≤ m := le_trans (by simpa using Nat.mul_le_mul_left T hk) (Nat.le_add_left _ _)
  have hh : turnHalts (turnState hk c₀ m) i = false := by
    cases he : turnHalts (turnState hk c₀ m) i
    · rfl
    · exact False.elim (h ⟨3 * m + 1, (serialRun_haltsAt hk c₀ m i).mpr ⟨hi, hphase m, he⟩⟩)
  refine ⟨3 * m + 2, by omega, ?_, ?_⟩
  · rw [serialRun_event hk c₀ m 2 (by decide), hi]
    simp [turnEvent, hphase m, hh]
  · rw [(serialRun_states hk c₀ m).2.2, hi]
    exact phase_afterCompute _ _ (hphase m)

private theorem serialRun_stops (i : Fin k) (t : ℕ) (h : (serialRun hk c₀).HaltsAt t i)
    (t' : ℕ) (ht' : t < t') : ((serialRun hk c₀).ev t').robot ≠ some i := by
  let m := t / 3
  let m' := t' / 3
  have hslot : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have ht : t = 3 * m + t % 3 := by dsimp [m]; omega
  have hcompute := h.2.1
  rw [ht, serialRun_event hk c₀ m _ hslot] at hcompute
  have hmod : t % 3 = 1 := (turnEvent_compute _ hslot hcompute).1
  have ht1 : t = 3 * m + 1 := by omega
  rw [ht1] at h
  have ht'eq : t' = 3 * m' + t' % 3 := by dsimp [m']; omega
  have hslot' : t' % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [ht'eq, serialRun_event hk c₀ m' _ hslot']
  by_cases heq : m' = m
  · have hslot2 : t' % 3 = 2 := by omega
    obtain ⟨hi, hphase, hh⟩ := (serialRun_haltsAt hk c₀ m i).mp h
    rw [heq, hi, hslot2]
    simp [turnEvent, hphase, hh, Ev.robot]
  · have hle : m + 1 ≤ m' := by omega
    have hinactive (n : ℕ) (hn : m + 1 ≤ n) : (turnState hk c₀ n).phase i ≠ .idle := by
      induction hn with
      | refl => exact (serialRun_phase_succ hk c₀ m i).mpr (Or.inr h)
      | step _ ih => exact (serialRun_phase_succ hk c₀ _ i).mpr (Or.inl ih)
    intro he
    obtain ⟨hi, hp⟩ := turnEvent_robot _ hslot' he
    rw [hi] at hp
    exact hinactive m' hle hp

end SerialRun

private theorem turn_frames (X : Compose.Parts)
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) (h : ∀ t, adv t = turnAdv k) :
    X.framesOkRun axes alg adv := by
  apply PlaneUnit.withUnit_intro
  · apply Assumptions.Model.FramePersistence.guard_intro
    · intro t i
      rw [h t]
      change compassFrame.similarity ∈ X.frames.group.frames
      have hidentity : compassFrame.similarity = 1 := rfl
      rw [hidentity]
      exact X.frames.group.frames.one_mem
    · intro t i
      rw [h t, h 0]
  · apply PlaneUnit.holds_of_one
    intro t i
    rw [h t]
    rfl

/-- Every initial configuration of a plane program admits a fault-free ASYNC event run.
Every robot that never terminates completes infinitely many cycles. -/
theorem exists_admitted_eventRun_core (X : Compose.Parts)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ∃ (r : PlaneEventRun axes alg) (d : PlaneEventCrash r),
      X.eventAdmittedCore axes c₀ r d ∧ d.crashed = ∅ := by
  by_cases hk : 0 < k
  · let r := serialRun hk c₀
    let d : PlaneEventCrash r := ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩
    exact ⟨r, d, ⟨rfl, turn_frames X r.adv (fun _ => rfl), AtMostFaulty.empty _,
      fun i _ => serialRun_fair hk c₀ i, serialRun_stops hk c₀⟩, rfl⟩
  · have hz : k = 0 := by omega
    subst k
    let r : PlaneEventRun axes alg := ⟨c₀, fun _ => .idle, fun _ => turnAdv 0⟩
    let d : PlaneEventCrash r := ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩
    exact ⟨r, d, ⟨rfl, turn_frames X r.adv (fun _ => rfl), AtMostFaulty.empty _,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, rfl⟩

/-- Every initial configuration of a plane program admits a fault-free ASYNC event run, for parts
whose scheduler sets no event-run constraint (every scheduler but `kAsync`, hub task 368). -/
theorem exists_admitted_eventRun (X : Compose.Parts)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (hev : X.scheduler.eventRun = none := by rfl) :
    ∃ (r : PlaneEventRun axes alg) (d : PlaneEventCrash r),
      X.eventAdmitted axes c₀ r d ∧ d.crashed = ∅ := by
  simp only [X.eventAdmitted_of_none hev]
  exact exists_admitted_eventRun_core X c₀

end

end MobilityMatters.Assemble.Plane
