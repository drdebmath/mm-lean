module

public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.Uniform
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal

@[expose] public section

/-!
# Irreversible termination in the plane

| Source | Lean reading | Status |
| --- | --- | --- |
| Di Luna et al. [DiLuna2017Mutual], §§1.2 and 7, p. 55 n. 1 | `PlaneRun.HaltsAtRound`, `PlaneRun.HaltAdmitted`, `PlaneRun.GoalHalting` | DEFINED |
| Sharma et al. [Sharma2015Optimal], §3 pp. 203–204 and Thm. 6 p. 207 | `PlaneRun.HaltedBy.frozen`, `PlaneRun.goalHalting_iff` | PROVED (engine properties) |
| Di Luna et al., §1.2, ASYNC | `PlaneEventRun.HaltedBy`, `PlaneEventRun.GoalHalting` | DEFINED |
| Q1 ruling (halting Compute stays) | `PlaneAlgo.normalizeHalt_eq_of_stays`, `normalizeHalt_idem`, `normalizeHalt_runs`, `Compose.Parts.haltReadings_normalize` | PROVED (engine properties) |
| Halt-aware ASYNC epochs | `PlaneEventRun.epochOn_of_allHaltedBy`, `PlaneEventRun.epochsOn_of_allHaltedBy`, `PlaneEventRun.compute_of_moving` | PROVED (engine properties) |
| Brief item 4, routed round variant (FSYNC/SSYNC) | `Compose.haltIdle_solves_round`, `Compose.nonhaltIdle_not_goal_round` | PROVED (sanity at `modelOfHalt` of `Parts.haltReadings`) |
| Brief item 4, routed ASYNC event variant | `Compose.haltIdle_solves_event`, `Compose.nonhaltIdle_not_goal_event` | PROVED (sanity at `modelOfHalt` of `Parts.haltReadings`) |
| Bose2021Opaque terminating pattern formation (#307 C5) | — | NOT STATED here: separate gated task #1480 |

Downstream migration (after the generator 2b, not in this file): the solver/upper proofs over
`model_<v>` of the six routed variants must be redone over `composeHaltT` (their programs must
halt): `Survey/MutualVisibility/Rows/FstaSsync/{PairSafety,Solver}`,
`Rows/LightsAsyncOneAxis/Poudel2021FaultTolerant/{Program,Solver}`,
`Rows/LightsAsyncOneAxis/Sharma2015Optimal/Solver`, `Rows/LightsAsyncTime/Sharma2015Optimal/Program`,
`Rows/LightsAsyncTime/{Sharma2017Logarithmic,Sharma2021Constant}/Solver`,
`Rows/LightsFsyncChirality/Vaidyanathan2015Log/Solver`,
`Rows/LightsSsyncNonrigid/Sharma2015Optimal/Solver`, `TeamShapes`, `TeamTwo`, and `Proofs.lean`.

The halt flag belongs to the run and is absent from the robot's light and view. The
halting Compute may set the final light while the robot stays at its position. The
robot has no subsequent activation. A fault witness supplies the set of correct robots
when fairness and termination are read for a faulty variant. The point-robot mutual
visibility sanity checks use the family's collision predicate at the engine's sampled
configurations.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Plane

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

noncomputable section

/-- The point a robot occupies, in the coordinates of its Look. -/
def planeViewOwn {d : Multiplicity} {c n : ℕ} :
    (a : LightAccess) → planeView d a c n → P
  | .none, v => v.own
  | .own, v => v.own
  | .others, v => v.own
  | .both, v => v.own

/-- Halting Compute outputs the robot's own position as its destination. -/
def PlaneAlgo.HaltStays (alg : PlaneAlgo axes k) : Prop :=
  ∀ v, alg.halt v = true → (alg.compute v).2.2 = planeViewOwn axes.memory.access v

/-- Normalise the destination on halt, retaining the state, light and halt decision. -/
def PlaneAlgo.normalizeHalt (alg : PlaneAlgo axes k) : PlaneAlgo axes k :=
  { alg with
    compute := fun v =>
      let out := alg.compute v
      (out.1, out.2.1, if alg.halt v then planeViewOwn axes.memory.access v else out.2.2) }

theorem PlaneAlgo.normalizeHalt_stays (alg : PlaneAlgo axes k) : alg.normalizeHalt.HaltStays := by
  intro v hv
  change alg.halt v = true at hv
  simp [PlaneAlgo.normalizeHalt, hv]

theorem PlaneAlgo.normalizeHalt_compute_of_false (alg : PlaneAlgo axes k)
    (v : planeView axes.multiplicity.level axes.memory.access alg.c k)
    (hv : alg.halt v = false) : alg.normalizeHalt.compute v = alg.compute v := by
  simp [PlaneAlgo.normalizeHalt, hv]

/-- The view on which the active robot computes in this round. -/
def PlaneRun.roundView (e : PlaneRun axes alg) (t : ℕ) (i : Fin k) :
    planeView axes.multiplicity.level axes.memory.access alg.c k :=
  planeSnapshot.view axes.memory.access
    ((PlaneAlgo.system axes alg).look (e.adv t) (fun j => (e.conf t j).1) i)

theorem PlaneRun.roundView_own (e : PlaneRun axes alg) (t : ℕ) (i : Fin k) :
    planeViewOwn axes.memory.access (e.roundView t i) = ((e.adv t).frames i).toLocal (e.conf t i).1.1 := by
  obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
    faults, faultBudget, algorithm, ids, crashAllButOne⟩ := axes
  cases memory <;> cases opacity <;> rfl

private theorem move_to_own (e : PlaneRun axes alg) (t : ℕ) (i : Fin k) :
    (PlaneAlgo.system axes alg).move (e.adv t) (fun j => (e.conf t j).1) i
      (planeViewOwn axes.memory.access (e.roundView t i)) = (e.conf t i).1.1 := by
  rw [e.roundView_own]
  change planeMove axes.movement.movement (e.adv t) (fun j => (e.conf t j).1) i
    (((e.adv t).frames i).toLocal (e.conf t i).1.1) = (e.conf t i).1.1
  cases axes.movement.movement with
  | rigid => exact Frame.toGlobal_toLocal _ _
  | nonRigid δ =>
      let p : P := (e.conf t i).1.1
      let a : PlaneAdv k := e.adv t
      change stopPoint p ((a.frames i).toGlobal ((a.frames i).toLocal p)) (a.travel i) δ = p
      rw [Frame.toGlobal_toLocal]
      unfold stopPoint
      split_ifs <;> simp

/-- Robot `i` halts in round `t` if its eligible Compute issues the halt command. -/
def PlaneRun.HaltsAtRound (e : PlaneRun axes alg) (C : Set (Fin k)) (t : ℕ) (i : Fin k) : Prop :=
  axes.terminate = true ∧ i ∈ C ∧ i ∈ e.sched t ∧ alg.halt (e.roundView t i) = true

/-- The absorbing halt flag at the beginning of round `T`. -/
def PlaneRun.HaltedBy (e : PlaneRun axes alg) (C : Set (Fin k)) (T : ℕ) (i : Fin k) : Prop :=
  ∃ t < T, e.HaltsAtRound C t i

theorem PlaneRun.HaltedBy.mono {e : PlaneRun axes alg} {C : Set (Fin k)} {s t : ℕ} {i : Fin k}
    (h : e.HaltedBy C s i) (hst : s ≤ t) : e.HaltedBy C t i := by
  obtain ⟨u, hu, hhalt⟩ := h
  exact ⟨u, hu.trans_le hst, hhalt⟩

/-- Synchrony and fairness on correct robots, before their halting Compute.
With every correct robot halted, the rule permits empty rounds. -/
structure PlaneRun.HaltAdmitted (e : PlaneRun axes alg) (C : Set (Fin k)) : Prop where
  inactive : ∀ t i, e.HaltedBy C t i → i ∉ e.sched t
  fair : ∀ i ∈ C, (¬ ∃ t, e.HaltsAtRound C t i) → ∀ T, ∃ t ≥ T, i ∈ e.sched t
  synchrony : match axes.scheduler with
    | .fsync => ∀ t i, i ∈ C → ¬ e.HaltedBy C t i → i ∈ e.sched t
    | .ssync => ∀ t, (∃ i ∈ C, ¬ e.HaltedBy C t i) → ∃ i ∈ C, i ∈ e.sched t
    | _ => False

/-- After the halting Compute, the whole local configuration, including the light, is frozen. -/
theorem PlaneRun.HaltedBy.frozen {e : PlaneRun axes alg} {C : Set (Fin k)} {s t : ℕ} {i : Fin k}
    (h : e.HaltedBy C s i) (hadm : e.HaltAdmitted C)
    (hstep : ∀ t, e.FollowsStep t i) (hst : s ≤ t) : e.conf t i = e.conf s i := by
  induction hst with
  | refl => rfl
  | @step t hst ih =>
      exact (RelaxedExecution.inactive_unchanged (hstep t)
        (hadm.inactive t i (h.mono hst))).trans ih

/-- The halting Compute writes the final light while retaining the position. -/
theorem PlaneRun.HaltsAtRound.stays {e : PlaneRun axes alg} {C : Set (Fin k)} {t : ℕ} {i : Fin k}
    (h : e.HaltsAtRound C t i) (hstays : alg.HaltStays) (hstep : e.FollowsStep t i) :
    (e.conf (t + 1) i).1.1 = (e.conf t i).1.1 := by
  have heq := congrArg (fun c => c.1.1) hstep
  rw [step_active_position _ _ _ _ _ h.2.2.1] at heq
  change (e.conf (t + 1) i).1.1 =
    (PlaneAlgo.system axes alg).move (e.adv t) (fun j => (e.conf t j).1) i
      (alg.compute (e.roundView t i)).2.2 at heq
  simpa only [hstays _ h.2.2.2, move_to_own] using heq

/-- Fault-free FSYNC is recovered when the halt command is disabled. -/
theorem PlaneRun.haltAdmitted_fsync_iff (e : PlaneRun axes alg)
    (hs : axes.scheduler = .fsync) (hh : axes.terminate = false) :
    e.HaltAdmitted Set.univ ↔ IsFSync e.sched := by
  have hby : ∀ t i, ¬ e.HaltedBy Set.univ t i := fun _ _ ⟨_, _, h⟩ =>
    Bool.false_ne_true (hh.symm.trans h.1)
  constructor
  · intro h t
    have hsched := h.synchrony
    rw [hs] at hsched
    exact Set.eq_univ_of_forall fun i => hsched t i (Set.mem_univ i) (hby t i)
  · intro h
    refine ⟨fun t i hi => (hby t i hi).elim, fun i _ _ t => ⟨t, le_rfl, ?_⟩, ?_⟩
    · rw [h t]; exact Set.mem_univ i
    · rw [hs]
      intro t i _ _
      rw [h t]; exact Set.mem_univ i

/-- Fault-free SSYNC is recovered on a nonempty team when the halt command is disabled. -/
theorem PlaneRun.haltAdmitted_ssync_iff (e : PlaneRun axes alg)
    (hs : axes.scheduler = .ssync) (hh : axes.terminate = false) (hk : 0 < k) :
    e.HaltAdmitted Set.univ ↔ IsSSync e.sched := by
  have hby : ∀ t i, ¬ e.HaltedBy Set.univ t i := fun _ _ ⟨_, _, h⟩ =>
    Bool.false_ne_true (hh.symm.trans h.1)
  constructor
  · intro h
    have hsched := h.synchrony
    rw [hs] at hsched
    refine ⟨fun t => ?_, fun i => h.fair i (Set.mem_univ i) (fun ⟨_, ha⟩ => Bool.false_ne_true (hh.symm.trans ha.1))⟩
    let i : Fin k := ⟨0, hk⟩
    obtain ⟨j, _, hj⟩ := hsched t ⟨i, Set.mem_univ i, hby t i⟩
    exact ⟨j, hj⟩
  · intro h
    refine ⟨fun t i hi => (hby t i hi).elim, fun i _ _ => h.2 i, ?_⟩
    rw [hs]
    intro t _
    obtain ⟨i, hi⟩ := h.1 t
    exact ⟨i, Set.mem_univ i, hi⟩

/-- An epoch in `[s, u)` activates every correct robot that has yet to halt by `u`. -/
def PlaneRun.HaltEpochOn (e : PlaneRun axes alg) (C : Set (Fin k)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i ∈ C, e.HaltedBy C u i ∨ ∃ t, s ≤ t ∧ t < u ∧ i ∈ e.sched t

/-- Consecutive epochs on the correct robots, with stuttering after everyone has halted. -/
def PlaneRun.HaltEpochsOn (e : PlaneRun axes alg) (C : Set (Fin k)) : ℕ → ℕ → ℕ → Prop
  | 0, s, u => s ≤ u
  | m + 1, s, u => ∃ t, e.HaltEpochOn C s t ∧ e.HaltEpochsOn C m t u

/-- A common round by which every correct robot has halted. -/
def PlaneRun.AllHaltedBy (e : PlaneRun axes alg) (C : Set (Fin k)) (T : ℕ) : Prop :=
  ∀ i ∈ C, e.HaltedBy C T i

theorem PlaneRun.allHaltedBy_of_forall {e : PlaneRun axes alg} {C : Set (Fin k)}
    (h : ∀ i ∈ C, ∃ t, e.HaltsAtRound C t i) : ∃ T, e.AllHaltedBy C T := by
  classical
  let time (i : Fin k) := if hi : i ∈ C then Classical.choose (h i hi) else 0
  refine ⟨Finset.univ.sup time + 1, fun i hi => ⟨time i, ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  · simpa [time, hi] using Classical.choose_spec (h i hi)

/-- Event cutoffs count a halting Compute strictly before the cutoff. -/
def PlaneEventRun.HaltedBy (r : PlaneEventRun axes alg) (T : ℕ) (i : Fin k) : Prop :=
  ∃ t < T, r.HaltsAt t i

def PlaneEventRun.AllHaltedBy (r : PlaneEventRun axes alg) (C : Set (Fin k)) (T : ℕ) : Prop :=
  ∀ i ∈ C, r.HaltedBy T i

/-- Position trace of a round run. -/
def PlaneRun.positions (e : PlaneRun axes alg) : ℕ → Config k := fun t i => (e.conf t i).1.1

/-- Fault-free point mutual visibility with an explicit halting Compute for every robot. -/
def PlaneRun.GoalHalting (e : PlaneRun axes alg) : Prop :=
  (∀ t, Function.Injective (e.positions t)) ∧
    ∃ T, e.AllHaltedBy Set.univ T ∧ Survey.MutualVisibility.AllSeeEachOther (e.positions T)

/-- Event counterpart, reading stillness and collision freedom from the point-robot goal. -/
def PlaneEventRun.GoalHalting (r : PlaneEventRun axes alg) : Prop :=
  Survey.MutualVisibility.GoalTerminating r.posAt ∧ ∃ T, r.AllHaltedBy Set.univ T

/-- On admitted fault-free runs, the absorbing halt entails the old positional stopping
condition, and the positional goal can be combined with halt at a common cutoff. -/
theorem PlaneRun.goalHalting_iff (e : PlaneRun axes alg)
    (hadm : e.HaltAdmitted Set.univ) (hstep : NoFaults e) :
    e.GoalHalting ↔ Survey.MutualVisibility.GoalTerminating e.positions ∧
      ∃ T, e.AllHaltedBy Set.univ T := by
  constructor
  · rintro ⟨hfree, T, hhalt, hsee⟩
    refine ⟨⟨hfree, T, fun i t ht => ?_, hsee⟩, ⟨T, hhalt⟩⟩
    exact congrArg (fun c => c.1.1)
      ((hhalt i (Set.mem_univ i)).frozen hadm (fun s => hstep s i) ht)
  · rintro ⟨⟨hfree, s, hstop, hsee⟩, t, hhalt⟩
    refine ⟨hfree, max s t, fun i hi => (hhalt i hi).mono (le_max_right s t), ?_⟩
    have hpos : e.positions (max s t) = e.positions s :=
      funext fun i => hstop i _ (le_max_left s t)
    rw [hpos]
    exact hsee

/-- The one-colour idle program, with a selectable halt command for the two sanity checks. -/
def idleAlgoWithHalt (axes : PlaneAxes) (k : ℕ) (halt : Bool) : PlaneAlgo axes k :=
  { idlePlaneAlgo axes k with halt := fun _ => halt }

theorem idleAlgoWithHalt_stays (axes : PlaneAxes) (k : ℕ) (halt : Bool) :
    (idleAlgoWithHalt axes k halt).HaltStays := by
  intro v _
  obtain ⟨body, scheduler, memory⟩ := axes
  cases memory <;> rfl

private theorem idle_positions {halt : Bool} (e : PlaneRun axes (idleAlgoWithHalt axes k halt))
    (hstep : NoFaults e) (t : ℕ) : e.positions t = e.positions 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      funext i
      by_cases hi : i ∈ e.sched t
      · have heq := congrArg (fun c => c.1.1) (hstep t i)
        rw [step_active_position _ _ _ _ _ hi] at heq
        change e.positions (t + 1) i = (PlaneAlgo.system axes _).move (e.adv t)
          (fun j => (e.conf t j).1) i ((idleAlgoWithHalt axes k halt).compute (e.roundView t i)).2.2 at heq
        have hstay : ((idleAlgoWithHalt axes k halt).compute (e.roundView t i)).2.2 =
            (planeViewOwn axes.memory.access (e.roundView t i)) := by
          obtain ⟨body, scheduler, memory⟩ := axes
          cases memory <;> rfl
        change e.positions (t + 1) i = (e.conf t i).1.1
        simpa only [hstay, move_to_own] using heq
      · exact congrArg (fun c => c.1.1) (RelaxedExecution.inactive_unchanged (hstep t i) hi)

/-- Every fault-free FSYNC or SSYNC run of halting idle at distinct points on a team
of two reaches collision-free mutual visibility with both robots halted. -/
theorem halting_idle_goal {axes : PlaneAxes} (e : PlaneRun axes (idleAlgoWithHalt axes 2 true))
    (henabled : axes.terminate = true) (hadm : e.HaltAdmitted Set.univ) (hstep : NoFaults e)
    (hdistinct : Function.Injective (e.positions 0)) : e.GoalHalting := by
  obtain ⟨T, hT⟩ := PlaneRun.allHaltedBy_of_forall (C := Set.univ) (e := e) (by
    intro i hi
    by_contra hn
    obtain ⟨t, _, ha⟩ := hadm.fair i hi hn 0
    exact hn ⟨t, henabled, hi, ha, rfl⟩)
  have htwo : e.positions 0 =
      Survey.MutualVisibility.twoRobots (e.positions 0 0) (e.positions 0 1) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨fun t => by simpa only [idle_positions e hstep t] using hdistinct, T, hT, ?_⟩
  rw [idle_positions e hstep T, htwo]
  exact Survey.MutualVisibility.twoRobots_seeEachOther

/-- The same idle movement without the halt command gives positional stopping but cannot
give explicit termination on a team of two. -/
theorem nonhalting_idle_goal {axes : PlaneAxes} (e : PlaneRun axes (idleAlgoWithHalt axes 2 false))
    (hstep : NoFaults e) (hdistinct : Function.Injective (e.positions 0)) :
    Survey.MutualVisibility.GoalTerminating e.positions ∧ ¬ e.GoalHalting := by
  have htwo : e.positions 0 =
      Survey.MutualVisibility.twoRobots (e.positions 0 0) (e.positions 0 1) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨fun t => by simpa only [idle_positions e hstep t] using hdistinct, 0,
    fun i t _ => congrFun (idle_positions e hstep t) i, ?_⟩, ?_⟩
  · rw [htwo]
    exact Survey.MutualVisibility.twoRobots_seeEachOther
  · rintro ⟨_, T, hT, _⟩
    obtain ⟨t, _, ht⟩ := hT 0 (Set.mem_univ 0)
    exact Bool.false_ne_true ht.2.2.2


/-- A witness schedule for the halting idle program: all robots are active once, then
the execution has no further activation. The same schedule works in FSYNC and SSYNC. -/
def haltingIdleRun (axes : PlaneAxes) {k : ℕ} (pos : Config k) (adv : ℕ → PlaneAdv k) :
    PlaneRun axes (idleAlgoWithHalt axes k true) :=
  let sys := PlaneAlgo.system axes (idleAlgoWithHalt axes k true)
  let alg := PlaneAlgo.algorithm axes (idleAlgoWithHalt axes k true)
  let sched : RoundSchedule (Fin k) := fun t => if t = 0 then Set.univ else ∅
  let conf := Nat.rec (initialConfiguration sys alg pos)
    (fun t c => step sys alg (sched t) (adv t) c)
  ⟨conf, sched, adv⟩

theorem haltingIdleRun_noFaults (axes : PlaneAxes) {k : ℕ} (pos : Config k) (adv : ℕ → PlaneAdv k) :
    NoFaults (haltingIdleRun axes pos adv) :=
  fun _ _ => rfl

theorem haltingIdleRun_admitted (axes : PlaneAxes) {k : ℕ} (pos : Config k)
    (adv : ℕ → PlaneAdv k) (hs : axes.scheduler = .fsync ∨ axes.scheduler = .ssync)
    (hh : axes.terminate = true) :
    (haltingIdleRun axes pos adv).HaltAdmitted Set.univ := by
  let e := haltingIdleRun axes pos adv
  change e.HaltAdmitted Set.univ
  have hfirst (i : Fin k) : e.HaltsAtRound Set.univ 0 i := by
    refine ⟨hh, Set.mem_univ i, ?_, rfl⟩
    change i ∈ (if 0 = 0 then Set.univ else ∅)
    exact Set.mem_univ i
  have hzero (i : Fin k) : i ∈ e.sched 0 := (hfirst i).2.2.1
  refine ⟨?_, fun i _ hn => (hn ⟨0, hfirst i⟩).elim, ?_⟩
  · intro t i h
    obtain ⟨s, hlt, _⟩ := h
    have ht : t ≠ 0 := by omega
    change i ∉ (if t = 0 then Set.univ else ∅)
    simp [ht]
  · rcases hs with hs | hs
    · rw [hs]
      intro t i _ hn
      by_cases ht : t = 0
      · simpa [ht] using hzero i
      · exact (hn ⟨0, Nat.pos_of_ne_zero ht, hfirst i⟩).elim
    · rw [hs]
      rintro t ⟨i, hi, hn⟩
      by_cases ht : t = 0
      · exact ⟨i, hi, by simpa [ht] using hzero i⟩
      · exact (hn ⟨0, Nat.pos_of_ne_zero ht, hfirst i⟩).elim

/-- A concrete admitted halting run reaches the goal from any distinct team of two,
for any plane adversary choices. -/
theorem haltingIdleRun_goal (axes : PlaneAxes) (pos : Config 2) (adv : ℕ → PlaneAdv 2)
    (hs : axes.scheduler = .fsync ∨ axes.scheduler = .ssync) (hh : axes.terminate = true)
    (hpos : Function.Injective pos) : (haltingIdleRun axes pos adv).GoalHalting :=
  halting_idle_goal _ hh (haltingIdleRun_admitted axes pos adv hs hh)
    (haltingIdleRun_noFaults axes pos adv) hpos

/-- The idle program's halting Compute (if any) does not move. -/
theorem idlePlaneAlgo_haltStays (axes : PlaneAxes) (k : ℕ) : (idlePlaneAlgo axes k).HaltStays := by
  intro v _
  obtain ⟨body, scheduler, memory⟩ := axes
  cases memory <;> rfl

/-! ### The normalisation preserves admitted programs (Q1 ruling, 28 Nov 2026) -/

/-- On a program whose halting Compute already stays put (every program admitted by the
halt-aware readings), the normalisation is the identity: the program and its normal form have
the same round runs, event runs, admission and goal. -/
theorem PlaneAlgo.normalizeHalt_eq_of_stays (alg : PlaneAlgo axes k) (h : alg.HaltStays) :
    alg.normalizeHalt = alg := by
  have hc : alg.normalizeHalt.compute = alg.compute := by
    funext v
    change ((alg.compute v).1, (alg.compute v).2.1,
      if alg.halt v then planeViewOwn axes.memory.access v else (alg.compute v).2.2) =
        alg.compute v
    by_cases hv : alg.halt v = true
    · simp only [hv, ↓reduceIte]
      exact Prod.ext rfl (Prod.ext rfl (h v hv).symm)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
  calc alg.normalizeHalt = { alg with compute := alg.normalizeHalt.compute } := rfl
    _ = { alg with compute := alg.compute } := by rw [hc]
    _ = alg := rfl

/-- The normal form is a fixed point of the normalisation. -/
theorem PlaneAlgo.normalizeHalt_idem (alg : PlaneAlgo axes k) :
    alg.normalizeHalt.normalizeHalt = alg.normalizeHalt :=
  alg.normalizeHalt.normalizeHalt_eq_of_stays alg.normalizeHalt_stays

/-- The round runs of an admitted program and of its normal form are the same type of runs. -/
theorem PlaneAlgo.normalizeHalt_runs (alg : PlaneAlgo axes k) (h : alg.HaltStays) :
    PlaneRun axes alg.normalizeHalt = PlaneRun axes alg := by
  rw [alg.normalizeHalt_eq_of_stays h]

/-! ### Halting in the event runs -/

/-- A robot that is moving at time `t` has computed earlier: some event `s < t` was its
*Compute*, on a snapshot it held. -/
theorem PlaneEventRun.compute_of_moving (r : PlaneEventRun axes alg) (i : Fin k) :
    ∀ t y, (r.state t).phase i = .moving y →
      ∃ s < t, r.ev s = .compute i ∧ ∃ a cf, (r.state s).phase i = .looked a cf := by
  intro t
  induction t with
  | zero => intro y h; simp [PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro y h
    by_cases hm : ∃ y', (r.state t).phase i = .moving y'
    · obtain ⟨y', hy'⟩ := hm
      obtain ⟨s, hs, hrest⟩ := ih y' hy'
      exact ⟨s, Nat.lt_succ_of_lt hs, hrest⟩
    · simp only [not_exists] at hm
      simp only [PlaneEvents.ERun.state] at h
      generalize hev : r.ev t = ev at h
      cases ev with
      | idle => exact absurd h (hm y)
      | look j =>
        simp only [PlaneEvents.EState.run] at h
        split at h
        · by_cases hij : i = j
          · subst hij; simp at h
          · simp only [Function.update_of_ne hij] at h; exact absurd h (hm y)
        · exact absurd h (hm y)
      | compute j =>
        simp only [PlaneEvents.EState.run] at h
        split at h
        · rename_i a cf hph
          by_cases hij : i = j
          · subst hij; exact ⟨t, Nat.lt_succ_self t, hev, a, cf, hph⟩
          · simp only [Function.update_of_ne hij] at h; exact absurd h (hm y)
        · exact absurd h (hm y)
      | progress j q =>
        simp only [PlaneEvents.EState.run] at h
        split at h <;> (try split at h) <;> exact absurd h (hm y)
      | arrive j =>
        simp only [PlaneEvents.EState.run] at h
        split at h
        · by_cases hij : i = j
          · subst hij; simp at h
          · simp only [Function.update_of_ne hij] at h; exact absurd h (hm y)
        · exact absurd h (hm y)

theorem PlaneEventRun.HaltedBy.mono {r : PlaneEventRun axes alg} {s t : ℕ} {i : Fin k}
    (h : r.HaltedBy s i) (hst : s ≤ t) : r.HaltedBy t i := by
  obtain ⟨u, hu, hh⟩ := h
  exact ⟨u, hu.trans_le hst, hh⟩

/-- A common cutoff by which every robot of `C` that terminates has terminated. -/
theorem PlaneEventRun.allHaltedBy_of_forall {r : PlaneEventRun axes alg} {C : Set (Fin k)}
    (h : ∀ i ∈ C, r.Halts i) : ∃ T, r.AllHaltedBy C T := by
  classical
  let time (i : Fin k) := if hi : i ∈ C then Classical.choose (h i hi) else 0
  refine ⟨Finset.univ.sup time + 1, fun i hi => ⟨time i, ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  · simpa [time, hi] using Classical.choose_spec (h i hi)

/-- **Halt-aware epochs of the event branch.** `PlaneEventRun.EpochOn` excuses a robot that
has halted before the end of the epoch: once every robot of `C` has halted, every interval is an
epoch. -/
theorem PlaneEventRun.epochOn_of_allHaltedBy {r : PlaneEventRun axes alg} {C : Set (Fin k)}
    {s u : ℕ} (hsu : s ≤ u) (h : r.AllHaltedBy C u) : r.EpochOn C s u :=
  ⟨hsu, fun i hi => Or.inl (h i hi)⟩

/-- After every robot of `C` has halted, an all-halted run stutters through any number of
epochs, so a time bound in `EpochsOn` epochs is never blocked by halted robots. -/
theorem PlaneEventRun.epochsOn_of_allHaltedBy {r : PlaneEventRun axes alg} {C : Set (Fin k)} :
    ∀ (m : ℕ) {u : ℕ}, r.AllHaltedBy C u → ∀ T, u ≤ T → r.EpochsOn C m u T := by
  intro m
  induction m with
  | zero => intro u _ T hT; exact hT
  | succ m ih =>
    intro u h T hT
    have hT' : r.AllHaltedBy C T := fun i hi => (h i hi).mono hT
    exact ⟨T, PlaneEventRun.epochOn_of_allHaltedBy hT hT', ih hT' T le_rfl⟩

end

end MobilityMatters.Assemble.Plane

/-! ## The halt-aware readings and builder (hub task 1405)

A variant whose sources terminate explicitly is built with `composeHaltT` instead of `composeT`
(selected by the generator). The halt-aware readings are the parts' readings with four changes:

* admissible programs also satisfy `PlaneAlgo.HaltStays` (the halting Compute does not move;
  `PlaneAlgo.normalizeHalt` puts any program in that form);
* in FSYNC and SSYNC round runs the scheduler reading is `PlaneRun.HaltAdmitted Set.univ`: a halted
  robot is never activated again, fairness and synchrony bind the robots that have not halted, and
  an all-halted run may stutter (the round reading is fault-free: the generator routes the halt
  only to fault-free round variants; other schedulers keep the parts' round reading);
* the round goal adds `PlaneRun.AllHaltedBy Set.univ T` for some `T` (from `T` on, for the
  time bound); round time is counted in `PlaneRun.HaltEpochsOn` epochs, which excuse halted robots;
* the event goal adds that every correct robot (outside the crash witness `d.crashed` shared with
  the admission) halts strictly before some cutoff (`PlaneEventRun.AllHaltedBy`).

The parts' readings, `compose`, `composeT` and every statement about them are unchanged. -/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The halt-aware scheduler reading of a round run: `HaltAdmitted` on every robot in FSYNC and
SSYNC, the parts' round reading for the other schedulers. -/
def Parts.haltSched (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) : Prop :=
  match axes.scheduler with
  | .fsync => e.HaltAdmitted Set.univ
  | .ssync => e.HaltAdmitted Set.univ
  | _ => X.scheduler.round e

/-- The halt-aware event branch: the parts' event goal, and every correct robot halts. -/
def Parts.haltEvents (X : Parts) (axes : PlaneAxes) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneEventRun axes (prog.at w.2.pattern), ∃ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
      X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern ∧
      ∃ T, r.AllHaltedBy d.crashedᶜ T
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern ∧
      ∃ T, r.AllHaltedBy d.crashedᶜ T
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      ∀ T, r.EpochsOn d.crashedᶜ m 0 T →
        X.goal.holdsEvFrom X.faults r.posAt d.crashed d.crashAt w.2.pattern T ∧
        r.AllHaltedBy d.crashedᶜ T

/-- The **halt-aware readings of the parts**. -/
def Parts.haltReadings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) : Readings axes :=
  { X.readings axes goal with
    admissible := fun k prog => (X.readings axes goal).admissible k prog ∧
      ∀ F : Multiset P, (prog.at F).HaltStays
    sched := fun _ _ e => X.haltSched axes e
    goalRun := fun _ _ e p => X.goal.holdsRun X.faults e p ∧ ∃ T, e.AllHaltedBy Set.univ T
    goalFrom := fun _ _ e p T => X.goal.holdsRunFrom X.faults e p T ∧ e.AllHaltedBy Set.univ T
    ev := X.haltEvents axes }

/-- Round time bound in halt-aware epochs (halted robots are excused). -/
def HaltTimeBound {axes : PlaneAxes} (R : Readings axes) {k : ℕ} (prog : PlaneProgram axes k)
    (w : PlaneWorld) (m : ℕ) : Prop :=
  ∀ h : w.1 = k, ∀ e : PlaneRun axes (prog.at w.2.pattern), Admitted R prog h w.2 e →
    ∀ T, e.HaltEpochsOn Set.univ m 0 T → R.goalFrom k _ e w.2.pattern T

/-- The model of halt-aware readings: `modelOf` with round time counted by `HaltTimeBound`. -/
def modelOfHalt (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes) : Model :=
  { modelOf axes goal R with
    time := fun alg w => if R.events then leastBound (R.ev.timeBound alg.1 alg.2.1 w.1)
      else leastBound (HaltTimeBound R alg.2.1 w.1)
    timeBounded := fun alg w => if R.events then ∃ m, R.ev.timeBound alg.1 alg.2.1 w.1 m
      else ∃ m, HaltTimeBound R alg.2.1 w.1 m }

/-- The halt-aware model with the team in the instance. -/
noncomputable def modelOfHaltT (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes)
    (hidle : R.AdmitsIdle goal) : Model :=
  (modelOfHalt axes goal R).teamFromInstance (UniformAlgo R goal) (Knowledge.nothing _)
    (uniformRun axes goal R hidle)

/-- The halt-aware readings admit the idle program. -/
theorem Parts.haltAdmitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) : (X.haltReadings axes goal).AdmitsIdle goal :=
  fun k hk => ⟨X.admitsIdle axes goal h k hk, fun _ => idlePlaneAlgo_haltStays axes k⟩

/-- The **halt-aware composed model with the team in the instance** (explicit termination). -/
noncomputable def composeHaltT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) : Model :=
  modelOfHaltT axes goal (X.haltReadings axes goal) (X.haltAdmitsIdle axes goal h)

theorem composeHaltT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) :
    (composeHaltT axes goal X h).assumptions = axesToAssumptions axes goal := rfl

/-- The halt-aware round goal is the parts' goal together with the halt of every robot. -/
theorem Parts.haltReadings_goalRun (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (p : Multiset P) :
    (X.haltReadings axes goal).goalRun k alg e p ↔
      (X.readings axes goal).goalRun k alg e p ∧ ∃ T, e.AllHaltedBy Set.univ T := Iff.rfl

/-- In fault-free FSYNC without the halt command, the halt-aware scheduler reading is the parts'
FSYNC reading. -/
theorem Parts.haltSched_fsync_iff (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (hs : axes.scheduler = .fsync) (hh : axes.terminate = false) :
    X.haltSched axes e ↔ IsFSync e.sched := by
  unfold Parts.haltSched
  rw [hs]
  exact e.haltAdmitted_fsync_iff hs hh

/-! ## Model-level sanity of the halt-aware builder (hub task 1405, ruling of 28 Nov 2026)

The routed mutual-visibility variants are fault-free point-robot variants whose goal is the
family goal at the reading `terminating`; their parts satisfy the hypotheses `hf`, `hg`, `hr`
below by `rfl`. The round branch (`lights`, `lights-ssync-nonrigid`, `lights-fsync-chirality`,
`fsta-ssync`: FSYNC/SSYNC, `events` false) and the event branch (`lights-async-time`,
`lights-async-one-axis`: `events` true) are checked at `modelOfHalt` of `Parts.haltReadings`,
the model `composeHaltT` builds before the team is moved into the instance. -/

/-- The idle program, with or without the halt command, is admitted by the halt-aware readings. -/
theorem Parts.haltAdmissible_idle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) (b : Bool) {k : ℕ} (hk : TeamOk goal.team k) :
    (X.haltReadings axes goal).admissible k (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k b)) :=
  ⟨⟨by rw [h]; exact idlePlaneAlgo_lightConstraint axes k,
    fun _ => X.algorithm.holds_of_stateBlind _ (by intro s s' v; rfl), hk⟩,
    fun _ => idleAlgoWithHalt_stays axes k b⟩

/-- **Round sanity, positive.** In a routed FSYNC/SSYNC variant, the halting idle program solves
the halt-aware model on every world of two robots at distinct points: every admitted round run
meets the family goal and every robot halts. -/
theorem haltIdle_solves_round (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.MutualVisibility.Goal.meaning goal)
    (hr : goal.visibilityReading = .terminating)
    (hs : axes.scheduler = .fsync ∨ axes.scheduler = .ssync) (hterm : axes.terminate = true)
    (hev : ¬ (X.haltReadings axes goal).events)
    (hadm : (X.haltReadings axes goal).admissible 2
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes 2 true)))
    (w : (modelOfHalt axes goal (X.haltReadings axes goal)).World) (hw : w.1.1 = 2)
    (hinj : Function.Injective w.1.2.start) :
    (modelOfHalt axes goal (X.haltReadings axes goal)).Solves
      ⟨2, PlaneProgram.ofAlgo (idleAlgoWithHalt axes 2 true), hadm⟩ w := by
  show _ ∧ _
  refine ⟨hw.symm, ?_⟩
  simp only [hev, ↓reduceIte]
  intro h e h0 hsched _ hfaults
  have hnf : NoFaults e := by
    change X.faults.holds (X.faults.budget axes 2) e at hfaults
    rw [hf] at hfaults
    exact hfaults
  have hadmH : e.HaltAdmitted Set.univ := by
    change X.haltSched axes e at hsched
    unfold Parts.haltSched at hsched
    rcases hs with hs | hs <;> rw [hs] at hsched <;> exact hsched
  have hd : Function.Injective (e.positions 0) := by
    intro i j hij
    change (e.conf 0 i).1.1 = (e.conf 0 j).1.1 at hij
    rw [h0] at hij
    exact Fin.cast_injective h.symm (@hinj (Fin.cast h.symm i) (Fin.cast h.symm j) hij)
  have hgoal := halting_idle_goal (axes := axes) e hterm hadmH hnf hd
  have hgt := (e.goalHalting_iff hadmH hnf).1 hgoal
  change X.goal.holdsRun X.faults e w.1.2.pattern ∧ ∃ T, e.AllHaltedBy Set.univ T
  refine ⟨?_, hgt.2⟩
  rw [hg, hf]
  show mutualVisibilityHolds goal.visibilityReading (fun t i => (e.conf t i).1.1)
  rw [hr]
  exact hgt.1

/-- **Round sanity, negative.** In the round branch, the never-halting idle program meets the
halt-aware goal in no admitted run, on any world with a robot (although it meets the positional
goal: `nonhalting_idle_goal`). -/
theorem nonhaltIdle_not_goal_round (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) {k : ℕ}
    (hk : 0 < k) (hev : ¬ (X.haltReadings axes goal).events)
    (hadm : (X.haltReadings axes goal).admissible k
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false)))
    (w : (modelOfHalt axes goal (X.haltReadings axes goal)).World) :
    ¬ (modelOfHalt axes goal (X.haltReadings axes goal)).goal
      ⟨k, PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false), hadm⟩ w := by
  intro hgoal
  change _ ∧ _ at hgoal
  obtain ⟨_, hgoal⟩ := hgoal
  simp only [hev, ↓reduceIte] at hgoal
  obtain ⟨_, e, -, -, -, -, -, T, hT⟩ := hgoal
  obtain ⟨t, -, ht⟩ := hT ⟨0, hk⟩ (Set.mem_univ _)
  exact Bool.false_ne_true ht.2.2.2

/-- **Event (ASYNC) sanity, positive.** In a routed event variant, the halting idle program solves
the halt-aware model on every world of two robots at distinct points: in every admitted event run
the robots never move, see each other, and every correct robot halts (fairness forces a
*Compute*, which halts). -/
theorem haltIdle_solves_event (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.MutualVisibility.Goal.meaning goal)
    (hr : goal.visibilityReading = .terminating) (hterm : axes.terminate = true)
    (hev : (X.haltReadings axes goal).events)
    (hadm : (X.haltReadings axes goal).admissible 2
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes 2 true)))
    (w : (modelOfHalt axes goal (X.haltReadings axes goal)).World) (hw : w.1.1 = 2)
    (hinj : Function.Injective w.1.2.start) :
    (modelOfHalt axes goal (X.haltReadings axes goal)).Solves
      ⟨2, PlaneProgram.ofAlgo (idleAlgoWithHalt axes 2 true), hadm⟩ w := by
  show _ ∧ _
  refine ⟨hw.symm, ?_⟩
  simp only [hev, ↓reduceIte]
  intro h r d hadmit
  obtain ⟨hc0, -, -, hfair, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmit
  have hpath : ∀ x z, (PlaneEvents.planePaths axes
      ((PlaneProgram.ofAlgo (idleAlgoWithHalt axes 2 true)).at w.1.2.pattern)).on x x z →
        z = x := by
    intro x z hz
    have hz' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := hz
    rw [segment_same] at hz'
    exact hz'
  have hconst : ∀ t, r.posAt t = r.posAt 0 := fun t => funext fun i =>
    ((PlaneEvents.ERun.pos_const r (fun a cf j st => idlePlaneAlgo_stay axes 2 a cf j st)
      hpath t) i).1
  have hd : Function.Injective (r.posAt 0) := by
    intro i j hij
    change (r.c₀ i).1.1 = (r.c₀ j).1.1 at hij
    rw [hc0] at hij
    exact Fin.cast_injective h.symm (@hinj (Fin.cast h.symm i) (Fin.cast h.symm j) hij)
  refine ⟨?_, ?_⟩
  · rw [hg, hf]
    show mutualVisibilityHolds goal.visibilityReading r.posAt
    rw [hr]
    have htwo : r.posAt 0 =
        Survey.MutualVisibility.twoRobots (r.posAt 0 0) (r.posAt 0 1) := by
      funext i
      fin_cases i <;> rfl
    refine ⟨fun t => by rw [hconst t]; exact hd, 0, fun i t _ => congrFun (hconst t) i, ?_⟩
    rw [htwo]
    exact Survey.MutualVisibility.twoRobots_seeEachOther
  · apply PlaneEventRun.allHaltedBy_of_forall
    intro i hi
    by_contra hn
    obtain ⟨t, -, -, y, hy⟩ := hfair i hi hn 0
    obtain ⟨s, -, hs, a, cf, hph⟩ := r.compute_of_moving i t y hy
    exact hn ⟨s, hterm, hs, a, cf, hph, rfl⟩

/-- **Event (ASYNC) sanity, negative.** In a fault-free event variant, the never-halting idle
program meets the halt-aware goal in no admitted event run, on any world with a robot. -/
theorem nonhaltIdle_not_goal_event (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning) {k : ℕ} (hk : 0 < k)
    (hev : (X.haltReadings axes goal).events)
    (hadm : (X.haltReadings axes goal).admissible k
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false)))
    (w : (modelOfHalt axes goal (X.haltReadings axes goal)).World) :
    ¬ (modelOfHalt axes goal (X.haltReadings axes goal)).goal
      ⟨k, PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false), hadm⟩ w := by
  intro hgoal
  change _ ∧ _ at hgoal
  obtain ⟨_, hgoal⟩ := hgoal
  simp only [hev, ↓reduceIte] at hgoal
  obtain ⟨_, r, d, hadmE, -, T, hT⟩ := hgoal
  obtain ⟨-, -, hbud, -, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  rw [hf] at hbud
  have hb : d.crashed.ncard ≤ 0 := hbud.2
  have hempty : d.crashed = ∅ := (Set.ncard_eq_zero hbud.1).1 (Nat.le_zero.1 hb)
  obtain ⟨t, -, -, -, a, cf, -, hh⟩ := hT ⟨0, hk⟩ (by simp [hempty])
  exact Bool.false_ne_true hh

/-- Every program admitted by the halt-aware readings is in normal form: normalising it changes
neither its runs nor the goal it meets. -/
theorem Parts.haltReadings_normalize (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) {k : ℕ}
    {prog : PlaneProgram axes k} (h : (X.haltReadings axes goal).admissible k prog)
    (F : Multiset P) : (prog.at F).normalizeHalt = prog.at F :=
  (prog.at F).normalizeHalt_eq_of_stays (h.2 F)

end

end MobilityMatters.Assemble.Plane.Compose

