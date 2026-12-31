module

public import MobilityMatters.Assemble.Plane.EventCore

@[expose] public section

/-!
# Mobility faults of luminous robots in the plane (hub task #350, leaf component)

[Pramanick2025Mobility] §2: up to `f` robots may, at times the adversary chooses, **lose the
ability to move for ever**: a move in progress ends where the robot is, but the robot keeps its
*Look*, *Compute* and the light the algorithm prescribes, is not told that it is faulty, and stays
visible.  For oblivious robots this is a crash; with lights neither of `crash` and `mobility`
implies the other ([Poudel2021FaultTolerant]: crashed robots that keep changing their lights).

The engine's `EState.run` (Assemble/PlaneEventModel.lean) moves robot `i` on `progress i q` and
`arrive i`; the crash data of `PlaneEventCrash` forbid every event of a crashed robot, which also
freezes its light.  The mobility fault is therefore a **separate effect** `EState.mrun` (contract
approved by the coordinator, 6 Dec 2026): it is `EState.run`, except that for a robot that is
immobile at the time of the event (`faultAt i ≤ t`, `i ∈ faulty`) the event `progress i q` changes
nothing and `arrive i` ends the move (phase `idle`) at the robot's current position.  *Look* and
*Compute* (including the light `paths.write` and the internal state) are those of `EState.run`;
the snapshot a program sees is `sys.look a cf i`, independent of the fault data: **no oracle**.

The fault data are part of the run (`MRun.data`): the adversary chooses the set and the times.
The budget (`faulty` has at most `f` robots) is not a field: it is read from `axes.faultBudget`
when the value `mobility` is routed (coordinator step 2b, not part of this leaf).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| [Pramanick2025Mobility] §2, mobility fault (A) | `MobilityData`, `EState.mrun`, `MRun`, `PlaneMobilityRun` | DEFINITION |
| (A) a faulty robot never moves after its fault | `MRun.immobile` | PROVED |
| (A) only positions differ from the engine: phases, colours, internal states are the program's | `EState.mrun_phase`, `EState.mrun_light`, `EState.mrun_internal`, `EState.mrun_look`, `EState.mrun_compute` | PROVED |
| (A) fault-free sub-reading is the existing engine | `MRun.state_faultFree`, `MRun.pos_faultFree` | PROVED |
| (A) oblivious reading: a faulty robot is seen as a crashed robot (position and colour frozen) | `MRun.seen_frozen` | PROVED (for every system whose light type is a subsingleton) |
| (A) fairness and epochs count every robot, immobile ones included ([Shukla2026BudgetConstrained] §2) | `MRun.Fair`, `MRun.Epoch`, `MRun.EpochsOn`, `PlaneMobilityRun.EpochsOn` | DEFINITION |
| (B) indulgent gathering, [Pramanick2025Mobility] §2 | `MRun.IndulgentGatheredFrom`, `MRun.IndulgentGathering`, `MRun.IndulgentRendezvous` (two robots) | DEFINITION |
| (B) two faulty robots stopped at distinct points make the goal unreachable | `MRun.not_indulgentGathering_of_distinct` | PROVED |
| (B) fault-free: the goal is the engine's gathering goal | `MRun.indulgentGathering_faultFree` | PROVED |
| (C) co-located robots act as one entity, [Pramanick2025Mobility] Thm 1 | `MRun.ColocatedAsOne` | DEFINITION (run constraint; Thm 1's necessity NOT STATED) |
| [Pramanick2025Mobility] Thms 1–5, [Shukla2026BudgetConstrained] Thm 1 | — | NOT STATED here (rows bound at step 2b) |

Limits.  `ColocatedAsOne` constrains snapshots and destinations that co-located robots hold at
the same time; it does not order their *Look* events.  The oblivious comparison `seen_frozen` is
robot-wise (what the others see of a faulty robot); a run-level simulation of a crash run by a
mobility run is not proved.  The Shukla layer (beacon `P*`, budget `B_i` debited by distance,
asymmetric goal, continuous collision safety) is a follow-up task (coordinator ruling 6 Dec 2026).
-/

namespace MobilityMatters.Assemble.PlaneEvents

open Classical
open MobilityMatters.Common

set_option linter.unusedSectionVars false

variable {n : ℕ} {sys : System (Fin n)} {S : Type*}

/-- The **mobility-fault data** of a run: the robots that become immobile and the time at which
each of them does (chosen by the adversary). -/
structure MobilityData (n : ℕ) where
  /-- the robots that lose their mobility -/
  faulty : Set (Fin n)
  /-- the time from which a faulty robot cannot move -/
  faultAt : Fin n → ℕ

/-- Robot `i` is **immobile at time `t`**. -/
def MobilityData.Immobile (d : MobilityData n) (t : ℕ) (i : Fin n) : Prop :=
  i ∈ d.faulty ∧ d.faultAt i ≤ t

/-- The **effect of an event under mobility faults** at time `t`: the effect `EState.run` of the
engine, except that an immobile robot does not advance (`progress`) and ends a move where it is
(`arrive`). -/
noncomputable def EState.mrun (alg : Algorithm sys S) (paths : Paths sys) (d : MobilityData n)
    (adv : sys.Adv) (t : ℕ) (s : EState sys S) : Ev n sys.Pos → EState sys S
  | .idle => s.run alg paths adv .idle
  | .look i => s.run alg paths adv (.look i)
  | .compute i => s.run alg paths adv (.compute i)
  | .progress i q => if d.Immobile t i then s else s.run alg paths adv (.progress i q)
  | .arrive i =>
    if d.Immobile t i then
      match s.phase i with
      | .moving _ => { s with phase := Function.update s.phase i .idle }
      | _ => s
    else s.run alg paths adv (.arrive i)

variable {alg : Algorithm sys S} {paths : Paths sys} {d : MobilityData n} {adv : sys.Adv}
  {t : ℕ} {s : EState sys S}

theorem conf_update_self (c : Configuration sys S) (i : Fin n) (v : (sys.Pos × sys.Light) × S) :
    Function.update c i v i = v := Function.update_self i v c

theorem conf_update_ne {i j : Fin n} (h : j ≠ i) (c : Configuration sys S)
    (v : (sys.Pos × sys.Light) × S) : Function.update c i v j = c j :=
  Function.update_of_ne h v c

/-- *Look* is the engine's. -/
theorem EState.mrun_look (i : Fin n) :
    s.mrun alg paths d adv t (.look i) = s.run alg paths adv (.look i) := rfl

/-- *Compute* (snapshot, light `paths.write`, internal state, target) is the engine's: the
robot is not told that it is faulty. -/
theorem EState.mrun_compute (i : Fin n) :
    s.mrun alg paths d adv t (.compute i) = s.run alg paths adv (.compute i) := rfl

/-- The phases are the engine's. -/
theorem EState.mrun_phase (e : Ev n sys.Pos) :
    (s.mrun alg paths d adv t e).phase = (s.run alg paths adv e).phase := by
  cases e with
  | idle => rfl
  | look i => rfl
  | compute i => rfl
  | progress i q =>
    by_cases h : d.Immobile t i
    · simp only [EState.mrun, h, ite_true, EState.run]
      split
      · split <;> rfl
      · rfl
    · simp only [EState.mrun, h, ite_false]
  | arrive i =>
    by_cases h : d.Immobile t i
    · cases hp : s.phase i <;> simp [EState.mrun, EState.run, h, hp]
    · simp only [EState.mrun, h, ite_false]

/-- Robot `j`'s colour after an event is the engine's. -/
theorem EState.mrun_light (e : Ev n sys.Pos) (j : Fin n) :
    ((s.mrun alg paths d adv t e).conf j).1.2 = ((s.run alg paths adv e).conf j).1.2 := by
  cases e with
  | idle => rfl
  | look i => rfl
  | compute i => rfl
  | progress i q =>
    by_cases h : d.Immobile t i
    · simp only [EState.mrun, h, ite_true, EState.run]
      split
      · split
        · by_cases hij : j = i
          · subst hij; simp [conf_update_self]
          · simp [conf_update_ne hij]
        · rfl
      · rfl
    · simp only [EState.mrun, h, ite_false]
  | arrive i =>
    by_cases h : d.Immobile t i
    · by_cases hij : j = i
      · subst hij; cases hp : s.phase j <;> simp [EState.mrun, EState.run, h, hp, conf_update_self]
      · cases hp : s.phase i <;>
          simp [EState.mrun, EState.run, h, hp, conf_update_ne hij]
    · simp only [EState.mrun, h, ite_false]

/-- Robot `j`'s internal state after an event is the engine's. -/
theorem EState.mrun_internal (e : Ev n sys.Pos) (j : Fin n) :
    ((s.mrun alg paths d adv t e).conf j).2 = ((s.run alg paths adv e).conf j).2 := by
  cases e with
  | idle => rfl
  | look i => rfl
  | compute i => rfl
  | progress i q =>
    by_cases h : d.Immobile t i
    · simp only [EState.mrun, h, ite_true, EState.run]
      split
      · split
        · by_cases hij : j = i
          · subst hij; simp [conf_update_self]
          · simp [conf_update_ne hij]
        · rfl
      · rfl
    · simp only [EState.mrun, h, ite_false]
  | arrive i =>
    by_cases h : d.Immobile t i
    · by_cases hij : j = i
      · subst hij; cases hp : s.phase j <;> simp [EState.mrun, EState.run, h, hp, conf_update_self]
      · cases hp : s.phase i <;>
          simp [EState.mrun, EState.run, h, hp, conf_update_ne hij]
    · simp only [EState.mrun, h, ite_false]

/-- An immobile robot does not move, whatever the event. -/
theorem EState.mrun_pos_of_immobile {i : Fin n} (hi : d.Immobile t i) (e : Ev n sys.Pos) :
    ((s.mrun alg paths d adv t e).conf i).1.1 = (s.conf i).1.1 := by
  cases e with
  | idle => rfl
  | look j =>
    simp only [EState.mrun, EState.run]
    split <;> rfl
  | compute j =>
    simp only [EState.mrun, EState.run]
    split
    · by_cases hij : i = j
      · subst hij; simp [conf_update_self]
      · simp [conf_update_ne hij]
    · rfl
  | progress j q =>
    by_cases hj : d.Immobile t j
    · simp only [EState.mrun, hj, ite_true]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [EState.mrun, hj, ite_false, EState.run]
      split
      · split
        · simp [conf_update_ne hij]
        · rfl
      · rfl
  | arrive j =>
    by_cases hj : d.Immobile t j
    · simp only [EState.mrun, hj, ite_true]
      split <;> rfl
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [EState.mrun, hj, ite_false, EState.run]
      split
      · simp [conf_update_ne hij]
      · rfl

/-- With no immobile robot, the effect is the engine's. -/
theorem EState.mrun_eq_run (h : ∀ i, ¬ d.Immobile t i) (e : Ev n sys.Pos) :
    s.mrun alg paths d adv t e = s.run alg paths adv e := by
  cases e with
  | idle => rfl
  | look i => rfl
  | compute i => rfl
  | progress i q => simp only [EState.mrun, h i, ite_false]
  | arrive i => simp only [EState.mrun, h i, ite_false]

/-- An **event run with mobility faults**: an event run of the engine (initial configuration,
events, adversary) together with the adversary's mobility-fault data. -/
structure MRun (sys : System (Fin n)) {S : Type*} (alg : Algorithm sys S) (paths : Paths sys)
    extends ERun sys alg paths where
  /-- the mobility faults chosen by the adversary -/
  data : MobilityData n

namespace MRun

variable (r : MRun sys alg paths)

/-- The state of a run after `t` events. -/
noncomputable def state : ℕ → EState sys S
  | 0 => ⟨r.c₀, fun _ => .idle⟩
  | t + 1 => (state t).mrun alg paths r.data (r.adv t) t (r.ev t)

/-- The positions at time `t`. -/
noncomputable def pos (t : ℕ) : Fin n → sys.Pos := fun i => ((r.state t).conf i).1.1

/-- Robot `i` looks at time `t`. -/
def Looks (t : ℕ) (i : Fin n) : Prop := r.ev t = .look i ∧ (r.state t).phase i = .idle

/-- Robot `i` completes a cycle at time `t` (an immobile robot completes it where it is). -/
def Completes (t : ℕ) (i : Fin n) : Prop :=
  r.ev t = .arrive i ∧ ∃ y, (r.state t).phase i = .moving y

/-- **Fairness**: every robot, faulty ones included, completes infinitely many cycles. -/
def Fair : Prop := ∀ i T, ∃ t ≥ T, r.Completes t i

/-- A goal holds from time `T`. -/
def HoldsFrom {X : Type*} (G : X → (Fin n → sys.Pos × sys.Light) → Prop) (T : ℕ) : Prop :=
  ∃ x, ∀ t ≥ T, G x (r.state t).seen

/-- An epoch counted on `C`: every robot of `C` (immobile ones included) looks and then
completes a cycle. -/
def EpochOn (C : Set (Fin n)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i ∈ C, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- An epoch of all robots. -/
def Epoch (s u : ℕ) : Prop := r.EpochOn Set.univ s u

/-- `m` consecutive epochs counted on `C` within the times `s, …, t - 1`. -/
def EpochsOn (C : Set (Fin n)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.EpochOn C s u ∧ EpochsOn C m u t

variable {r}

/-- **A faulty robot never moves after its fault.** -/
theorem immobile {i : Fin n} (hi : i ∈ r.data.faulty) :
    ∀ t ≥ r.data.faultAt i, r.pos t i = r.pos (r.data.faultAt i) i := by
  intro t ht
  induction ht with
  | refl => rfl
  | @step t ht ih =>
    show ((r.state (t + 1)).conf i).1.1 = _
    rw [show r.state (t + 1) = (r.state t).mrun alg paths r.data (r.adv t) t (r.ev t) from rfl,
      EState.mrun_pos_of_immobile ⟨hi, ht⟩]
    exact ih

/-- **The fault-free sub-reading is the engine**: with no faulty robot the states are those of
the underlying event run. -/
theorem state_faultFree (h : r.data.faulty = ∅) : r.state = r.toERun.state := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    show (r.state t).mrun alg paths r.data (r.adv t) t (r.ev t) = _
    rw [EState.mrun_eq_run (fun i hi => by simpa [h] using hi.1), ih]
    rfl

theorem pos_faultFree (h : r.data.faulty = ∅) : r.pos = r.toERun.pos := by
  funext t i
  simp only [MRun.pos, ERun.pos, state_faultFree h]

/-- **Oblivious reading**: when the light carries no information (a subsingleton), what the
other robots see of a faulty robot (position and colour) is frozen from its fault on, as for a
crashed robot. -/
theorem seen_frozen [Subsingleton sys.Light] {i : Fin n} (hi : i ∈ r.data.faulty) {t : ℕ}
    (ht : r.data.faultAt i ≤ t) : (r.state t).seen i = (r.state (r.data.faultAt i)).seen i := by
  have hp := immobile hi t ht
  simp only [EState.seen]
  exact Prod.ext hp (Subsingleton.elim _ _)

/-! ## (B) Indulgent gathering -/

variable (r)

/-- **Indulgent gathering from `T`** ([Pramanick2025Mobility] §2): from `T` on all robots stand
at one point `p`, and if some robot is faulty, `p` is the position of a faulty robot.  Whether a
robot is faulty is a fact of the run, not visible to the robots. -/
def IndulgentGatheredFrom (T : ℕ) : Prop :=
  ∃ p, (∀ t ≥ T, ∀ i, r.pos t i = p) ∧
    (r.data.faulty.Nonempty → ∃ f ∈ r.data.faulty, r.pos T f = p)

/-- The run **achieves indulgent gathering**. -/
def IndulgentGathering : Prop := ∃ T, r.IndulgentGatheredFrom T

/-- **Stand-up indulgent rendezvous**: indulgent gathering of two robots. -/
abbrev IndulgentRendezvous {sys : System (Fin 2)} {alg : Algorithm sys S} {paths : Paths sys}
    (r : MRun sys alg paths) : Prop := r.IndulgentGathering

variable {r}

/-- Two faulty robots that stop at distinct points make indulgent gathering unreachable. -/
theorem not_indulgentGathering_of_distinct {f g : Fin n} (hf : f ∈ r.data.faulty)
    (hg : g ∈ r.data.faulty)
    (hne : r.pos (r.data.faultAt f) f ≠ r.pos (r.data.faultAt g) g) :
    ¬ r.IndulgentGathering := by
  rintro ⟨T, p, hall, -⟩
  set t := max T (max (r.data.faultAt f) (r.data.faultAt g))
  have h1 := immobile hf t (by omega)
  have h2 := immobile hg t (by omega)
  exact hne (h1.symm.trans ((hall t (le_max_left _ _) f).trans
    (hall t (le_max_left _ _) g).symm) |>.trans h2)

/-- **Fault-free**: indulgent gathering is the gathering goal of the engine's run. -/
theorem indulgentGathering_faultFree (h : r.data.faulty = ∅) :
    r.IndulgentGathering ↔
      ∃ T, r.toERun.HoldsFrom (fun p c => ∀ i, (c i).1 = p) T := by
  have hs := state_faultFree h
  constructor
  · rintro ⟨T, p, hall, -⟩
    refine ⟨T, p, fun t ht i => ?_⟩
    have := hall t ht i
    simp only [MRun.pos, hs] at this
    exact this
  · rintro ⟨T, p, hall⟩
    refine ⟨T, p, fun t ht i => ?_, fun hne => ?_⟩
    · have := hall t ht i
      simp only [MRun.pos, hs]
      exact this
    · rw [h] at hne
      exact absurd hne Set.not_nonempty_empty

/-! ## (C) Co-located robots act as one entity -/

variable (r)

/-- **Co-located robots act as one entity** ([Pramanick2025Mobility], Theorem 1 shows it
necessary): two robots at the same point that both hold a snapshot hold the same snapshot (one
*Look*) and compute the same destination. -/
def ColocatedAsOne : Prop :=
  ∀ t (i j : Fin n) a cf a' cf', r.pos t i = r.pos t j →
    (r.state t).phase i = .looked a cf → (r.state t).phase j = .looked a' cf' →
    a = a' ∧ cf = cf' ∧
      sys.move a cf i (alg.compute ((r.state t).conf i).2 (sys.look a cf i)).2.2 =
        sys.move a cf j (alg.compute ((r.state t).conf j).2 (sys.look a cf j)).2.2

end MRun

end MobilityMatters.Assemble.PlaneEvents

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common
open MobilityMatters.Plane

variable {k : ℕ}

/-- The **event runs with mobility faults** of an algorithm of the plane. -/
abbrev PlaneMobilityRun (axes : PlaneAxes) (alg : PlaneAlgo axes k) :=
  PlaneEvents.MRun (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
    (PlaneEvents.planePaths axes alg)

/-- The positions of a mobility run at time `t`. -/
noncomputable def PlaneMobilityRun.posAt {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) : ℕ → Config k :=
  fun t i => (r.pos t i : P)

/-- Robot `i` terminates at time `t` (as `PlaneEventRun.HaltsAt`). -/
def PlaneMobilityRun.HaltsAt {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (t : ℕ) (i : Fin k) : Prop :=
  axes.terminate = true ∧ r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf ∧
    alg.halt (planeSnapshot.view (axes.memory.access) ((PlaneAlgo.system axes alg).look a cf i))
      = true

/-- An epoch counted on `C` (as `PlaneEventRun.EpochOn`): every robot of `C`, immobile ones
included, looks and then completes a cycle, unless it has terminated. -/
def PlaneMobilityRun.EpochOn {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (C : Set (Fin k)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i ∈ C, (∃ t < u, r.HaltsAt t i) ∨
    ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- `m` consecutive epochs counted on `C`. -/
def PlaneMobilityRun.EpochsOn {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (C : Set (Fin k)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.EpochOn C s u ∧ r.EpochsOn C m u t

/-- In the fault-free sub-reading the positions are those of the plane's event run. -/
theorem PlaneMobilityRun.posAt_faultFree {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (h : r.data.faulty = ∅) :
    r.posAt = PlaneEventRun.posAt r.toERun := by
  funext t i
  show (r.pos t i : P) = (r.toERun.pos t i : P)
  rw [PlaneEvents.MRun.pos_faultFree h]

end MobilityMatters.Assemble.Plane
