module

public import MobilityMatters.Formalization.Bound.MutualVisibility.CrashOneAxis

@[expose] public section

/-!
# Mutual visibility, lights, mobility faults, ASYNC, one axis: one colour does not suffice

Hub task #6807.  The row `obligation_lb_DiLuna2017Mutual_crash_one_axis_0` over the hand-written
model `model_crash_one_axis` (`CrashOneAxisSemantics.lean`, #827): no team-free program with at
most one colour meets the terminating goal on every instance it admits.

**What the source says, and what is proved.**  [DiLuna2017Mutual], Section 7, pp. 54-55, says in
prose, for fault-free robots that do not know `n`, that the task "is clearly impossible if the
robots are completely oblivious", because a robot cannot tell a start in which some robots are
hidden from a configuration in which it may terminate, and "the termination operation cannot be
undone".  Footnote 1, p. 55, leaves the question open for *weak* termination (standing still).  The
model reads weak termination and lets the adversary choose mobility faults.  The proof below is
therefore **not the source's argument**: it uses the faults, and it does not answer the fault-free
question of the footnote.

**The proof.**  With one colour the view of a robot is a function of the positions.  A robot
*stands still* at a configuration when the program terminates there or sends it to its own position
(`Still`).
1. Two robots, one immobile from the start: the other one, moving alone, comes to stand still and
   never collides before (`alone`).
2. Hence two robots at distinct points `a`, `b` exist at which **both** stand still (`both_still`).
   Otherwise at every configuration some robot really moves; the schedule that always activates such
   a robot is fair by 1, never lets a robot terminate, and never stops.
3. Three robots at `a`, `b`, `b + (b - a)`, the middle one immobile from the start.  The first sees
   only the middle one and reads the view of the robot at `a`; the third sees only the middle one and
   reads, in a translated frame, the view of the robot at `b`.  Both stand still for ever and the
   middle robot hides them from each other (`no_winner`).

The runs are atomic (a robot does a whole cycle at a time), their moves reach their targets, and
all frames have the global axes and unit, so the adversary uses neither the asynchrony, nor the
non-rigid moves, nor the missing agreement on the second axis; one fault is enough.

| source | Lean name | status |
|---|---|---|
| row `obligation_lb_DiLuna2017Mutual_crash_one_axis_0` at `model_crash_one_axis` (mobility faults, weak termination) | `obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged` | PROVED (own argument through a mobility fault) |
| [DiLuna2017Mutual] Section 7, pp. 54-55: the same without faults, with irrevocable termination | none | NOT STATED (the model has faults and reads termination as standing still) |
| [DiLuna2017Mutual] footnote 1, p. 55: one colour, fault-free, weak termination | none | NOT STATED (open in the source) |
| non-vacuity: a one-colour program is covered and solves an instance (two robots) | `lb_DiLuna2017Mutual_crash_one_axis_0_met` | PROVED |
| atomic runs are admitted mobility runs of the engine | `run_admitted`, `run_pos` | PROVED |

**Declared deviations** (all of the model, none of this file): mobility faults are allowed where the
source has none; termination is standing still from some time on (finding PE-weak-termination); a
program may still use the irrevocable `halt`, and the proof covers it.  No instance is excluded:
the class of the row is every admitted instance.
-/

namespace MobilityMatters.Survey.MutualVisibility.RowsCrashOneAxis.Part2

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open Classical

noncomputable section

/-! ## One event of a mobility run -/

section Events

variable {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*} {alg : Algorithm sys S}
  {paths : Assemble.PlaneEvents.Paths sys} {d : Assemble.PlaneEvents.MobilityData n}
  {adv : sys.Adv} {t : ℕ} {s : Assemble.PlaneEvents.EState sys S}

/-- A *Look* of a waiting robot stores the present positions and colours. -/
theorem look_eq {i : Fin n} (h : s.phase i = .idle) :
    s.mrun alg paths d adv t (.look i) =
      ⟨s.conf, Function.update s.phase i (.looked adv s.seen)⟩ := by
  simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, h]

/-- A *Compute* moves nobody. -/
theorem compute_pos {i : Fin n} (j : Fin n) :
    ((s.mrun alg paths d adv t (.compute i)).conf j).1.1 = (s.conf j).1.1 := by
  simp only [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run]
  split
  · by_cases hij : j = i
    · subst hij; simp [Assemble.PlaneEvents.conf_update_self]
    · simp [Assemble.PlaneEvents.conf_update_ne hij]
  · rfl

/-- A *Compute* on a stored snapshot sets the target of the move. -/
theorem compute_phase {i : Fin n} {a : sys.Adv} {cf : Fin n → sys.Pos × sys.Light}
    (h : s.phase i = .looked a cf) :
    (s.mrun alg paths d adv t (.compute i)).phase = Function.update s.phase i
      (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) := by
  simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, h]

/-- The end of a move makes the robot wait. -/
theorem arrive_phase {i : Fin n} {y : sys.Pos} (h : s.phase i = .moving y) :
    (s.mrun alg paths d adv t (.arrive i)).phase = Function.update s.phase i .idle := by
  rw [Assemble.PlaneEvents.EState.mrun_phase]
  simp [Assemble.PlaneEvents.EState.run, h]

/-- The end of a move of an immobile robot moves nobody. -/
theorem arrive_pos_faulty {i : Fin n} (hi : d.Immobile t i) (j : Fin n) :
    ((s.mrun alg paths d adv t (.arrive i)).conf j).1.1 = (s.conf j).1.1 := by
  simp only [Assemble.PlaneEvents.EState.mrun, hi, ite_true]
  split <;> rfl

/-- The end of a move of a robot that is not immobile puts it on its target. -/
theorem arrive_pos {i : Fin n} {y : sys.Pos} (hi : ¬ d.Immobile t i)
    (h : s.phase i = .moving y) (j : Fin n) :
    ((s.mrun alg paths d adv t (.arrive i)).conf j).1.1 =
      Function.update (fun l => (s.conf l).1.1) i y j := by
  by_cases hij : j = i
  · subst hij
    simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, h, hi,
      Assemble.PlaneEvents.conf_update_self]
  · simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, h, hi,
      Assemble.PlaneEvents.conf_update_ne hij, Function.update_of_ne hij]

end Events

/-! ## Atomic runs with one fixed frame per robot -/

section Atomic

variable {k : ℕ} (alg : PlaneAlgo axes_crash_one_axis k) (fr : Fin k → Frame)

/-- The adversary's choice: the frames `fr`, and every move reaches its target. -/
def advOf : PlaneAdv k := ⟨fr, fun _ => 1⟩

/-- The adversary's choice, in the engine's system. -/
def advS : (PlaneAlgo.system axes_crash_one_axis alg).Adv := advOf fr

/-- The robots at `c`, all with the initial colour, as the engine's system stores them. -/
def seenS (c : Config k) : Fin k → (PlaneAlgo.system axes_crash_one_axis alg).Pos ×
    (PlaneAlgo.system axes_crash_one_axis alg).Light := fun j => (c j, alg.initLight)

/-- What robot `i` reads when the robots stand at `c` and all show the initial colour. -/
def vw (c : Config k) (i : Fin k) : planeView .none .both alg.c k :=
  planeSnapshot.view .both ((PlaneAlgo.system axes_crash_one_axis alg).look (advS alg fr)
    (seenS alg c) i)

/-- The program terminates at robot `i`'s view of `c`. -/
def Hl (c : Config k) (i : Fin k) : Prop := alg.halt (vw alg fr c i) = true

/-- The target of robot `i` at `c`, in global coordinates. -/
def tg (c : Config k) (i : Fin k) : P := (fr i).toGlobal (alg.compute (vw alg fr c i)).2.2

/-- The target `tg`, as a position of the engine's system. -/
def tgS (c : Config k) (i : Fin k) : (PlaneAlgo.system axes_crash_one_axis alg).Pos := tg alg fr c i

/-- Robot `i` stands still at `c`: it terminates, or its target is its own position. -/
def Still (c : Config k) (i : Fin k) : Prop := Hl alg fr c i ∨ tg alg fr c i = c i

/-- Robot `i` makes its move at `c`. -/
def mv (i : Fin k) (c : Config k) : Config k := Function.update c i (tg alg fr c i)

variable (F : Set (Fin k)) (ch : ℕ → Config k → Fin k) (c₀ : Config k)

/-- The **atomic run**: in cycle `m` the robot `ch m` of the present positions does a whole cycle,
unless it has terminated.  The state is the positions and the robots that have terminated; the
robots of `F` never move. -/
def st : ℕ → Config k × (Fin k → Prop)
  | 0 => (c₀, fun _ => False)
  | m + 1 =>
    let s := st m
    let i := ch m s.1
    if s.2 i then s else if Hl alg fr s.1 i then (s.1, fun j => j = i ∨ s.2 j)
    else if i ∈ F then s else (mv alg fr i s.1, s.2)

/-- The robot of cycle `m`. -/
def act (m : ℕ) : Fin k := ch m (st alg fr F ch c₀ m).1

/-- The events of the atomic run: *Look*, *Compute* and the end of the move, three per cycle. -/
def evs (t : ℕ) : 
    Assemble.PlaneEvents.Ev k (PlaneAlgo.system axes_crash_one_axis alg).Pos :=
  if (st alg fr F ch c₀ (t / 3)).2 (act alg fr F ch c₀ (t / 3)) then .idle
  else if t % 3 = 0 then .look (act alg fr F ch c₀ (t / 3))
  else if t % 3 = 1 then .compute (act alg fr F ch c₀ (t / 3))
  else if Hl alg fr (st alg fr F ch c₀ (t / 3)).1 (act alg fr F ch c₀ (t / 3)) then .idle
  else .arrive (act alg fr F ch c₀ (t / 3))

/-- The atomic run as a mobility run of the engine; the robots of `F` are faulty from time `0`. -/
def run : PlaneMobilityRun axes_crash_one_axis alg where
  c₀ := PlaneInstance.initialConf axes_crash_one_axis alg rfl ⟨c₀, 0⟩
  ev := evs alg fr F ch c₀
  adv := fun _ => advS alg fr
  data := ⟨F, fun _ => 0⟩

variable {alg fr F ch c₀}

/-- In a cycle of a robot that has terminated nothing happens. -/
theorem st_hal {m : ℕ} (h : (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    st alg fr F ch c₀ (m + 1) = st alg fr F ch c₀ m := by
  have h' : (st alg fr F ch c₀ m).2 (ch m (st alg fr F ch c₀ m).1) := h
  simp only [st, h', ite_true]

/-- In a cycle in which the program terminates only the set of terminated robots changes. -/
theorem st_halt {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m))
    (hH : Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m)) :
    st alg fr F ch c₀ (m + 1) = ((st alg fr F ch c₀ m).1,
      fun j => j = act alg fr F ch c₀ m ∨ (st alg fr F ch c₀ m).2 j) := by
  have h' : ¬ (st alg fr F ch c₀ m).2 (ch m (st alg fr F ch c₀ m).1) := h
  have hH' : Hl alg fr (st alg fr F ch c₀ m).1 (ch m (st alg fr F ch c₀ m).1) := hH
  simp only [st, h', hH', ite_true, ite_false, act]

/-- In a cycle of an immobile robot that does not terminate nothing changes. -/
theorem st_faulty {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m))
    (hH : ¬ Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m))
    (hF : act alg fr F ch c₀ m ∈ F) :
    st alg fr F ch c₀ (m + 1) = st alg fr F ch c₀ m := by
  have h' : ¬ (st alg fr F ch c₀ m).2 (ch m (st alg fr F ch c₀ m).1) := h
  have hH' : ¬ Hl alg fr (st alg fr F ch c₀ m).1 (ch m (st alg fr F ch c₀ m).1) := hH
  have hF' : ch m (st alg fr F ch c₀ m).1 ∈ F := hF
  simp only [st, h', hH', hF', ite_true, ite_false]

/-- In every other cycle the robot reaches its target. -/
theorem st_move {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m))
    (hH : ¬ Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m))
    (hF : act alg fr F ch c₀ m ∉ F) :
    st alg fr F ch c₀ (m + 1) = (mv alg fr (act alg fr F ch c₀ m) (st alg fr F ch c₀ m).1,
      (st alg fr F ch c₀ m).2) := by
  have h' : ¬ (st alg fr F ch c₀ m).2 (ch m (st alg fr F ch c₀ m).1) := h
  have hH' : ¬ Hl alg fr (st alg fr F ch c₀ m).1 (ch m (st alg fr F ch c₀ m).1) := hH
  have hF' : ch m (st alg fr F ch c₀ m).1 ∉ F := hF
  simp only [st, h', hH', hF', ite_false, act]

/-- A robot that has terminated stays so. -/
theorem hal_mono {m m' : ℕ} (hm : m ≤ m') {i : Fin k} (h : (st alg fr F ch c₀ m).2 i) :
    (st alg fr F ch c₀ m').2 i := by
  induction hm with
  | refl => exact h
  | @step m' _ ih =>
    by_cases h1 : (st alg fr F ch c₀ m').2 (act alg fr F ch c₀ m')
    · rw [st_hal h1]; exact ih
    · by_cases h2 : Hl alg fr (st alg fr F ch c₀ m').1 (act alg fr F ch c₀ m')
      · rw [st_halt h1 h2]; exact Or.inr ih
      · by_cases h3 : act alg fr F ch c₀ m' ∈ F
        · rw [st_faulty h1 h2 h3]; exact ih
        · rw [st_move h1 h2 h3]; exact ih

/-- A robot that has terminated did so in an earlier cycle of its own. -/
theorem hal_src {m : ℕ} {i : Fin k} (h : (st alg fr F ch c₀ m).2 i) :
    ∃ m' < m, act alg fr F ch c₀ m' = i ∧ ¬ (st alg fr F ch c₀ m').2 i ∧
      Hl alg fr (st alg fr F ch c₀ m').1 i := by
  induction m with
  | zero => exact h.elim
  | succ m ih =>
    by_cases h0 : (st alg fr F ch c₀ m).2 i
    · obtain ⟨m', hm', h'⟩ := ih h0
      exact ⟨m', by omega, h'⟩
    · by_cases h1 : (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)
      · rw [st_hal h1] at h; exact (h0 h).elim
      · by_cases h2 : Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m)
        · rw [st_halt h1 h2] at h
          rcases h with h | h
          · subst h; exact ⟨m, by omega, rfl, h1, h2⟩
          · exact (h0 h).elim
        · by_cases h3 : act alg fr F ch c₀ m ∈ F
          · rw [st_faulty h1 h2 h3] at h; exact (h0 h).elim
          · rw [st_move h1 h2 h3] at h; exact (h0 h).elim

/-- The first event of a cycle is the *Look*. -/
theorem ev0 {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    evs alg fr F ch c₀ (3 * m) = .look (act alg fr F ch c₀ m) := by
  have h1 : 3 * m / 3 = m := by omega
  have h2 : 3 * m % 3 = 0 := by omega
  simp only [evs, h1, h2, h, ite_true, ite_false]

/-- The second event of a cycle is the *Compute*. -/
theorem ev1 {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    evs alg fr F ch c₀ (3 * m + 1) = .compute (act alg fr F ch c₀ m) := by
  have h1 : (3 * m + 1) / 3 = m := by omega
  have h2 : (3 * m + 1) % 3 = 1 := by omega
  simp [evs, h1, h2, h]

/-- The third event of a cycle is the end of the move, unless the program has terminated. -/
theorem ev2 {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    evs alg fr F ch c₀ (3 * m + 2) =
      if Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m) then .idle
      else .arrive (act alg fr F ch c₀ m) := by
  have h1 : (3 * m + 2) / 3 = m := by omega
  have h2 : (3 * m + 2) % 3 = 2 := by omega
  simp [evs, h1, h2, h]

/-- A cycle of a robot that has terminated has no event. -/
theorem ev_hal {m j : ℕ} (hj : j < 3) (h : (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    evs alg fr F ch c₀ (3 * m + j) = .idle := by
  have h1 : (3 * m + j) / 3 = m := by omega
  simp only [evs, h1, h, ite_true]

/-- The engine state at the start of cycle `m` agrees with the atomic run. -/
def Inv (alg : PlaneAlgo axes_crash_one_axis k) (fr : Fin k → Frame) (F : Set (Fin k))
    (ch : ℕ → Config k → Fin k) (c₀ : Config k) (m : ℕ) : Prop :=
  (∀ j, (((run alg fr F ch c₀).state (3 * m)).conf j).1.1 = (st alg fr F ch c₀ m).1 j) ∧
    ∀ j, ¬ (st alg fr F ch c₀ m).2 j → ((run alg fr F ch c₀).state (3 * m)).phase j = .idle

variable (hsub : ∀ a b : Fin alg.c, a = b)
include hsub

/-- What is seen at the start of cycle `m`. -/
theorem seen_eq {m : ℕ} (hI : Inv alg fr F ch c₀ m) :
    ((run alg fr F ch c₀).state (3 * m)).seen =
      seenS alg (st alg fr F ch c₀ m).1 :=
  funext fun j => Prod.ext (hI.1 j) (hsub _ _)

/-- The state after the *Look* of cycle `m`. -/
theorem state1 {m : ℕ} (hI : Inv alg fr F ch c₀ m)
    (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    (run alg fr F ch c₀).state (3 * m + 1) =
      ⟨((run alg fr F ch c₀).state (3 * m)).conf,
        Function.update ((run alg fr F ch c₀).state (3 * m)).phase (act alg fr F ch c₀ m)
          (.looked (advS alg fr) (seenS alg (st alg fr F ch c₀ m).1))⟩ := by
  have e : (run alg fr F ch c₀).state (3 * m + 1) =
      ((run alg fr F ch c₀).state (3 * m)).mrun (PlaneAlgo.algorithm axes_crash_one_axis alg)
          (Assemble.PlaneEvents.planePaths axes_crash_one_axis alg) (run alg fr F ch c₀).data (advS alg fr)
        (3 * m) (.look (act alg fr F ch c₀ m)) := by
    show ((run alg fr F ch c₀).state (3 * m)).mrun _ _ _ _ _ (evs alg fr F ch c₀ (3 * m)) = _
    rw [ev0 h]
    rfl
  refine e.trans ((look_eq (hI.2 _ h)).trans ?_)
  exact congrArg (fun cf => (⟨((run alg fr F ch c₀).state (3 * m)).conf,
    Function.update ((run alg fr F ch c₀).state (3 * m)).phase (act alg fr F ch c₀ m)
      (.looked (advS alg fr) cf)⟩ : Assemble.PlaneEvents.EState _ _)) (seen_eq hsub hI)

/-- After the *Compute* of cycle `m`: nobody has moved, and the robot heads for its target. -/
theorem state2 {m : ℕ} (hI : Inv alg fr F ch c₀ m)
    (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    (∀ j, (((run alg fr F ch c₀).state (3 * m + 2)).conf j).1.1 = (st alg fr F ch c₀ m).1 j) ∧
    ((run alg fr F ch c₀).state (3 * m + 2)).phase =
      Function.update ((run alg fr F ch c₀).state (3 * m)).phase (act alg fr F ch c₀ m)
        (.moving (tgS alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m))) := by
  have e : (run alg fr F ch c₀).state (3 * m + 2) =
      ((run alg fr F ch c₀).state (3 * m + 1)).mrun (PlaneAlgo.algorithm axes_crash_one_axis alg)
          (Assemble.PlaneEvents.planePaths axes_crash_one_axis alg) (run alg fr F ch c₀).data (advS alg fr)
        (3 * m + 1) (.compute (act alg fr F ch c₀ m)) := by
    show ((run alg fr F ch c₀).state (3 * m + 1)).mrun _ _ _ _ _
      (evs alg fr F ch c₀ (3 * m + 1)) = _
    rw [ev1 h]
    rfl
  constructor
  · intro j
    rw [e, compute_pos, state1 hsub hI h]
    exact hI.1 j
  · rw [e, compute_phase (a := advOf fr)
      (cf := fun j => ((st alg fr F ch c₀ m).1 j, alg.initLight))
      (by rw [state1 hsub hI h]; exact Function.update_self ..), state1 hsub hI h]
    simp only [Function.update_idem]
    congr 2
    show stopPoint _ _ 1 1 = _
    unfold stopPoint
    rw [dite_eq_left le_rfl]
    rfl

/-- One cycle keeps the agreement. -/
theorem inv_step {m : ℕ} (hI : Inv alg fr F ch c₀ m) : Inv alg fr F ch c₀ (m + 1) := by
  by_cases h : (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)
  · have e : (run alg fr F ch c₀).state (3 * (m + 1)) = (run alg fr F ch c₀).state (3 * m) := by
      have e1 : ∀ j < 3, (run alg fr F ch c₀).state (3 * m + j + 1) =
          (run alg fr F ch c₀).state (3 * m + j) := by
        intro j hj
        show ((run alg fr F ch c₀).state (3 * m + j)).mrun _ _ _ _ _
          (evs alg fr F ch c₀ (3 * m + j)) = _
        rw [ev_hal hj h]
        rfl
      exact (e1 2 (by omega)).trans ((e1 1 (by omega)).trans (e1 0 (by omega)))
    unfold Inv
    rw [e, st_hal h]
    exact hI
  · obtain ⟨hp, hph⟩ := state2 hsub hI h
    have e : (run alg fr F ch c₀).state (3 * (m + 1)) =
        ((run alg fr F ch c₀).state (3 * m + 2)).mrun (PlaneAlgo.algorithm axes_crash_one_axis alg)
          (Assemble.PlaneEvents.planePaths axes_crash_one_axis alg) (run alg fr F ch c₀).data (advS alg fr)
          (3 * m + 2) (evs alg fr F ch c₀ (3 * m + 2)) := rfl
    rw [ev2 h] at e
    by_cases hH : Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m)
    · rw [ite_eq_left hH] at e
      have e' : (run alg fr F ch c₀).state (3 * (m + 1)) =
        (run alg fr F ch c₀).state (3 * m + 2) := e
      unfold Inv
      rw [e', st_halt h hH]
      refine ⟨hp, fun j hj => ?_⟩
      have hj' := not_or.1 hj
      rw [hph, Function.update_of_ne hj'.1]
      exact hI.2 j hj'.2
    · rw [ite_eq_right hH] at e
      have hmov : ((run alg fr F ch c₀).state (3 * m + 2)).phase (act alg fr F ch c₀ m) =
          .moving (tgS alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m)) := by
        rw [hph]; exact Function.update_self ..
      have hidle : ∀ j, ¬ (st alg fr F ch c₀ m).2 j →
          ((run alg fr F ch c₀).state (3 * (m + 1))).phase j = .idle := by
        intro j hj
        rw [e, arrive_phase hmov, hph]
        by_cases hji : j = act alg fr F ch c₀ m
        · subst hji; exact Function.update_self ..
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hI.2 j hj
      by_cases hF : act alg fr F ch c₀ m ∈ F
      · refine ⟨fun j => ?_, fun j hj => hidle j (by rwa [st_faulty h hH hF] at hj)⟩
        rw [st_faulty h hH hF, e, arrive_pos_faulty ⟨hF, Nat.zero_le _⟩]
        exact hp j
      · refine ⟨fun j => ?_, fun j hj => hidle j (by rwa [st_move h hH hF] at hj)⟩
        rw [st_move h hH hF, e, arrive_pos (fun hh => hF hh.1) hmov]
        exact congrFun (congrArg (fun f : Config k => (Function.update f (act alg fr F ch c₀ m)
          (tg alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m)) : Config k)) (funext hp)) j

/-- The engine's run and the atomic run agree at the start of every cycle. -/
theorem inv (m : ℕ) : Inv alg fr F ch c₀ m := by
  induction m with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ m ih => exact inv_step hsub ih

/-- The positions of the engine's run at the start of cycle `m`. -/
theorem run_pos (m : ℕ) : (run alg fr F ch c₀).posAt (3 * m) = (st alg fr F ch c₀ m).1 :=
  funext (inv hsub m).1

/-- In a cycle in which the program terminates, the robot terminates in the engine's run. -/
theorem haltsAt_iff {m : ℕ} (h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)) :
    PlaneMobilityRun.HaltsAt (run alg fr F ch c₀) (3 * m + 1) (act alg fr F ch c₀ m) ↔
      Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m) := by
  have hph : ((run alg fr F ch c₀).state (3 * m + 1)).phase (act alg fr F ch c₀ m) =
      .looked (advS alg fr) (seenS alg (st alg fr F ch c₀ m).1) := by
    rw [state1 hsub (inv hsub m) h]; exact Function.update_self ..
  constructor
  · rintro ⟨-, -, a, cf, h1, h2⟩
    rw [hph] at h1
    injection h1 with h3 h4
    subst h3; subst h4
    exact h2
  · exact fun hH => ⟨rfl, ev1 h, _, _, hph, hH⟩

/-- **The atomic run is admitted**, if every robot has infinitely many cycles in the schedule. -/
theorem run_admitted (hfr : ∀ i, (fr i).similarity ∈ Common.Plane.oneAxisFrames)
    (hF : AtMostFaulty (k - 1) F)
    (hfair : ∀ i M, ∃ m ≥ M, act alg fr F ch c₀ m = i) :
    parts_crash_one_axis.mobilityAdmitted axes_crash_one_axis
      (PlaneInstance.initialConf axes_crash_one_axis alg rfl ⟨c₀, 0⟩) (run alg fr F ch c₀) := by
  refine ⟨rfl, fun _ i => hfr i, hF, fun i hno T => ?_, fun i t hh t' ht' hr => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hfair i T
    have h : ¬ (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m) := by
      intro h
      obtain ⟨m', -, h1, h2, h3⟩ := hal_src h
      refine hno ⟨3 * m' + 1, ?_⟩
      rw [← h1] at h2 h3 ⊢
      exact (haltsAt_iff hsub h2).2 h3
    have hH : ¬ Hl alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m) :=
      fun hH => hno ⟨_, (haltsAt_iff hsub h).2 hH⟩
    refine ⟨3 * m + 2, by omega, ?_, tgS alg fr (st alg fr F ch c₀ m).1 (act alg fr F ch c₀ m), ?_⟩
    · show evs alg fr F ch c₀ (3 * m + 2) = _
      rw [ev2 h, ite_eq_right hH]
    · rw [(state2 hsub (inv hsub m) h).2]; exact Function.update_self ..
  · have hev : evs alg fr F ch c₀ t = .compute i := hh.2.1
    obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 3 ∧ t = 3 * m + j := ⟨t / 3, t % 3, by omega, by omega⟩
    by_cases h : (st alg fr F ch c₀ m).2 (act alg fr F ch c₀ m)
    · rw [ev_hal hj h] at hev; cases hev
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [show 3 * m + 0 = 3 * m from rfl, ev0 h] at hev; cases hev
    · rw [ev1 h] at hev
      injection hev with hi
      subst hi
      have hH := (haltsAt_iff hsub h).1 hh
      have hdone : (st alg fr F ch c₀ (m + 1)).2 (act alg fr F ch c₀ m) := by
        rw [st_halt h hH]; exact Or.inl rfl
      have hr' : (evs alg fr F ch c₀ t').robot = some (act alg fr F ch c₀ m) := hr
      obtain ⟨m', j', hj', rfl⟩ : ∃ m j, j < 3 ∧ t' = 3 * m + j :=
        ⟨t' / 3, t' % 3, by omega, by omega⟩
      by_cases hm : m' = m
      · subst hm
        obtain rfl : j' = 2 := by omega
        rw [ev2 h, ite_eq_left hH] at hr'
        cases hr'
      · have hd := hal_mono (show m + 1 ≤ m' by omega) hdone
        by_cases h' : (st alg fr F ch c₀ m').2 (act alg fr F ch c₀ m')
        · rw [ev_hal hj' h'] at hr'; cases hr'
        · have : act alg fr F ch c₀ m' = act alg fr F ch c₀ m := by
            obtain rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 := by omega
            · rw [show 3 * m' + 0 = 3 * m' from rfl, ev0 h'] at hr'
              exact Option.some.inj hr'
            · rw [ev1 h'] at hr'
              exact Option.some.inj hr'
            · rw [ev2 h'] at hr'
              split at hr'
              · cases hr'
              · exact Option.some.inj hr'
          rw [this] at h'
          exact h' hd
    · rw [ev2 h] at hev
      split at hev <;> cases hev

/-- The program meets the goal from the start `c`, whatever the adversary does. -/
def Wins (alg : PlaneAlgo axes_crash_one_axis k) (c : Config k) : Prop :=
  ∀ r : PlaneMobilityRun axes_crash_one_axis alg,
    parts_crash_one_axis.mobilityAdmitted axes_crash_one_axis
      (PlaneInstance.initialConf axes_crash_one_axis alg rfl ⟨c, 0⟩) r →
    ∃ T, mutualVisibilityFromScoped .all .terminating (correctRobots r.data.faulty) r.posAt T

/-- **What a winning program does on the atomic runs.** -/
theorem wins_st (hW : Wins alg c₀)
    (hfr : ∀ i, (fr i).similarity ∈ Common.Plane.oneAxisFrames) (hF : AtMostFaulty (k - 1) F)
    (hfair : ∀ i M, ∃ m ≥ M, act alg fr F ch c₀ m = i) :
    (∀ m, ∀ i ∉ F, ∀ j, i ≠ j → (st alg fr F ch c₀ m).1 i ≠ (st alg fr F ch c₀ m).1 j) ∧
    ∃ T, ∀ m ≥ T, (∀ i ∉ F, (st alg fr F ch c₀ m).1 i = (st alg fr F ch c₀ T).1 i) ∧
      ∀ i ∉ F, ∀ j ∉ F, i ≠ j → SeesOpaque (st alg fr F ch c₀ m).1 i j := by
  obtain ⟨T, h1, h2, h3⟩ := hW _ (run_admitted hsub hfr hF hfair)
  have hc : ∀ i ∉ F, i ∈ correctRobots (run alg fr F ch c₀).data.faulty := by
    intro i hi
    have : i ∉ (run alg fr F ch c₀).data.faulty := hi
    simpa [correctRobots] using this
  refine ⟨fun m i hi j hij => ?_, T, fun m hm => ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩⟩
  · rw [← run_pos hsub]; exact h1 _ i (hc i hi) j hij
  · rw [← run_pos hsub, ← run_pos hsub]
    exact (h2 i (hc i hi) (3 * m) (by omega)).trans (h2 i (hc i hi) (3 * T) (by omega)).symm
  · rw [← run_pos hsub]; exact h3 _ (by omega) i (hc i hi) j (hc j hj) hij

end Atomic

/-- The round-robin schedule. -/
def rr {k : ℕ} (hk : 0 < k) : ℕ → Config k → Fin k := fun m _ => ⟨m % k, Nat.mod_lt _ hk⟩

/-- The round-robin schedule gives every robot infinitely many cycles. -/
theorem rr_fair {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes_crash_one_axis k)
    (fr : Fin k → Frame) (F : Set (Fin k)) (c₀ : Config k) (i : Fin k) (M : ℕ) :
    ∃ m ≥ M, act alg fr F (rr hk) c₀ m = i := by
  refine ⟨k * M + i, ?_, Fin.ext ?_⟩
  · have := Nat.le_mul_of_pos_left M hk
    omega
  · show (k * M + i) % k = i
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]

/-- The frame of the global axes moved to the origin `v`. -/
def shiftFrame (v : P) : Frame := { compassFrame with origin := v }

/-- A translated frame of the global axes is a one-axis frame. -/
theorem shiftFrame_mem (v : P) : (shiftFrame v).similarity ∈ Common.Plane.oneAxisFrames :=
  mem_oneAxisFrames_similarity.2 (by simp [shiftFrame, compassFrame])

/-- Local coordinates in the translated frame. -/
theorem shiftFrame_toLocal (v x : P) : (shiftFrame v).toLocal x = x - v := by
  simp [Frame.toLocal, shiftFrame, compassFrame, Matrix.one_mulVec]

/-- Global coordinates from the translated frame. -/
theorem shiftFrame_toGlobal (v x : P) : (shiftFrame v).toGlobal x = v + x := by
  simp [Frame.toGlobal, shiftFrame, compassFrame, Matrix.one_mulVec]

/-! ## Two robots -/

section Two

variable {alg : PlaneAlgo axes_crash_one_axis 2} (hsub : ∀ a b : Fin alg.c, a = b)
  (hW : ∀ c : Config 2, Function.Injective c → Wins alg c)

/-- The frames of the runs of two robots: the global axes. -/
abbrev fr2 : Fin 2 → Frame := fun _ => shiftFrame 0

/-- Two robots: whoever is not `i` is the other one. -/
theorem other_two : ∀ {i j x : Fin 2}, i ≠ j → x ≠ i → x = j := by decide

/-- Two robots at different points stand at distinct points. -/
theorem inj_two {c : Config 2} {i j : Fin 2} (hij : i ≠ j) (h : c i ≠ c j) :
    Function.Injective c := by
  intro a b hab
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

include hsub hW

/-- **One faulty robot**: when robot `i` is immobile from the start, robot `j` moving alone comes
to a position where it stands still, and never meets robot `i` before. -/
theorem alone {i j : Fin 2} (hij : i ≠ j) {c : Config 2} (hc : Function.Injective c) :
    ∃ n, Still alg fr2 ((mv alg fr2 j)^[n] c) j ∧
      ∀ n' ≤ n, Function.Injective ((mv alg fr2 j)^[n'] c) := by
  have hfair := rr_fair (by decide : 0 < 2) alg fr2 {i} c
  obtain ⟨hnc, T, hT⟩ := wins_st hsub (hW c hc) (fun _ => shiftFrame_mem 0)
    (F := {i}) ⟨Set.finite_singleton i, by simp⟩ hfair
  have hjF : j ∉ ({i} : Set (Fin 2)) := fun h => hij h.symm
  have key : ∀ m, ∃ n, (st alg fr2 {i} (rr (by decide)) c m).1 = (mv alg fr2 j)^[n] c ∧
      ∀ n' ≤ n, Function.Injective ((mv alg fr2 j)^[n'] c) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl, fun n' hn' => by rw [Nat.le_zero.1 hn']; exact hc⟩
    | succ m ih =>
      obtain ⟨n, h1, h2⟩ := ih
      by_cases a1 : (st alg fr2 {i} (rr (by decide)) c m).2 (act alg fr2 {i} (rr (by decide)) c m)
      · exact ⟨n, by rw [st_hal a1, h1], h2⟩
      by_cases a2 : Hl alg fr2 (st alg fr2 {i} (rr (by decide)) c m).1
          (act alg fr2 {i} (rr (by decide)) c m)
      · exact ⟨n, by rw [st_halt a1 a2, h1], h2⟩
      by_cases a3 : act alg fr2 {i} (rr (by decide)) c m ∈ ({i} : Set (Fin 2))
      · exact ⟨n, by rw [st_faulty a1 a2 a3, h1], h2⟩
      have hact : act alg fr2 {i} (rr (by decide)) c m = j := other_two hij a3
      have e : (st alg fr2 {i} (rr (by decide)) c (m + 1)).1 = (mv alg fr2 j)^[n + 1] c := by
        rw [st_move a1 a2 a3, hact, Function.iterate_succ_apply', h1]
      refine ⟨n + 1, e, fun n' hn' => ?_⟩
      rcases Nat.lt_or_ge n n' with h | h
      · obtain rfl : n' = n + 1 := by omega
        rw [← e]
        exact inj_two hij.symm (hnc (m + 1) j hjF i hij.symm)
      · exact h2 n' h
  have fin : ∃ m, Still alg fr2 (st alg fr2 {i} (rr (by decide)) c m).1 j := by
    obtain ⟨m, hm, ha⟩ := hfair j T
    by_cases a1 : (st alg fr2 {i} (rr (by decide)) c m).2 j
    · obtain ⟨m', -, -, -, h⟩ := hal_src a1
      exact ⟨m', Or.inl h⟩
    by_cases a2 : Hl alg fr2 (st alg fr2 {i} (rr (by decide)) c m).1 j
    · exact ⟨m, Or.inl a2⟩
    refine ⟨m, Or.inr ?_⟩
    have e := st_move (by rwa [ha]) (by rwa [ha]) (by rwa [ha])
    have h1 := (hT (m + 1) (by omega)).1 j hjF
    rw [← (hT m hm).1 j hjF, e, ha] at h1
    simpa [mv] using h1
  obtain ⟨m, hm⟩ := fin
  obtain ⟨n, h1, h2⟩ := key m
  exact ⟨n, h1 ▸ hm, h2⟩

/-- **Two robots stop together somewhere**: a program that wins on every start of two robots has
two distinct positions at which both robots stand still. -/
theorem both_still : ∃ c : Config 2, Function.Injective c ∧ Still alg fr2 c 0 ∧
    Still alg fr2 c 1 := by
  by_contra hN
  have hN' : ∀ c : Config 2, Function.Injective c → Still alg fr2 c 0 → ¬ Still alg fr2 c 1 :=
    fun c h1 h2 h3 => hN ⟨c, h1, h2, h3⟩
  let ch : ℕ → Config 2 → Fin 2 := fun _ c => if Still alg fr2 c 0 then 1 else 0
  let c := coaPairStart
  let q : ℕ → Config 2 := fun m => (st alg fr2 ∅ ch c m).1
  have hchq : ∀ m, act alg fr2 ∅ ch c m = if Still alg fr2 (q m) 0 then 1 else 0 := fun _ => rfl
  have hns : ∀ m, Function.Injective (q m) → ¬ Still alg fr2 (q m) (act alg fr2 ∅ ch c m) := by
    intro m hm
    rw [hchq]
    split
    · exact hN' _ hm (by assumption)
    · assumption
  have hone : ∀ (d : Config 2) (j : Fin 2), Function.Injective d → ¬ Still alg fr2 d j →
      Function.Injective (mv alg fr2 j d) := by
    intro d j hd hs
    obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := exists_ne j
    obtain ⟨n, h1, h2⟩ := alone hsub hW hij hd
    rcases n with _ | n
    · exact (hs h1).elim
    · exact h2 1 (by omega)
  have hinv : ∀ m, Function.Injective (q m) ∧ ∀ j, ¬ (st alg fr2 ∅ ch c m).2 j := by
    intro m
    induction m with
    | zero => exact ⟨coaPairStart_injective, fun _ h => h⟩
    | succ m ih =>
      have hs := hns m ih.1
      have e := st_move (ih.2 _) (fun h => hs (Or.inl h)) (Set.notMem_empty _)
      constructor
      · show Function.Injective (st alg fr2 ∅ ch c (m + 1)).1
        rw [e]
        exact hone _ _ ih.1 hs
      · intro j
        rw [e]
        exact ih.2 j
  have hstep : ∀ m, q (m + 1) = mv alg fr2 (act alg fr2 ∅ ch c m) (q m) := by
    intro m
    have hs := hns m (hinv m).1
    exact congrArg Prod.fst
      (st_move ((hinv m).2 _) (fun h => hs (Or.inl h)) (Set.notMem_empty _))
  have hiter : ∀ (j : Fin 2) (M : ℕ), (∀ m ≥ M, act alg fr2 ∅ ch c m = j) →
      ∀ n, q (M + n) = (mv alg fr2 j)^[n] (q M) := by
    intro j M h n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, ← h (M + n) (by omega)]
      exact hstep (M + n)
  have hfair : ∀ i M, ∃ m ≥ M, act alg fr2 ∅ ch c m = i := by
    intro i M
    by_contra hno
    push Not at hno
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
    have hj : ∀ m ≥ M, act alg fr2 ∅ ch c m = j := by
      intro m hm
      exact other_two hij.symm (hno m hm)
    obtain ⟨n, h1, -⟩ := alone hsub hW hij.symm (hinv M).1
    rw [← hiter j M hj n] at h1
    have := hns (M + n) (hinv _).1
    rw [hj _ (by omega)] at this
    exact this h1
  obtain ⟨-, T, hT⟩ := wins_st hsub (hW c coaPairStart_injective) (fun _ => shiftFrame_mem 0)
    (AtMostFaulty.empty _) hfair
  have hs := hns T (hinv T).1
  have h1 := (hT (T + 1) (by omega)).1 (act alg fr2 ∅ ch c T) (Set.notMem_empty _)
  have h2 : q (T + 1) (act alg fr2 ∅ ch c T) = q T (act alg fr2 ∅ ch c T) := h1
  rw [hstep] at h2
  exact hs (Or.inr (by simpa [mv] using h2))

end Two

/-! ## A robot that sees one other robot -/

/-- The view of a robot at `a` (local coordinates) that sees one robot, at `b`. -/
def pv {c : ℕ} (k : ℕ) (l : Fin c) (a b : P) : planeView .none .both c k :=
  (⟨a, ({a, b} : Finset P), some l, ({(a, l), (b, l)} : Finset (P × Fin c))⟩ :
    LightView .none (Fin c) k)

/-- **The view of a robot that sees exactly one other robot.** -/
theorem vw_eq {k : ℕ} (alg : PlaneAlgo axes_crash_one_axis k) (fr : Fin k → Frame) (c : Config k)
    {i j : Fin k} (hji : j ≠ i) (hs : SeesOpaque c i j)
    (hn : ∀ l, l ≠ i → l ≠ j → ¬ SeesOpaque c i l) :
    vw alg fr c i = pv k alg.initLight ((fr i).toLocal (c i)) ((fr i).toLocal (c j)) := by
  have hR : sightRobots MobilityMatters.Plane.Visibility.unlimited
      (fun c i j => SeesOpaque c i j) c i = {j} := by
    ext l
    simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      by_contra h3
      exact hn l h1 h3 h2
    · rintro rfl
      exact ⟨⟨hji, trivial⟩, hs⟩
  have h1 : Common.Multiplicity.observe .none (sightPositions
      MobilityMatters.Plane.Visibility.unlimited (fun c i j => SeesOpaque c i j) (fr i) c i) =
      ({(fr i).toLocal (c i), (fr i).toLocal (c j)} : Finset P) := by
    apply Finset.ext
    intro x
    rw [Common.Multiplicity.observe_none_mem, sightPositions, hR]
    simp
  have h2 : ∀ l : Fin alg.c, Common.Multiplicity.observe .none (((fr i).toLocal (c i), l) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (fr i) c (fun _ => l) i) =
      ({((fr i).toLocal (c i), l), ((fr i).toLocal (c j), l)} : Finset (P × Fin alg.c)) := by
    intro l
    apply Finset.ext
    intro x
    rw [Common.Multiplicity.observe_none_mem, sightColoredRobots, hR]
    simp
  show (⟨(fr i).toLocal (c i), _, some alg.initLight, _⟩ : LightView .none (Fin alg.c) k) = _
  exact congrArg₂ (fun a b => (⟨(fr i).toLocal (c i), a, some alg.initLight, b⟩ :
    LightView .none (Fin alg.c) k)) h1 (h2 alg.initLight)

/-! ## Three robots on a line, the middle one immobile -/

/-- The line of three robots through `c 0`, `c 1`, with `c 1` in the middle. -/
def line (c : Config 2) : Config 3 := ![c 0, c 1, c 1 + (c 1 - c 0)]

/-- The frames of the line: the third robot measures from the translated origin. -/
def fr3 (c : Config 2) : Fin 3 → Frame := ![shiftFrame 0, shiftFrame 0, shiftFrame (c 1 - c 0)]

/-- The point `b` lies between `a` and its reflection in `b`. -/
theorem mid_mem {a b : P} : b ∈ openSegment ℝ a (b + (b - a)) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  module

/-- The far point of the line is not between the two others. -/
theorem far_notMem {a b : P} (h : a ≠ b) : b + (b - a) ∉ openSegment ℝ a b := by
  rintro ⟨x, y, hx, hy, hxy, e⟩
  have h1 : (1 + x) • (b - a) = 0 := by
    have hy' : y = 1 - x := by linarith
    subst hy'
    have : (b + (b - a)) - (x • a + (1 - x) • b) = 0 := by rw [e]; exact sub_self _
    rw [← this]
    module
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact h (sub_eq_zero.1 h2).symm

/-- The three robots of the line stand at distinct points. -/
theorem line_injective {c : Config 2} (hc : Function.Injective c) :
    Function.Injective (line c) := by
  have h01 : c 0 ≠ c 1 := fun h => by simpa using hc h
  have h12 : c 1 ≠ c 1 + (c 1 - c 0) := by
    intro h
    exact h01 (sub_eq_zero.1 (left_eq_add.1 h)).symm
  have h02 : c 0 ≠ c 1 + (c 1 - c 0) := by
    intro h
    have : (2 : ℝ) • (c 1 - c 0) = 0 := by
      have h' : c 1 + (c 1 - c 0) - c 0 = 0 := by rw [← h]; exact sub_self _
      rw [← h']; module
    rcases smul_eq_zero.1 this with h2 | h2
    · norm_num at h2
    · exact h01 (sub_eq_zero.1 h2).symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [line]

section Line

variable (u : PlaneUniformProgram axes_crash_one_axis)

/-- The view of robot `i` of two robots. -/
theorem vw_two (c : Config 2) {i j : Fin 2} (hij : j ≠ i) :
    vw ((u.run 2).at 0) fr2 c i = pv 2 u.initLight (c i) (c j) := by
  have hex : ∀ l : Fin 2, l ≠ i → l ≠ j → False := by
    clear * - hij
    revert i j
    decide
  rw [vw_eq _ _ c hij (fun l h1 h2 => (hex l h1 h2).elim) (fun l h1 h2 => (hex l h1 h2).elim),
    shiftFrame_toLocal, shiftFrame_toLocal, sub_zero, sub_zero]
  rfl

/-- The first robot of the line reads what robot `0` of the pair reads. -/
theorem vw_line_zero {c : Config 2} (hc : Function.Injective c) :
    vw ((u.run 3).at 0) (fr3 c) (line c) 0 = pv 3 u.initLight (c 0) (c 1) := by
  have h01 : c 0 ≠ c 1 := fun h => by simpa using hc h
  rw [vw_eq _ _ (line c) (i := 0) (j := 1) (by decide) ?_ ?_]
  · show pv 3 _ ((shiftFrame 0).toLocal (c 0)) ((shiftFrame 0).toLocal (c 1)) = _
    rw [shiftFrame_toLocal, shiftFrame_toLocal, sub_zero, sub_zero]
    rfl
  · intro l h1 h2
    obtain rfl : l = 2 := by revert l; decide
    exact far_notMem h01
  · intro l h1 h2 h3
    obtain rfl : l = 2 := by clear h3; revert l; decide
    exact h3 1 (by decide) (by decide) mid_mem

/-- The last robot of the line reads what robot `1` of the pair reads. -/
theorem vw_line_two {c : Config 2} (hc : Function.Injective c) :
    vw ((u.run 3).at 0) (fr3 c) (line c) 2 = pv 3 u.initLight (c 1) (c 0) := by
  have h01 : c 0 ≠ c 1 := fun h => by simpa using hc h
  rw [vw_eq _ _ (line c) (i := 2) (j := 1) (by decide) ?_ ?_]
  · show pv 3 _ ((shiftFrame (c 1 - c 0)).toLocal (c 1 + (c 1 - c 0)))
      ((shiftFrame (c 1 - c 0)).toLocal (c 1)) = _
    rw [shiftFrame_toLocal, shiftFrame_toLocal, add_sub_cancel_right, sub_sub_cancel]
    rfl
  · intro l h1 h2
    obtain rfl : l = 0 := by revert l; decide
    show c 0 ∉ openSegment ℝ (c 1 + (c 1 - c 0)) (c 1)
    have h12 : c 1 + (c 1 - c 0) ≠ c 1 := by
      intro h
      exact h01 (sub_eq_zero.1 (add_eq_left.1 h)).symm
    have := far_notMem h12
    rwa [show c 1 + (c 1 - (c 1 + (c 1 - c 0))) = c 0 by abel] at this
  · intro l h1 h2 h3
    obtain rfl : l = 0 := by clear h3; revert l; decide
    refine h3 1 (by decide) (by decide) ?_
    show c 1 ∈ openSegment ℝ (c 1 + (c 1 - c 0)) (c 0)
    rw [openSegment_symm]
    exact mid_mem

/-- **The line never moves**: where both robots of the pair stand still, the two ends of the line
stand still. -/
theorem line_still {c : Config 2} (hc : Function.Injective c)
    (h0 : Still ((u.run 2).at 0) fr2 c 0) (h1 : Still ((u.run 2).at 0) fr2 c 1) :
    Still ((u.run 3).at 0) (fr3 c) (line c) 0 ∧ Still ((u.run 3).at 0) (fr3 c) (line c) 2 := by
  unfold Still Hl tg at *
  rw [vw_two u c (by decide : (1 : Fin 2) ≠ 0), shiftFrame_toGlobal, zero_add] at h0
  rw [vw_two u c (by decide : (0 : Fin 2) ≠ 1), shiftFrame_toGlobal, zero_add] at h1
  rw [vw_line_zero u hc, vw_line_two u hc]
  constructor
  · refine h0.imp id fun h => ?_
    show (shiftFrame 0).toGlobal _ = c 0
    rw [shiftFrame_toGlobal, zero_add]
    exact h
  · refine h1.imp id fun h => ?_
    show (shiftFrame (c 1 - c 0)).toGlobal _ = c 1 + (c 1 - c 0)
    rw [shiftFrame_toGlobal, add_comm]
    exact congrArg (· + (c 1 - c 0)) h

/-- **No one-colour program wins** on every start of two and of three robots. -/
theorem no_winner (hsub : ∀ a b : Fin u.c, a = b)
    (h2 : ∀ c : Config 2, Function.Injective c → Wins ((u.run 2).at 0) c)
    (h3 : ∀ c : Config 3, Function.Injective c → Wins ((u.run 3).at 0) c) : False := by
  obtain ⟨c, hc, s0, s1⟩ := both_still (alg := (u.run 2).at 0) hsub h2
  obtain ⟨l0, l2⟩ := line_still u hc s0 s1
  have hfr : ∀ i, (fr3 c i).similarity ∈ Common.Plane.oneAxisFrames := by
    intro i
    fin_cases i <;> exact shiftFrame_mem _
  obtain ⟨-, T, hT⟩ := wins_st (alg := (u.run 3).at 0) hsub (h3 _ (line_injective hc)) hfr
    (F := {1}) ⟨Set.finite_singleton _, by simp⟩ (rr_fair (by decide : 0 < 3) _ _ _ _)
  have hconst : ∀ m, (st ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m).1 = line c := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      by_cases a1 : (st ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m).2
          (act ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m)
      · rw [st_hal a1, ih]
      by_cases a2 : Hl ((u.run 3).at 0) (fr3 c)
          (st ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m).1
          (act ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m)
      · rw [st_halt a1 a2]; exact ih
      by_cases a3 : act ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m ∈
          ({1} : Set (Fin 3))
      · rw [st_faulty a1 a2 a3, ih]
      rw [st_move a1 a2 a3]
      rw [ih] at a2 ⊢
      have hst : Still ((u.run 3).at 0) (fr3 c) (line c)
          (act ((u.run 3).at 0) (fr3 c) {1} (rr (by decide)) (line c) m) := by
        have hx : ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 := by decide
        rcases hx _ a3 with h | h <;> rw [h]
        · exact l0
        · exact l2
      show Function.update _ _ _ = _
      rw [hst.resolve_left a2]
      exact Function.update_eq_self _ _
  have hsee := (hT T le_rfl).2 0 (by simp) 2 (by simp) (by decide)
  rw [hconst] at hsee
  exact hsee 1 (by decide) (by decide) mid_mem

end Line

/-! ## The row -/

/-- The run of a team-free program on a team of at least two robots. -/
theorem uniformRun_eq (u : model_crash_one_axis.Algo) {k : ℕ}
    (hT : TeamOk goal_crash_one_axis.team k) :
    Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis rfl)
      u () k = ⟨k, u.1.run k, u.2 k hT⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left hT

/-- The world of the start `c`. -/
def world {k : ℕ} (hk : 2 ≤ k) (c : Config k) (hc : Function.Injective c) :
    model_crash_one_axis.World := ⟨⟨k, ⟨c, 0⟩⟩, ⟨hk, trivial, hc⟩⟩

/-- Every program is admitted on every world of at least two robots. -/
theorem admits_world (u : model_crash_one_axis.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) : model_crash_one_axis.admits u (world hk c hc) := by
  show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).admits
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl) u () k) (world hk c hc)
  rw [uniformRun_eq u hk]
  rfl

/-- A program that solves the world of `c` wins from `c`. -/
theorem wins_of_solves (u : model_crash_one_axis.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) (h : model_crash_one_axis.Solves u (world hk c hc)) :
    Wins ((u.1.run k).at 0) c := by
  have h' : (Compose.modelOf axes_crash_one_axis goal_crash_one_axis
      readings_crash_one_axis).Solves
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl) u () k) (world hk c hc) := h
  rw [uniformRun_eq u hk] at h'
  obtain ⟨-, h''⟩ := h'
  rw [ite_eq_left readings_crash_one_axis_events] at h''
  exact fun r hr => h'' rfl r hr

/-- The colours of a program on a world. -/
theorem colours_world (u : model_crash_one_axis.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) : model_crash_one_axis.coloursAt u (world hk c hc) = u.1.c := by
  show readings_crash_one_axis.colours
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl) u () k).2.1.c = _
  rw [uniformRun_eq u hk]
  rfl

/-- **The row**: with mobility faults, no team-free program with at most one colour meets the
terminating goal on every instance (ASYNC, non-rigid, one axis). -/
theorem obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged :
    Claims.mutual_visibility.obligation_lb_DiLuna2017Mutual_crash_one_axis_0_at_model := by
  rintro ⟨u, C, -, hcol, -, -, hall⟩
  have hcov : ∀ {k : ℕ} (hk : 2 ≤ k) (c : Config k) (hc : Function.Injective c),
      Covers model_crash_one_axis Bound.finite C u (world hk c hc) ∧ True :=
    fun hk c hc => ⟨⟨admits_world u hk c hc, trivial⟩, trivial⟩
  have hc1 : u.1.c ≤ 1 :=
    (colours_world u le_rfl coaPairStart coaPairStart_injective).ge.trans
      (hcol _ (hcov le_rfl coaPairStart coaPairStart_injective))
  exact no_winner u.1 (fun a b => Fin.ext (by omega))
    (fun c hc => wins_of_solves u le_rfl c hc (hall _ (hcov le_rfl c hc)))
    (fun c hc => wins_of_solves u (by decide) c hc (hall _ (hcov (by decide) c hc)))

/-- **Non-vacuity**: a one-colour program (the idle one) is covered by the row and meets the goal
on an instance of its class. -/
theorem lb_DiLuna2017Mutual_crash_one_axis_0_met :
    ∃ u : model_crash_one_axis.Algo, ∃ w : model_crash_one_axis.World,
      Covers model_crash_one_axis Bound.finite 0 u w ∧ model_crash_one_axis.coloursAt u w ≤ 1 ∧
        model_crash_one_axis.Solves u w :=
  ⟨coaIdleUniform 2, world le_rfl coaPairStart coaPairStart_injective,
    ⟨admits_world _ _ _ _, trivial⟩, (colours_world _ _ _ _).le,
    crash_one_axis_idle_two_solves _ rfl⟩

end

end MobilityMatters.Survey.MutualVisibility.RowsCrashOneAxis.Part2
