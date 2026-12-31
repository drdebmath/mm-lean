module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.ExclusionCounterexample

@[expose] public section

/-!
# Mutual visibility, lights, mobility faults, ASYNC, rigid: one colour does not suffice

Hub task #7292.  The row `obligation_lb_DiLuna2017Mutual_mobility_async_0` over the repaired model
`model_mobility_async` (`MobilityAsyncModel.lean`, #828, #6902): no team-free program with at most one
colour meets the goal on every instance.

**What the source says, and what is proved.**  [DiLuna2017Mutual], Section 7, pp. 54-55, says in
prose, for fault-free robots that do not know `n`, that the task is impossible for completely oblivious
robots, because a robot cannot tell a start with hidden robots from a configuration in which it may
terminate, and termination cannot be undone.  Footnote 1, p. 55, leaves the question open for a weaker
termination (standing still).  The model has no irrevocable termination: its goal asks that the
non-faulty robots stand still from some time on ([Pramanick2026Mutual] p. 472).  The proof below is
therefore **our own argument, not the source's**.  **It uses mobility faults: two robots are faulty from
time 0.**  It says nothing about the fault-free question of the footnote.

**The proof.**  With one colour, the target of a robot is a function of the positions it sees.
1. Two robots, no fault, synchronous rounds, global axes: the program must come to rest, so there are two
   distinct points `a`, `a + d` at which both robots have their own position as target (`both_still`).
2. Four robots at `a`, `a + d`, `a + 2d`, `a + 3d`, the two inner ones faulty from time 0
   (`line4`).  The first robot sees only the second and reads the view of the robot at `a`; the last
   sees only the third and reads, in a translated frame, the view of the robot at `a + d`.  So nobody
   ever moves, and the two non-faulty end robots stay hidden from each other (`no_winner`).

The three-robot line of the twin row (`Rows/CrashOneAxis/Part2.lean`, #6807) cannot be used here: with
an immobile middle robot it is the excluded configuration E1.  The line of four is not excluded
(`line4_not_excluded`): E1 is about three robots, E2 needs equal distances from the immobile robot, E0
needs an odd team, and the innermost layer of the line is the whole line, so its size, 4, is not odd (E3).

The frames are translations of one global frame, one fixed frame per robot, and the schedule is
synchronous; the adversary uses neither the asynchrony nor the disorientation of the robots.

| source | Lean name | status |
|---|---|---|
| row `obligation_lb_DiLuna2017Mutual_mobility_async_0` at `model_mobility_async` | `obligation_lb_DiLuna2017Mutual_mobility_async_0_discharged` | PROVED (own argument through two mobility faults) |
| [DiLuna2017Mutual] Section 7, pp. 54-55: the same without faults, with irrevocable termination | none | NOT STATED (the model has faults and reads termination as standing still) |
| [DiLuna2017Mutual] footnote 1, p. 55: one colour, fault-free, standing still | none | NOT STATED (open in the source) |
| (ours) the line of four with two immobile inner robots is not an excluded run | `line4_not_excluded` | PROVED (hypotheses: `d ≠ 0`, the faulty robots are 1 and 2) |
| non-vacuity: a one-colour program is covered by the row and solves an instance (two robots) | `lb_DiLuna2017Mutual_mobility_async_0_met` | PROVED |

**Declared deviations** (all of the model, none of this file): mobility faults are allowed where the
source has none, and termination is standing still.  The survey's precondition "fault-free bound" is
therefore not what is proved.  The runs that the model excludes are not used.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.Lower

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync

noncomputable section

open Classical

/-! ## A mobility run in which nobody moves -/

section Frozen

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- Every robot is at `p`, every stored snapshot shows `p` under the adversary's choice `A`, and every
robot outside `F` that is moving has its own position as target. -/
def Frozen (A : sys.Adv) (F : Set (Fin n)) (p : Fin n → sys.Pos) (s : EState sys S) : Prop :=
  ∀ i, (s.conf i).1.1 = p i ∧
    (∀ a cf, s.phase i = .looked a cf → a = A ∧ ∀ j, (cf j).1 = p j) ∧
    (i ∉ F → ∀ y, s.phase i = .moving y → y = p i)

/-- If the robots of `F` are immobile and every other robot has its own position as target at `p`, an
event keeps `Frozen`. -/
theorem frozen_mrun {A : sys.Adv} {F : Set (Fin n)} {p : Fin n → sys.Pos} {d : MobilityData n} {t : ℕ}
    (hF : ∀ i ∈ F, d.Immobile t i)
    (hstill : ∀ i ∉ F, ∀ cf st, (∀ j, (cf j).1 = p j) →
      sys.move A cf i (alg.compute st (sys.look A cf i)).2.2 = p i)
    (hpath : ∀ x z, paths.on x x z → z = x) {s : EState sys S} (h : Frozen A F p s)
    (e : Ev n sys.Pos) : Frozen A F p (s.mrun alg paths d A t e) := by
  intro i
  obtain ⟨hp, hl, hm⟩ := h i
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · exact ⟨hp, hl, hm⟩
  · simp only [EState.mrun, EState.run]
    split
    · dsimp only
      refine ⟨hp, fun a cf h' => ?_, fun hi y h' => ?_⟩
      · by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Phase.looked.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨rfl, fun l => (h l).1⟩
        · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
      · by_cases hij : i = j
        · subst hij; simp at h'
        · rw [Function.update_of_ne hij] at h'; exact hm hi y h'
    · exact ⟨hp, hl, hm⟩
  · simp only [EState.mrun, EState.run]
    split
    · next a cf hph =>
      dsimp only
      by_cases hij : i = j
      · subst hij
        refine ⟨by rw [conf_update_self]; exact hp, fun a' cf' h' => by simp at h', fun hi y h' => ?_⟩
        simp only [Function.update_self, Phase.moving.injEq] at h'
        obtain ⟨rfl, hcf⟩ := hl a cf hph
        rw [← h']
        exact hstill i hi cf _ hcf
      · refine ⟨by rw [conf_update_ne hij]; exact hp, fun a' cf' h' => ?_, fun hi y h' => ?_⟩
        · rw [Function.update_of_ne hij] at h'; exact hl a' cf' h'
        · rw [Function.update_of_ne hij] at h'; exact hm hi y h'
    · exact ⟨hp, hl, hm⟩
  · by_cases hj : d.Immobile t j
    · simp only [EState.mrun, hj, ite_true]; exact ⟨hp, hl, hm⟩
    simp only [EState.mrun, hj, ite_false, EState.run]
    split
    · next y hph =>
      split
      · next hon =>
        dsimp only
        by_cases hij : i = j
        · subst hij
          have hy := hm (fun hi => hj (hF i hi)) y hph
          rw [hy, hp] at hon
          exact ⟨by rw [conf_update_self]; exact hpath _ _ hon, hl, hm⟩
        · exact ⟨by rw [conf_update_ne hij]; exact hp, hl, hm⟩
      · exact ⟨hp, hl, hm⟩
    · exact ⟨hp, hl, hm⟩
  · by_cases hj : d.Immobile t j
    · simp only [EState.mrun, hj, ite_true]
      split
      · refine ⟨hp, fun a cf h' => ?_, fun hi y h' => ?_⟩
        · dsimp only at h'
          by_cases hij : i = j
          · subst hij; simp at h'
          · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
        · dsimp only at h'
          by_cases hij : i = j
          · subst hij; simp at h'
          · rw [Function.update_of_ne hij] at h'; exact hm hi y h'
      · exact ⟨hp, hl, hm⟩
    simp only [EState.mrun, hj, ite_false, EState.run]
    split
    · next y hph =>
      dsimp only
      by_cases hij : i = j
      · subst hij
        exact ⟨by rw [conf_update_self]; exact hm (fun hi => hj (hF i hi)) y hph,
          fun a cf h' => by simp at h', fun _ y' h' => by simp at h'⟩
      · refine ⟨by rw [conf_update_ne hij]; exact hp, fun a cf h' => ?_, fun hi y' h' => ?_⟩
        · rw [Function.update_of_ne hij] at h'; exact hl a cf h'
        · rw [Function.update_of_ne hij] at h'; exact hm hi y' h'
    · exact ⟨hp, hl, hm⟩

end Frozen

/-! ## Runs with one fixed frame per robot -/

section Run

variable {k : ℕ} (alg : PlaneAlgo axes_mobility_async k) (fr : Fin k → Frame)

/-- The adversary's choice: robot `i` uses the frame `fr i`. -/
def frameAdv : PlaneAdv k := ⟨fr, fun _ => 1⟩

/-- The robots at `c`, all with the initial colour, as the engine stores them. -/
def seenAt (c : Config k) : Fin k → (PlaneAlgo.system axes_mobility_async alg).Pos ×
    (PlaneAlgo.system axes_mobility_async alg).Light := fun j => (c j, alg.initLight)

/-- What robot `i` reads when the robots stand at `c` and all show the initial colour. -/
def viewAt (c : Config k) (i : Fin k) : planeView .none .both alg.c k :=
  planeSnapshot.view .both ((PlaneAlgo.system axes_mobility_async alg).look (frameAdv fr)
    (seenAt alg c) i)

/-- The target of robot `i` at `c`, in global coordinates. -/
def targetAt (c : Config k) (i : Fin k) : P :=
  (fr i).toGlobal (alg.compute (viewAt alg fr c i)).2.2

variable {alg}

/-- With one colour, the move of a robot is a function of the positions. -/
theorem move_eq (hsub : ∀ a b : Fin alg.c, a = b) (c : Config k)
    (cf : Fin k → (PlaneAlgo.system axes_mobility_async alg).Pos ×
      (PlaneAlgo.system axes_mobility_async alg).Light) (hcf : ∀ j, (cf j).1 = c j) (i : Fin k)
    (x : planeState axes_mobility_async.memory) :
    (PlaneAlgo.system axes_mobility_async alg).move (frameAdv fr) cf i
      ((PlaneAlgo.algorithm axes_mobility_async alg).compute x
        ((PlaneAlgo.system axes_mobility_async alg).look (frameAdv fr) cf i)).2.2 =
      targetAt alg fr c i := by
  have h : cf = seenAt alg c := funext fun j => Prod.ext (hcf j) (hsub _ _)
  subst h
  rfl

/-- The synchronous rounds with the frames `fr`. -/
def syncRounds (alg : PlaneAlgo axes_mobility_async k) (c : Config k) :
    Execution (PlaneAlgo.system axes_mobility_async alg) (PlaneAlgo.algorithm axes_mobility_async alg)
    where
  conf := fun t => (step (PlaneAlgo.system axes_mobility_async alg)
    (PlaneAlgo.algorithm axes_mobility_async alg) Set.univ (frameAdv fr))^[t]
      (PlaneInstance.initialConf axes_mobility_async alg rfl ⟨c, 0⟩)
  sched := fun _ => Set.univ
  adv := fun _ => frameAdv fr
  step_eq := fun _ => Function.iterate_succ_apply' _ _ _

/-- The synchronous rounds as a mobility run of the engine, with the fault data `d`. -/
def syncRun (alg : PlaneAlgo axes_mobility_async k) (c : Config k) (d : MobilityData k) :
    PlaneMobilityRun axes_mobility_async alg :=
  { toERun := ((syncRounds fr alg c).toW (planePaths_plain (alg.noKeep_of_axes rfl))).run, data := d }

/-- That run starts at `c`, its frames are allowed, and it is fair, for all fault data. -/
theorem syncRun_ok (hk : 0 < k) (c : Config k) (d : MobilityData k) :
    (syncRun fr alg c d).c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl ⟨c, 0⟩ ∧
    parts_mobility_async.framesOkRun axes_mobility_async alg (syncRun fr alg c d).adv ∧
    MRun.Fair (syncRun fr alg c d) := by
  have hfair : (syncRounds fr alg c).sched.Fair := fun i t => ⟨t, le_rfl, Set.mem_univ i⟩
  have hframes : parts_mobility_async.framesOkRun axes_mobility_async alg (syncRounds fr alg c).adv :=
    fun _ i => Subgroup.mem_top (fr i).similarity
  obtain ⟨hc0, hfr, -, hfairE, -⟩ := parts_mobility_async.eventAdmitted_wrun
    (axes := axes_mobility_async) hk rfl (alg.noHalt_of_axes rfl)
    (c₀ := PlaneInstance.initialConf axes_mobility_async alg rfl ⟨c, 0⟩)
    ((syncRounds fr alg c).toW (planePaths_plain (alg.noKeep_of_axes rfl))) rfl hfair hframes
  refine ⟨hc0, hfr, fun i T => ?_⟩
  have hnh : ¬ PlaneEventRun.Halts (syncRun fr alg c d).toERun i := by
    rintro ⟨t, h, -⟩
    exact absurd h (by decide)
  obtain ⟨t, ht, he, y, hy⟩ := hfairE i (Set.notMem_empty i) hnh T
  refine ⟨t, ht, he, ?_⟩
  have h2 : phaseKind (((syncRun fr alg c d).state t).phase i) = 2 := by
    rw [mrun_phaseKind (syncRun fr alg c d) t i]
    exact (congrArg phaseKind hy).trans rfl
  cases hp : ((syncRun fr alg c d).state t).phase i with
  | idle => rw [hp] at h2; simp [phaseKind] at h2
  | looked a cf => rw [hp] at h2; simp [phaseKind] at h2
  | moving z => exact ⟨z, rfl⟩

/-- The program reaches the goal in every admitted run from `c`. -/
def Wins (alg : PlaneAlgo axes_mobility_async k) (c : Config k) : Prop :=
  ∀ r : PlaneMobilityRun axes_mobility_async alg,
    MobilityAdmitted parts_mobility_async axes_mobility_async
      (PlaneInstance.initialConf axes_mobility_async alg rfl ⟨c, 0⟩) r → ∃ T, MobilityGoalFrom r T

/-- **A one-colour program that wins without faults comes to rest**: at some configuration without
collision every robot has its own position as target. -/
theorem exists_still (hk : 0 < k) (hsub : ∀ a b : Fin alg.c, a = b) {c₀ : Config k}
    (hW : Wins alg c₀) :
    ∃ c : Config k, Function.Injective c ∧ ∀ i, targetAt alg fr c i = c i := by
  obtain ⟨h0, hfr, hfair⟩ := syncRun_ok (alg := alg) fr hk c₀ ⟨∅, fun _ => 0⟩
  obtain ⟨T, hnc, hstop, -⟩ := hW (syncRun fr alg c₀ ⟨∅, fun _ => 0⟩)
    ⟨h0, hfr, by simpa [syncRun] using hk, faultFree_admitted _ _ rfl, hfair⟩
  have hmem : ∀ i, i ∈ correctSet (syncRun fr alg c₀ ⟨∅, fun _ => 0⟩).data := fun i => by
    simp [correctSet, syncRun]
  have hpos : ∀ m i, (syncRun fr alg c₀ ⟨∅, fun _ => 0⟩).posAt (3 * k * m) i =
      ((syncRounds fr alg c₀).conf m i).1.1 := by
    intro m i
    rw [PlaneMobilityRun.posAt_faultFree _ rfl]
    exact congrArg Prod.fst (congrFun (((syncRounds fr alg c₀).toW
      (planePaths_plain (alg.noKeep_of_axes rfl))).run_seen hk m) i)
  have hle : ∀ m, T ≤ m → T ≤ 3 * k * m := fun m hm =>
    hm.trans (Nat.le_mul_of_pos_left m (by omega))
  refine ⟨fun i => ((syncRounds fr alg c₀).conf T i).1.1, fun i j hij => ?_, fun i => ?_⟩
  · by_contra hne
    exact hnc (3 * k * T) i (hmem i) j hne ((hpos T i).trans (hij.trans (hpos T j).symm))
  · have h1 := hstop i (hmem i) _ (hle T le_rfl)
    have h2 := hstop i (hmem i) _ (hle (T + 1) (by omega))
    have h3 : ((syncRounds fr alg c₀).conf (T + 1) i).1.1 = ((syncRounds fr alg c₀).conf T i).1.1 :=
      (hpos (T + 1) i).symm.trans (h2.trans (h1.symm.trans (hpos T i)))
    have h4 := step_active_position (PlaneAlgo.system axes_mobility_async alg)
      (PlaneAlgo.algorithm axes_mobility_async alg) Set.univ (frameAdv fr)
      ((syncRounds fr alg c₀).conf T) (Set.mem_univ i)
    have h5 := congrArg (fun x => x.1.1) (congrFun ((syncRounds fr alg c₀).step_eq T) i)
    exact (move_eq fr hsub _ _ (fun _ => rfl) i _).symm.trans (h4.symm.trans (h5.symm.trans h3))

/-- **Nobody moves** in the run from `c` if the robots of `F` are faulty from time 0 and every other
robot has its own position as target at `c`. -/
theorem syncRun_const (hsub : ∀ a b : Fin alg.c, a = b) {c : Config k} {F : Set (Fin k)}
    (hstill : ∀ i ∉ F, targetAt alg fr c i = c i) (t : ℕ) (i : Fin k) :
    (syncRun fr alg c ⟨F, fun _ => 0⟩).posAt t i = c i := by
  have key : ∀ t, Frozen (sys := PlaneAlgo.system axes_mobility_async alg) (frameAdv fr) F c
      ((syncRun fr alg c ⟨F, fun _ => 0⟩).state t) := by
    intro t
    induction t with
    | zero =>
      intro i
      exact ⟨rfl, fun a cf h => by simp [MRun.state] at h, fun _ y h => by simp [MRun.state] at h⟩
    | succ t ih =>
      exact frozen_mrun (alg := PlaneAlgo.algorithm axes_mobility_async alg)
        (paths := planePaths axes_mobility_async alg) (d := ⟨F, fun _ => 0⟩) (t := t)
        (fun i hi => ⟨hi, Nat.zero_le _⟩)
        (fun i hi cf st hcf => (move_eq fr hsub c cf hcf i st).trans (hstill i hi))
        (Compose.planePaths_self axes_mobility_async alg) ih _
  exact (key t i).1

/-! ## A robot that sees one other robot -/

/-- The view of a robot at `a` (local coordinates) that sees one robot, at `b`. -/
def pairView {c : ℕ} (k : ℕ) (l : Fin c) (a b : P) : planeView .none .both c k :=
  (⟨a, ({a, b} : Finset P), some l, ({(a, l), (b, l)} : Finset (P × Fin c))⟩ :
    LightView .none (Fin c) k)

/-- **The view of a robot that sees exactly one other robot.** -/
theorem viewAt_eq (alg : PlaneAlgo axes_mobility_async k) (fr : Fin k → Frame) (c : Config k)
    {i j : Fin k} (hji : j ≠ i) (hs : SeesOpaque c i j)
    (hn : ∀ l, l ≠ i → l ≠ j → ¬ SeesOpaque c i l) :
    viewAt alg fr c i =
      pairView k alg.initLight ((fr i).toLocal (c i)) ((fr i).toLocal (c j)) := by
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

end Run

/-- The frame of the global axes moved to the origin `v`. -/
def movedFrame (v : P) : Frame := { compassFrame with origin := v }

/-- Local coordinates in the translated frame. -/
theorem movedFrame_toLocal (v x : P) : (movedFrame v).toLocal x = x - v := by
  simp [Frame.toLocal, movedFrame, compassFrame, Matrix.one_mulVec]

/-- Global coordinates from the translated frame. -/
theorem movedFrame_toGlobal (v x : P) : (movedFrame v).toGlobal x = v + x := by
  simp [Frame.toGlobal, movedFrame, compassFrame, Matrix.one_mulVec]

/-! ## Four robots on a line, the two inner ones immobile -/

/-- The places of the four robots on the line, in units of `d`. -/
def place : Fin 4 → ℝ := ![0, 1, 2, 3]

/-- Four robots at `a`, `a + d`, `a + 2d`, `a + 3d`. -/
def line4 (a d : P) : Config 4 := fun i => a + place i • d

/-- Betweenness on the line is betweenness of the places. -/
theorem line4_mem {a d : P} (hd : d ≠ 0) (i j l : Fin 4) :
    line4 a d l ∈ openSegment ℝ (line4 a d i) (line4 a d j) ↔
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y = 1 ∧ x * place i + y * place j = place l := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, e⟩
    refine ⟨x, y, hx, hy, hxy, ?_⟩
    have h : (x * place i + y * place j - place l) • d = 0 := by
      have hy' : y = 1 - x := by linarith
      subst hy'
      rw [← sub_eq_zero] at e
      rw [← e]
      simp only [line4]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hd)
  · rintro ⟨x, y, hx, hy, hxy, h⟩
    refine ⟨x, y, hx, hy, hxy, ?_⟩
    have hy' : y = 1 - x := by linarith
    subst hy'
    simp only [line4]
    rw [← h]
    module

theorem place_zero : place 0 = 0 := rfl
theorem place_one : place 1 = 1 := rfl
theorem place_two : place 2 = 2 := rfl
theorem place_three : place 3 = 3 := rfl

/-- The places are distinct. -/
theorem place_injective : Function.Injective place := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [place] at h)

/-- The four robots stand at distinct points. -/
theorem line4_injective {a d : P} (hd : d ≠ 0) : Function.Injective (line4 a d) := by
  intro i j h
  have h' : (place i - place j) • d = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
  exact place_injective (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hd))

/-- The first robot sees only the second. -/
theorem line4_sees_zero {a d : P} (hd : d ≠ 0) :
    SeesOpaque (line4 a d) 0 1 ∧ ∀ l, l ≠ 0 → l ≠ 1 → ¬ SeesOpaque (line4 a d) 0 l := by
  have h23 : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 → l = 2 ∨ l = 3 := by decide
  constructor
  · intro l h0 h1 h
    obtain ⟨x, y, hx, hy, hxy, e⟩ := (line4_mem hd _ _ _).1 h
    rcases h23 l h0 h1 with rfl | rfl <;>
      simp only [place_zero, place_one, place_two, place_three] at e <;> linarith
  · intro l h0 h1 h
    rcases h23 l h0 h1 with rfl | rfl
    · refine h 1 (by decide) (by decide) ((line4_mem hd _ _ _).2 ⟨1 / 2, 1 / 2, ?_⟩)
      simp only [place_zero, place_one, place_two]; norm_num
    · refine h 1 (by decide) (by decide) ((line4_mem hd _ _ _).2 ⟨2 / 3, 1 / 3, ?_⟩)
      simp only [place_zero, place_one, place_three]; norm_num

/-- The last robot sees only the third. -/
theorem line4_sees_three {a d : P} (hd : d ≠ 0) :
    SeesOpaque (line4 a d) 3 2 ∧ ∀ l, l ≠ 3 → l ≠ 2 → ¬ SeesOpaque (line4 a d) 3 l := by
  have h01 : ∀ l : Fin 4, l ≠ 3 → l ≠ 2 → l = 0 ∨ l = 1 := by decide
  constructor
  · intro l h0 h1 h
    obtain ⟨x, y, hx, hy, hxy, e⟩ := (line4_mem hd _ _ _).1 h
    rcases h01 l h0 h1 with rfl | rfl <;>
      simp only [place_zero, place_one, place_two, place_three] at e <;> linarith
  · intro l h0 h1 h
    rcases h01 l h0 h1 with rfl | rfl
    · refine h 2 (by decide) (by decide) ((line4_mem hd _ _ _).2 ⟨2 / 3, 1 / 3, ?_⟩)
      simp only [place_zero, place_two, place_three]; norm_num
    · refine h 2 (by decide) (by decide) ((line4_mem hd _ _ _).2 ⟨1 / 2, 1 / 2, ?_⟩)
      simp only [place_one, place_two, place_three]; norm_num

/-- The line is one convex layer: peeling removes it. -/
theorem peel_line4 {a d : P} (hd : d ≠ 0) : peelLayer (Finset.univ.image (line4 a d)) = ∅ := by
  have hv : (!₂[-(d 1), d 0] : P) ≠ 0 := by
    intro h
    apply hd
    have h0 := congrArg (fun p : P => p 0) h
    have h1 := congrArg (fun p : P => p 1) h
    simp at h0 h1
    ext x
    fin_cases x <;> simp [h0, h1]
  have hin : ∀ i, inner ℝ (!₂[-(d 1), d 0] : P) (line4 a d i) =
      inner ℝ (!₂[-(d 1), d 0] : P) a := by
    intro i
    simp only [line4, inner_add_right, inner_smul_right]
    have : inner ℝ (!₂[-(d 1), d 0] : P) d = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [this, mul_zero, add_zero]
  refine Finset.sdiff_eq_empty_iff_subset.2 fun p hp => ?_
  refine mem_frozenLayer_of_max hp hv fun q hq => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  rw [hin, hin]

/-- **The line of four with its two inner robots faulty is not an excluded run**, whatever the
times of the faults. -/
theorem line4_not_excluded {a d : P} (hd : d ≠ 0) {pos : ℕ → Config 4} (h0 : pos 0 = line4 a d)
    {D : MobilityData 4} (hD : D.faulty = {1, 2}) : ¬ MobilityExcluded pos D := by
  rintro ⟨b, ⟨hb, -⟩, h⟩
  rw [hD] at hb
  rw [h0] at h
  rcases h with ⟨h, -⟩ | ⟨-, ρ, -, θ, hset⟩ | ⟨h, -⟩ | ⟨T, ⟨j, hj, hne, -⟩, -, hodd, -⟩
  · exact absurd h (by decide)
  · have hn : ∀ i : Fin 4, i ≠ b →
        (place i - place b) ^ 2 * (d 0 ^ 2 + d 1 ^ 2) = ρ ^ 2 := by
      intro i hi
      have : line4 a d i ∈ {p : P | ∃ i, i ≠ b ∧ line4 a d i = p} := ⟨i, hi, rfl⟩
      rw [hset] at this
      obtain ⟨l, hl⟩ := this
      have e0 := congrArg (fun p : P => p 0) hl
      have e1 := congrArg (fun p : P => p 1) hl
      simp [polygonVertex, line4] at e0 e1
      have f0 : (place i - place b) * d 0 = ρ * Real.cos (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 3) := by
        linarith
      have f1 : (place i - place b) * d 1 = ρ * Real.sin (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 3) := by
        linarith
      calc _ = ((place i - place b) * d 0) ^ 2 + ((place i - place b) * d 1) ^ 2 := by ring
        _ = ρ ^ 2 * (Real.cos (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 3) ^ 2 +
            Real.sin (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 3) ^ 2) := by rw [f0, f1]; ring
        _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hz : d 0 ^ 2 + d 1 ^ 2 = 0 := by
      rcases hb with rfl | rfl
      · have h1 := hn 0 (by decide)
        have h2 := hn 3 (by decide)
        simp only [place_zero, place_one, place_three] at h1 h2
        linarith
      · have h1 := hn 0 (by decide)
        have h2 := hn 3 (by decide)
        simp only [place_zero, place_two, place_three] at h1 h2
        linarith
    apply hd
    have z0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have z1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    ext x
    fin_cases x
    · simpa using z0
    · simpa using z1
  · exact absurd (halfTurn_odd (line4_injective hd) h) (by decide)
  · cases j with
    | zero =>
      simp only [Function.iterate_zero, id] at hj
      rw [← hj, Finset.card_image_of_injective _ (line4_injective hd)] at hodd
      exact absurd hodd (by decide)
    | succ j =>
      have he : peelLayer (∅ : Finset P) = ∅ := by simp [peelLayer]
      rw [Function.iterate_succ_apply, peel_line4 hd, Function.iterate_fixed he] at hj
      exact hne.ne_empty hj.symm

/-! ## No one-colour program wins -/

section Programs

variable (u : PlaneUniformProgram axes_mobility_async)

/-- Two robots see each other: the view of robot `i`. -/
theorem viewAt_two (c : Config 2) {i j : Fin 2} (hij : j ≠ i) :
    viewAt ((u.run 2).at 0) (fun _ => movedFrame 0) c i = pairView 2 u.initLight (c i) (c j) := by
  have hex : ∀ l : Fin 2, l ≠ i → l ≠ j → False := by
    clear * - hij
    revert i j
    decide
  rw [viewAt_eq _ _ c hij (fun l h1 h2 => (hex l h1 h2).elim) (fun l h1 h2 => (hex l h1 h2).elim),
    movedFrame_toLocal, movedFrame_toLocal, sub_zero, sub_zero]
  rfl

/-- The frames of the line: the last two robots measure from the origin `2d`. -/
def frames4 (d : P) : Fin 4 → Frame := ![movedFrame 0, movedFrame 0, movedFrame ((2 : ℝ) • d),
  movedFrame ((2 : ℝ) • d)]

/-- **The line never moves**: where both robots of a pair at `c 0`, `c 1` have their own position as
target, so have the two ends of the line through them. -/
theorem line4_still {c : Config 2} (hc : c 1 - c 0 ≠ 0)
    (hs : ∀ i, targetAt ((u.run 2).at 0) (fun _ => movedFrame 0) c i = c i) :
    ∀ i ∉ ({1, 2} : Set (Fin 4)), targetAt ((u.run 4).at 0) (frames4 (c 1 - c 0))
      (line4 (c 0) (c 1 - c 0)) i = line4 (c 0) (c 1 - c 0) i := by
  have h0 := hs 0
  have h1 := hs 1
  unfold targetAt at h0 h1
  rw [viewAt_two u c (by decide : (1 : Fin 2) ≠ 0), movedFrame_toGlobal, zero_add] at h0
  rw [viewAt_two u c (by decide : (0 : Fin 2) ≠ 1), movedFrame_toGlobal, zero_add] at h1
  have l0 : line4 (c 0) (c 1 - c 0) 0 = c 0 := by simp only [line4, place_zero]; module
  have l1 : line4 (c 0) (c 1 - c 0) 1 = c 1 := by simp only [line4, place_one]; module
  have l2 : line4 (c 0) (c 1 - c 0) 2 - (2 : ℝ) • (c 1 - c 0) = c 0 := by
    simp only [line4, place_two]; module
  have l3 : line4 (c 0) (c 1 - c 0) 3 - (2 : ℝ) • (c 1 - c 0) = c 1 := by
    simp only [line4, place_three]; module
  have h03 : ∀ i : Fin 4, i ≠ 1 → i ≠ 2 → i = 0 ∨ i = 3 := by decide
  intro i hi
  rcases h03 i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) with rfl | rfl
  · obtain ⟨s1, s2⟩ := line4_sees_zero (a := c 0) hc
    unfold targetAt
    rw [viewAt_eq _ _ _ (by decide) s1 s2]
    show (movedFrame 0).toGlobal (((u.run 4).at 0).compute (pairView 4 u.initLight
      ((movedFrame 0).toLocal _) ((movedFrame 0).toLocal _))).2.2 = _
    rw [movedFrame_toLocal, movedFrame_toLocal, sub_zero, sub_zero, movedFrame_toGlobal, zero_add,
      l0, l1]
    exact h0
  · obtain ⟨s1, s2⟩ := line4_sees_three (a := c 0) hc
    unfold targetAt
    rw [viewAt_eq _ _ _ (by decide) s1 s2]
    show (movedFrame ((2 : ℝ) • (c 1 - c 0))).toGlobal (((u.run 4).at 0).compute
      (pairView 4 u.initLight ((movedFrame ((2 : ℝ) • (c 1 - c 0))).toLocal _)
        ((movedFrame ((2 : ℝ) • (c 1 - c 0))).toLocal _))).2.2 = _
    rw [movedFrame_toLocal, movedFrame_toLocal, movedFrame_toGlobal, l2, l3]
    exact (congrArg (fun x => (2 : ℝ) • (c 1 - c 0) + x) h1).trans
      ((add_comm _ _).trans (sub_eq_iff_eq_add.1 l3).symm)

/-- **No one-colour program wins** on a start of two robots and on every line of four. -/
theorem no_winner (hsub : ∀ a b : Fin u.c, a = b) {c₀ : Config 2} (h2 : Wins ((u.run 2).at 0) c₀)
    (h4 : ∀ c : Config 4, Function.Injective c → Wins ((u.run 4).at 0) c) : False := by
  obtain ⟨c, hc, hs⟩ := exists_still (alg := (u.run 2).at 0) (fun _ => movedFrame 0) (by decide)
    hsub h2
  have hd : c 1 - c 0 ≠ 0 := fun h => by simpa using hc (sub_eq_zero.1 h)
  have hconst := syncRun_const (alg := (u.run 4).at 0) (frames4 (c 1 - c 0)) hsub
    (line4_still u hd hs)
  obtain ⟨h0, hfr, hfair⟩ := syncRun_ok (alg := (u.run 4).at 0) (frames4 (c 1 - c 0)) (by decide)
    (line4 (c 0) (c 1 - c 0)) ⟨{1, 2}, fun _ => 0⟩
  have hcard : ({1, 2} : Set (Fin 4)).ncard < 4 := by
    rw [Set.ncard_pair (by decide)]; decide
  obtain ⟨T, -, -, hsee⟩ := h4 _ (line4_injective hd) (syncRun (frames4 (c 1 - c 0)) ((u.run 4).at 0)
    (line4 (c 0) (c 1 - c 0)) ⟨{1, 2}, fun _ => 0⟩)
    ⟨h0, hfr, hcard, line4_not_excluded hd (funext fun i => hconst 0 i) rfl, hfair⟩
  have hmem : ∀ i : Fin 4, i ∉ ({1, 2} : Set (Fin 4)) → i ∈ correctSet (syncRun (frames4 (c 1 - c 0))
      ((u.run 4).at 0) (line4 (c 0) (c 1 - c 0)) ⟨{1, 2}, fun _ => 0⟩).data := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have h03 := hsee T le_rfl 0 (hmem 0 (by simp)) 3 (hmem 3 (by simp)) (by decide)
  rw [show (syncRun (frames4 (c 1 - c 0)) ((u.run 4).at 0) (line4 (c 0) (c 1 - c 0))
    ⟨{1, 2}, fun _ => 0⟩).posAt T = line4 (c 0) (c 1 - c 0) from funext fun i => hconst T i] at h03
  exact (line4_sees_zero hd).2 3 (by decide) (by decide) h03

end Programs

/-! ## The row -/

/-- The run of a team-free program on a team of at least two robots. -/
theorem uniformRun_eq (u : model_mobility_async.Algo) {k : ℕ}
    (hT : TeamOk goal_mobility_async.team k) :
    Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      u () k = ⟨k, u.1.run k, u.2 k hT⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left hT

/-- The world of the start `c`. -/
def world {k : ℕ} (hk : 2 ≤ k) (c : Config k) (hc : Function.Injective c) :
    model_mobility_async.World := ⟨⟨k, ⟨c, 0⟩⟩, ⟨hk, trivial, hc, hc⟩⟩

/-- Every program is admitted on every world of at least two robots. -/
theorem admits_world (u : model_mobility_async.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) : model_mobility_async.admits u (world hk c hc) := by
  show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).admits
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k)
    (world hk c hc)
  rw [uniformRun_eq u hk]
  rfl

/-- A program that solves the world of `c` wins from `c`. -/
theorem wins_of_solves (u : model_mobility_async.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) (h : model_mobility_async.Solves u (world hk c hc)) :
    Wins ((u.1.run k).at 0) c := by
  have h' : (Compose.modelOf axes_mobility_async goal_mobility_async
      readings_mobility_async).Solves
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k)
    (world hk c hc) := h
  rw [uniformRun_eq u hk] at h'
  obtain ⟨-, h''⟩ := h'
  rw [ite_eq_left readings_mobility_async_events] at h''
  exact fun r hr => h'' rfl r hr

/-- The colours of a program on a world. -/
theorem colours_world (u : model_mobility_async.Algo) {k : ℕ} (hk : 2 ≤ k) (c : Config k)
    (hc : Function.Injective c) : model_mobility_async.coloursAt u (world hk c hc) = u.1.c := by
  show readings_mobility_async.colours
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k).2.1.c = _
  rw [uniformRun_eq u hk]
  rfl

/-- **The row, at the repaired model**: with mobility faults, no team-free program with at most one
colour meets the goal on every instance.  Own argument through two mobility faults (module docstring). -/
theorem obligation_lb_DiLuna2017Mutual_mobility_async_0_discharged :
    Claims.mutual_visibility.obligation_lb_DiLuna2017Mutual_mobility_async_0
      model_mobility_async model_mobility_async_assumptions_list := by
  rintro ⟨u, C, -, hcol, -, -, hall⟩
  have hcov : ∀ {k : ℕ} (hk : 2 ≤ k) (c : Config k) (hc : Function.Injective c),
      Covers model_mobility_async Bound.finite C u (world hk c hc) ∧ True :=
    fun hk c hc => ⟨⟨admits_world u hk c hc, trivial⟩, trivial⟩
  have hc1 : u.1.c ≤ 1 :=
    (colours_world u le_rfl pairStart pairStart_injective).ge.trans
      (hcol _ (hcov le_rfl pairStart pairStart_injective))
  exact no_winner u.1 (fun a b => Fin.ext (by omega))
    (wins_of_solves u le_rfl pairStart pairStart_injective
      (hall _ (hcov le_rfl pairStart pairStart_injective)))
    (fun c hc => wins_of_solves u (by decide) c hc (hall _ (hcov (by decide) c hc)))

/-- **Non-vacuity**: a one-colour program (the idle one) is covered by the row and meets the goal
on an instance of its class. -/
theorem lb_DiLuna2017Mutual_mobility_async_0_met :
    ∃ u : model_mobility_async.Algo, ∃ w : model_mobility_async.World,
      Covers model_mobility_async Bound.finite 0 u w ∧ model_mobility_async.coloursAt u w ≤ 1 ∧
        model_mobility_async.Solves u w :=
  ⟨idleUniform 2, world le_rfl pairStart pairStart_injective,
    ⟨admits_world _ _ _ _, trivial⟩, (colours_world _ _ _ _).le,
    mobility_async_idle_two_solves _ rfl⟩

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.Lower
