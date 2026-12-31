module

public import MobilityMatters.Survey.MutualVisibility.Proofs
public import MobilityMatters.Survey.MutualVisibility.Models.Crash

@[expose] public section

/-!
# Mutual visibility, variant `crash`: the two sanity facts of the model

Hub task 289 (audit of the variants `byzantine`, `crash` and `crash-one-axis`), Step 2: the
coordinator ruling of 23 Nov 2026 asks to machine-check the sanity facts of the contract.  The
model is `model_crash` (`Survey/MutualVisibility/Models/Crash.lean`, generated):
[Aljohani2018Faults], SSYNC, lights, compass, rigid moves, opaque point robots, one crash fault
(`faults = crash`, budget 1).  A crashed robot keeps its position and its light
(`Common.CrashesAt`), and the goal is read for **every** crash witness of the run
(`Assemble/Plane/Assumptions/Model/Faults/Crash.lean`, `correctly`).

1. **Some algorithm meets the goal on an admitted instance.**  The idle program of two robots
   meets the goal on every admitted instance of team two, for every crash witness: the correct
   robots never move, and two robots always see each other (`crash_idle_two_solves`); in the
   uniform model of the variant, `crash_two_metT`.
2. **Not every algorithm does.**  On the collinear start `(0,0)`, `(2,0)`, `(1,0)` of three
   robots (`Proofs.byzInstance`), the run in which every robot is active in every round, with
   the compass frame, and no robot crashes is admitted (`syncRun_admitted`).  Under the idle
   program the robot `2` stays at the midpoint of the robots `0` and `1`, which therefore never
   see each other (`crash_idle_three_not_solves`); in the uniform model, `crash_idle_not_solves`.

The witnesses are degenerate as algorithms: they show only that the model is neither empty nor
trivial, not any result of the family.  The two facts of the model of `byzantine` are
`Proofs.byzantine_two_metT` (team two) and `Proofs.byzantine_questionT` (no program meets the
goal on team three, [Aljohani2018Faults] Theorem 6.1).

| fact | Lean name | status |
|---|---|---|
| some algorithm meets the goal on an admitted instance (idle program, team 2) | `crash_two_metT` | PROVED |
| not every algorithm does (idle program, team 3, collinear start, no crash) | `crash_idle_not_solves` | PROVED |
| the idle program of team 2 keeps every robot, crashed or not, still: the all-robots collision reading (`.all`, hub task 725) | `crash_idle_two_all` | PROVED |
| the survey rows of the variant | `Claims.mutual_visibility.*_crash*` | not proved here (audit) |

[Aljohani2018Faults]: https://doi.org/10.15803/ijnc.8.1_32
-/

namespace MobilityMatters.Survey.MutualVisibility.CrashSanity

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Assemble.Plane
  MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Proofs (idleAlgo idle_pos_const mvFrom_two_still
  teamOk_two byzStart byzStart_injective byzInstance exists_world_two)
open MobilityMatters.Assemble.Plane.Compose (compose composeT composeT_admits
  composeT_met_exact_of_old uniformRun)

noncomputable section

/-! ## Some algorithm meets the goal -/

/-- A robot is correct exactly when it is outside the crashed set. -/
theorem mem_correctRobots {k : ℕ} {F : Set (Fin k)} {i : Fin k} :
    i ∈ correctRobots F ↔ i ∉ F := by
  classical
  unfold correctRobots
  simp

/-- **The idle program of two robots meets the goal** in every admitted instance of team two,
against every admitted run and every crash witness: the correct robots never move, so they never
collide, they stand still, and two robots always see each other. -/
theorem crash_idle_two_solves (w : (compose axes_crash goal_crash parts_crash).World)
    (hw : w.1.1 = 2) :
    (compose axes_crash goal_crash parts_crash).Solves
      (idleAlgo axes_crash goal_crash 2 teamOk_two) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  refine ⟨rfl, fun h e he0 _ _ _ => ?_⟩
  have hinj : Function.Injective inst.start := hwf.2.2
  show ∀ d : CrashData e,
    AtMostFaulty (MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.crashBudget axes_crash 2)
      d.crashed →
    ∃ T, mutualVisibilityFrom .terminating (correctRobots d.crashed) (fun t i => (e.conf t i).1.1) T
  intro d _
  refine ⟨0, mvFrom_two_still .terminating _ _ inst.start hinj (fun h => nomatch h) ?_⟩
  intro t i hi
  have hiF : i ∉ d.crashed := mem_correctRobots.1 hi
  show (e.conf t i).1.1 = inst.start i
  rw [idle_pos_const axes_crash e i (fun t => d.correct t i hiF) t, he0]
  rfl

/-! ## The all-robots collision reading (hub task 725, #289 C1)

Once the model of `crash` reads collisions against every robot, crashed ones included
(`CollisionScope.all`, `Assemble/Plane/Assumptions/Family/MutualVisibility/Goal.lean`),
`crash_idle_two_solves` is re-proved with `crash_idle_two_all`: under the idle program a robot
never moves before its crash (it follows the program) nor after it (`CrashesAt` freezes it). -/

/-- **Under the idle program every robot stays on its start point, crashed or not**: a correct
robot follows the idle program; a crashed one follows it until its crash round and is frozen
from then on. -/
theorem idle_pos_const_crash (axes : PlaneAxes) {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k))
    (d : CrashData e) (i : Fin k) (t : ℕ) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      by_cases hi : i ∈ d.crashed
      · obtain ⟨hbefore, hafter⟩ := d.crashes i hi
        by_cases ht : t < d.crashAt i
        · rw [hbefore t ht]
          exact Survey.PatternFormation.Scope.idle_step_pos axes (e.sched t) (e.adv t) (e.conf t) i
        · rw [hafter t (not_lt.1 ht)]
      · rw [d.correct t i hi]
        exact Survey.PatternFormation.Scope.idle_step_pos axes (e.sched t) (e.adv t) (e.conf t) i

/-- The idle program of two robots from an injective start meets the current goal on the
**whole team**, in every reading, for every crash witness of the run. -/
theorem idle_two_univ (axes : PlaneAxes) (e : PlaneRun axes (idlePlaneAlgo axes 2))
    (d : CrashData e) (r : VisibilityReading) (s : Config 2) (hs : Function.Injective s)
    (hfat : r = .fat → FatConfig s) (he0 : ∀ i, (e.conf 0 i).1.1 = s i) :
    mutualVisibilityFrom r Finset.univ (fun t i => (e.conf t i).1.1) 0 :=
  mvFrom_two_still r _ _ s hs hfat fun t i _ => (idle_pos_const_crash axes e d i t).trans (he0 i)

/-- **The idle program of two robots meets the all-robots goal** (`CollisionScope.all`) on the
correct robots of every crash witness, from round `0`: no robot ever collides with any robot,
crashed ones included, the correct robots stand still and see each other.  With
`he0 := fun i => by rw [he0]; rfl` and `r := .terminating` this is the goal of
`crash_idle_two_solves` once the model of `crash` reads `.all` (coordinator 2b). -/
theorem crash_idle_two_all (axes : PlaneAxes) (e : PlaneRun axes (idlePlaneAlgo axes 2))
    (d : CrashData e) (r : VisibilityReading) (s : Config 2) (hs : Function.Injective s)
    (hfat : r = .fat → FatConfig s) (he0 : ∀ i, (e.conf 0 i).1.1 = s i) :
    mutualVisibilityFromScoped .all r (correctRobots d.crashed) (fun t i => (e.conf t i).1.1) 0 :=
  mutualVisibilityFromScoped_all_of_univ (idle_two_univ axes e d r s hs hfat he0)

/-- **Sanity fact 1, in the uniform model of the variant**: the uniformization of the idle
program of two robots meets the goal on a covered instance of team two. -/
theorem crash_two_metT : QuestionOnT.Met model_crash (fun _ => True) (Bound.exact 2) := by
  obtain ⟨w, hw⟩ := exists_world_two axes_crash goal_crash rfl
  exact composeT_met_exact_of_old parts_crash rfl (idleAlgo axes_crash goal_crash 2 teamOk_two)
    w hw.symm (crash_idle_two_solves w hw)

/-! ## Not every algorithm meets the goal -/

/-- The collinear instance of three robots, as a world of the model of the variant. -/
def lineWorld : (compose axes_crash goal_crash parts_crash).World :=
  ⟨⟨3, byzInstance⟩, ⟨show 2 ≤ 3 by omega, trivial, byzStart_injective⟩⟩

section Run

variable (alg : PlaneAlgo axes_crash 3)

/-- The configurations of the fully synchronous run: every robot is active in every round, with
the common compass frame. -/
def syncConf (c0 : Configuration (PlaneAlgo.system axes_crash alg)
    (planeState axes_crash.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_crash alg) (planeState axes_crash.memory)
  | 0 => c0
  | t + 1 => step (PlaneAlgo.system axes_crash alg) (PlaneAlgo.algorithm axes_crash alg)
      Set.univ (Compose.compassAdv 3) (syncConf c0 t)

/-- The **fully synchronous run** of the engine from `c0`. -/
def syncRun (c0 : Configuration (PlaneAlgo.system axes_crash alg)
    (planeState axes_crash.memory)) : PlaneRun axes_crash alg where
  conf := syncConf alg c0
  sched := fun _ => Set.univ
  adv := fun _ => Compose.compassAdv 3

variable (c0 : Configuration (PlaneAlgo.system axes_crash alg) (planeState axes_crash.memory))

/-- Every robot follows the program in every round of the run. -/
theorem syncRun_follows (t : ℕ) (i : Fin 3) : (syncRun alg c0).FollowsStep t i := rfl

/-- The crash witness with **no crash**. -/
def noCrash : CrashData (syncRun alg c0) where
  crashed := ∅
  crashAt := fun _ => 0
  correct := fun t i _ => syncRun_follows alg c0 t i
  crashes := by
    intro i hi
    simp at hi

/-- The run has at most `f` crashed robots, for every `f`: the witness with no crash. -/
theorem syncRun_crashFaults (f : ℕ) : CrashFaults f (syncRun alg c0) :=
  ⟨noCrash alg c0, ⟨Set.finite_empty, by simp [noCrash]⟩⟩

/-- **The run is admitted**: its schedule is SSYNC (every robot in every round), its frames are
the common compass frame, and it has no crash. -/
theorem syncRun_admitted :
    (parts_crash.readings axes_crash goal_crash).sched _ _ (syncRun alg c0) ∧
      (parts_crash.readings axes_crash goal_crash).frames _ _ (syncRun alg c0) ∧
      (parts_crash.readings axes_crash goal_crash).faults _ _ (syncRun alg c0) := by
  refine ⟨?_, parts_crash.frames_of_one
    (fun _ _ => Compose.framesOf_compassFrame_mem axes_crash.frames) (fun _ _ => rfl),
    syncRun_crashFaults alg c0 _⟩
  show IsSSync (fun _ => (Set.univ : Set (Fin 3)))
  exact IsFSync.isSSync (fun _ => rfl)

/-- The positions of the run. -/
def linePos : ℕ → Config 3 := fun t i => ((syncRun alg c0).conf t i).1.1

end Run

/-- **The idle program of three robots fails on the collinear start**: in the fully synchronous
run with no crash the robot `2` stays at the midpoint of the robots `0` and `1`, which never see
each other, and the witness with no crash is one the goal must accept. -/
theorem crash_idle_three_not_solves :
    ¬ (compose axes_crash goal_crash parts_crash).Solves
      (idleAlgo axes_crash goal_crash 3 (show 2 ≤ 3 by omega)) lineWorld := by
  rintro ⟨-, hs⟩
  let a : PlaneAlgo axes_crash 3 := (PlaneProgram.ofAlgo (idlePlaneAlgo axes_crash 3)).at 0
  let c0 := PlaneInstance.initialConf axes_crash a rfl byzInstance
  have hadm := syncRun_admitted a c0
  have hgoal := hs rfl (syncRun a c0) rfl hadm.1 hadm.2.1 hadm.2.2
  have hpos : ∀ t i, linePos a c0 t i = byzStart i := fun t i =>
    (idle_pos_const axes_crash (k := 3) (syncRun a c0) i (fun t => syncRun_follows a c0 t i) t).trans rfl
  have hmid : ∀ t, linePos a c0 t 2 =
      _root_.midpoint ℝ (linePos a c0 t 0) (linePos a c0 t 1) := by
    intro t
    rw [hpos, hpos, hpos]
    rfl
  have h' : ∀ d : CrashData (syncRun a c0),
      AtMostFaulty (MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.crashBudget axes_crash 3)
        d.crashed →
      ∃ T, mutualVisibilityFrom .terminating (correctRobots d.crashed) (linePos a c0) T := hgoal
  obtain ⟨T, -, -, hsee⟩ := h' (noCrash a c0) ⟨Set.finite_empty, by simp [noCrash]⟩
  have h0 : (0 : Fin 3) ∈ correctRobots (noCrash a c0).crashed :=
    mem_correctRobots.2 (by simp [noCrash])
  have h1 : (1 : Fin 3) ∈ correctRobots (noCrash a c0).crashed :=
    mem_correctRobots.2 (by simp [noCrash])
  exact Readiness.pair_never_sees_of_midpoint (linePos a c0) hmid T
    (hsee T le_rfl 0 h0 1 h1 (by decide))

/-- **Sanity fact 2, in the uniform model of the variant**: not every program meets the goal on
every admitted instance; the uniformization of the idle program fails on the collinear start of
three robots. -/
theorem crash_idle_not_solves :
    ∃ u : model_crash.Algo, ∃ w : model_crash.World,
      model_crash.admits u w ∧ ¬ model_crash.Solves u w := by
  let alg : (compose axes_crash goal_crash parts_crash).Algo :=
    idleAlgo axes_crash goal_crash 3 (show 2 ≤ 3 by omega)
  refine ⟨parts_crash.uniformOf rfl alg, lineWorld,
    composeT_admits parts_crash rfl _ lineWorld, ?_⟩
  change ¬ (compose axes_crash goal_crash parts_crash).Solves
    (uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) (parts_crash.uniformOf rfl alg) ()
      lineWorld.1.1) lineWorld
  rw [show lineWorld.1.1 = alg.1 from rfl, parts_crash.uniformRun_ofProgram (axes := axes_crash) (goal := goal_crash) rfl]
  exact crash_idle_three_not_solves

end

end MobilityMatters.Survey.MutualVisibility.CrashSanity
