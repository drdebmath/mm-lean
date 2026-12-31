module

public import MobilityMatters.Assemble.Plane.Assumptions.PartsOf
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Scattering.ExecutionFacts

@[expose] public section

/-!
# Scattering: the co-located impossibility, over every admitted model (hub task 1807)

The generic part of `Survey/Scattering/Proofs.lean`, moved here on 3 Dec 2026 (hub task 1807)
so that the row files of the family need not import the generated models of every variant.
It reads the **current** models of the family: point robots, transparent, fault-free, with no
coins (the state of an oblivious robot is `Unit`), so the program is deterministic.

**[Dieudonne2009Scatter] §3.1, Lemma 1** (PDF p. 3): for every program of every team `k ≥ 2`
of every fault-free, transparent scattering model whose scheduler is not the sequential one,
the start with all the robots on one point is an admitted instance with an admitted run -- the
FSYNC run in which the adversary gives every robot the same frame -- in which the robots never
stand on distinct points (`colocated_unsolvable`, `no_solver`, `no_solverT`).  The generic
shapes follow: no claim, colour complexity or tightness holds, and every time lower bound holds
vacuously, on the fixed-team (`not_claim`, `question`, ...) and on the uniform models
(`questionT`, `not_claimT`, `not_colourComplexityT`, `not_thetaBoundTimeT`,
`needsOmegaTimeT_vacuous`).  Probabilistic algorithms (Thm 5, PDF p. 5) are outside this file.

The file imports no generated variant model and not `Survey/PatternFormation/Scope.lean`: the
home run is the one of `Survey/PatternFormation/ExecutionFacts.lean`.  The names and the
statements are unchanged, in the namespace `MobilityMatters.Survey.Scattering.Proofs`.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
-/

namespace MobilityMatters.Survey.Scattering.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs
  MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering
open MobilityMatters.Assemble.Plane.Compose (compose composeT Parts Admitted composeT_admits
  composeT_questionT_of_question compose_instances_exist)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf bodyOf goalOf framesOf memoryOf_access
  faultsOf_none)

/-- The teams of the plane families have at least two robots (a private copy of
`Survey.PatternFormation.Scope.teamOk_two_le`, which lives in a file this one does not import). -/
private theorem teamOk_two_le {t : Team} {k : ℕ} (h : TeamOk t k) : 2 ≤ k := by
  cases t <;> simp [TeamOk, MobilityMatters.Problems.GatherAny,
      MobilityMatters.Problems.GatherTwo, MobilityMatters.Problems.GatherThreePlus] at h <;> omega

/-- The goal of a scattering goal record is the goal file of the family `scattering` (the
scattering case of the `goalOf_*` lemmas of `Assumptions/PartsOf.lean`; 16 Nov 2026, task 90, round 4). -/
theorem goalOf_scattering {goal : PlaneGoal} (hg : goal.family = .scattering) :
    goalOf goal = Assumptions.Family.Scattering.Goal.meaning goal := by
  unfold goalOf; rw [hg]

/-! ## The co-located start -/

/-- The **co-located instance** of `k` robots: all of them at the origin.  The family reads
no pattern; the instance carries the empty one. -/
noncomputable def colocatedInst (k : ℕ) : PlaneInstance k :=
  ⟨fun _ => !₂[0, 0], 0⟩

/-- **The co-located start is an instance** of every scattering model of point robots, for
every team the family admits: the family removes multiplicities, so its starts may have
them.  (Read by the parts of the axes since 16 Nov 2026, task 90, round 4.) -/
theorem colocated_wellFormed (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .scattering) (hb : axes.body = .point) {k : ℕ}
    (hT : TeamOk goal.team k) :
    (partsOf axes goal).WellFormed axes goal ⟨k, colocatedInst k⟩ := by
  refine ⟨hT, ?_, ?_⟩
  · show (bodyOf axes.body).holds _
    rw [hb]; exact trivial
  · show (goalOf goal).start axes _ _
    rw [goalOf_scattering hfam]; exact trivial

/-- `k ≥ 2` robots on one point are not scattered. -/
theorem not_injective_const {k : ℕ} (hk : 2 ≤ k) (p : P) :
    ¬ Function.Injective (fun _ : Fin k => p) := by
  intro h
  have h01 := h (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl
  exact absurd (congrArg Fin.val h01) (by simp)

/-! ## The adversary of [Dieudonne2009Scatter]: one frame, every robot in every round -/

section Home

variable {k : ℕ}

/-- The home frame is allowed by every value of the `frames` axis, read by the frames meaning
of the value (restated 16 Nov 2026, task 90, round 4, from the legacy group). -/
theorem homeFrame_mem_group (fr : PlaneFrames) (p : P) :
    (Survey.PatternFormation.Scope.homeFrame p).similarity ∈ (framesOf fr).group.frames := by
  change (1 : Common.Plane.Similarity) ∈ (framesOf fr).group.frames
  exact (framesOf fr).group.frames.one_mem

/-- **The home run is admitted** by every fault-free model whose scheduler is not the
sequential one: its schedule is the FSYNC one (an SSYNC schedule, and the trace of a fair
asynchronous execution), its frames are allowed by every value of the `frames` axis, and it
has no fault.  (Restated 16 Nov 2026, task 90, round 4, over the readings of the parts of the
axes, for every goal record: the scheduler, frames and faults readings do not read the goal.) -/
theorem homeExec_admitted_any (axes : PlaneAxes) (palg : PlaneAlgo axes k) (hk : 0 < k)
    (hsch : axes.scheduler ≠ .sequential) (hfl : axes.faults = .none)
    (c0 : Configuration (PlaneAlgo.system axes palg) (planeState axes.memory))
    (goal : PlaneGoal) :
    ((partsOf axes goal).readings axes goal).sched _ _
        (Survey.PatternFormation.Scope.homeExec axes palg c0).toRun ∧
      ((partsOf axes goal).readings axes goal).frames _ _
        (Survey.PatternFormation.Scope.homeExec axes palg c0).toRun ∧
      ((partsOf axes goal).readings axes goal).faults _ _
        (Survey.PatternFormation.Scope.homeExec axes palg c0).toRun := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hfair : (Survey.PatternFormation.Scope.homeExec axes palg c0).sched.Fair :=
    fun _ t => ⟨t, le_rfl, trivial⟩
  have hFS : IsFSync (Survey.PatternFormation.Scope.homeExec axes palg c0).sched :=
    fun _ => rfl
  refine ⟨?_, (partsOf axes goal).frames_of_one
      (fun t i => homeFrame_mem_group axes.frames _) (fun t i => rfl),
    ((partsOf axes goal).none_holdsRun _ (faultsOf_none hfl)).2
      (Survey.PatternFormation.Scope.homeExec axes palg c0).noFaults⟩
  show (SplitCheck.schedulerOf axes.scheduler).round _
  cases hs : axes.scheduler with
  | fsync => exact hFS
  | ssync => exact hFS.isSSync
  | sequential => exact absurd hs hsch
  | kAsync k => exact ⟨hfair, Execution.isFairTrace _ hfair⟩
  | async => exact ⟨hfair, Execution.isFairTrace _ hfair⟩

end Home

/-! ## The impossibility ([Dieudonne2009Scatter] §3.1, Lemma 1) -/

/-- **[Dieudonne2009Scatter] §3.1, Lemma 1, in the engine of the model.**  In every
fault-free, transparent scattering model whose scheduler is not the sequential one, for every
program of every team `k ≥ 2`, the co-located start has an **admitted** run -- it starts at
the instance's configuration, its schedule is the FSYNC one, its frames are allowed and it has
no fault -- in which the goal of the family fails.  The adversary is the one of the paper: the
same frame for every robot, and every robot activated in every round.  (Read by the parts of the
axes since 16 Nov 2026, task 90, round 4.) -/
theorem colocated_unsolvable (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .scattering) (ho : axes.opacity = .transparent)
    (hsch : axes.scheduler ≠ .sequential) (hfl : axes.faults = .none)
    (hr : ∀ V, goal.scatterRadius = some V → 0 ≤ V) {k : ℕ} (hk : 2 ≤ k)
    (prog : PlaneProgram axes k) :
    ∃ e : PlaneRun axes (prog.at (colocatedInst k).pattern),
      Admitted ((partsOf axes goal).readings axes goal) prog rfl (colocatedInst k) e ∧
        ¬ ((partsOf axes goal).readings axes goal).goalRun _ _ e (colocatedInst k).pattern := by
  let c0 := PlaneInstance.initialConf axes (prog.at (colocatedInst k).pattern) rfl
    (colocatedInst k)
  refine ⟨(Survey.PatternFormation.Scope.homeExec axes _ c0).toRun,
    ⟨rfl, homeExec_admitted_any axes _ (by omega) hsch hfl c0 goal⟩, ?_⟩
  have h0 : ∀ i j, c0 i = c0 j := fun _ _ => rfl
  show ¬ (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults _ _
  rw [show (partsOf axes goal).goal = _ from goalOf_scattering hfam,
    show (partsOf axes goal).faults = _ from faultsOf_none hfl]
  exact home_not_scatteringHolds axes ho hk _ c0 h0 goal.scatterRadius hr

/-- **The scattering goal is closed under reading the run at the times `K t`** (`K ≥ 1`): the
scattering case of the legacy `PlaneGoal.holds_subsample`, copied (16 Nov 2026, task 90). -/
theorem scatteringHolds_subsample (r : Option ℝ) {m : ℕ} {c : ℕ → Config m} {K : ℕ}
    (hK : 0 < K) (h : scatteringHolds r c) : scatteringHolds r (fun t => c (K * t)) := by
  have key : Survey.Scattering.Scatters c → Survey.Scattering.Scatters (fun t => c (K * t)) := by
    rintro ⟨T, hinj, hst⟩
    have hKT : T ≤ K * T := Nat.le_mul_of_pos_left T hK
    refine ⟨T, by simpa [hst _ hKT] using hinj, fun t ht => ?_⟩
    show c (K * t) = c (K * T)
    rw [hst _ (le_trans ht (Nat.le_mul_of_pos_left t hK)), hst _ hKT]
  cases r with
  | none => exact key h
  | some V =>
      intro h0
      obtain ⟨hs, hcon⟩ := h (by simpa using h0)
      exact ⟨key hs, fun t => hcon _⟩

/-- **No algorithm of such a model meets the goal in every instance it admits**: the
co-located start of its team is an admitted instance that it does not solve. -/
theorem no_solver (axes : PlaneAxes) (goal : PlaneGoal)
    (hext : axes.keepLight = false ∧ axes.terminate = false)
    (hfam : goal.family = .scattering) (hb : axes.body = .point)
    (ho : axes.opacity = .transparent) (hsch : axes.scheduler ≠ .sequential ∧ axes.scheduler.boundedAsync = false)
    (hfl : axes.faults = .none) (hr : ∀ V, goal.scatterRadius = some V → 0 ≤ V)
    (alg : (compose axes goal (partsOf axes goal)).Algo) :
    ∃ w : (compose axes goal (partsOf axes goal)).World,
      (compose axes goal (partsOf axes goal)).admits alg w ∧
        ¬ (compose axes goal (partsOf axes goal)).Solves alg w := by
  obtain ⟨k, prog, hadm⟩ := alg
  have hk : 2 ≤ k := teamOk_two_le hadm.2.2
  refine ⟨⟨⟨k, colocatedInst k⟩, colocated_wellFormed axes goal hfam hb hadm.2.2⟩, rfl, ?_⟩
  intro hS
  by_cases hev : ((partsOf axes goal).readings axes goal).events
  · -- event runs (11 Nov 2026): the home run is a fair round run, hence an event run
    let c0 := PlaneInstance.initialConf axes (prog.at (colocatedInst k).pattern) rfl
      (colocatedInst k)
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨-, hs⟩ := hS
    simp only [hev, ↓reduceIte] at hs
    let ex := (Survey.PatternFormation.Scope.homeExec axes _ c0).toW
      (Assemble.PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ hext.1))
    have hgoal := hs rfl _ _ ((partsOf axes goal).eventAdmitted_wrun (show 0 < k by omega)
      (faultsOf_none hfl) (PlaneAlgo.noHalt_of_axes _ hext.2) ex rfl
      (fun _ t => ⟨t, le_rfl, trivial⟩)
      (PlaneUnit.withUnit_intro (fun t i => homeFrame_mem_group axes.frames _)
        (PlaneUnit.holds_of_one _ (fun _ _ => rfl)))
      (SplitCheck.schedulerOf_eventRun hsch.2))
    rw [show (partsOf axes goal).goal = _ from goalOf_scattering hfam,
      show (partsOf axes goal).faults = _ from faultsOf_none hfl] at hgoal
    have hsc : scatteringHolds goal.scatterRadius
        (PlaneEventRun.posAt (axes := axes) ex.run) := hgoal
    have hsub := scatteringHolds_subsample _ (K := 3 * k) (by omega) hsc
    have heq : (fun t => PlaneEventRun.posAt (axes := axes) ex.run (3 * k * t)) =
        (fun t i => ((Survey.PatternFormation.Scope.homeExec axes _ c0).toRun.conf t i).1.1 :
          ℕ → Config k) := by
      funext t i
      exact congrArg Prod.fst (congrFun (ex.run_seen (by omega) t) i)
    rw [heq] at hsub
    exact home_not_scatteringHolds axes ho hk _ c0 (fun _ _ => rfl) goal.scatterRadius hr hsub
  obtain ⟨-, hs⟩ := hS
  split_ifs at hs
  obtain ⟨e, he, hne⟩ := colocated_unsolvable axes goal hfam ho hsch.1 hfl hr hk prog
  exact hne (hs rfl e he.1 he.2.1 he.2.2.1 he.2.2.2)

section Shapes

variable (axes : PlaneAxes) (goal : PlaneGoal)
    (hext : axes.keepLight = false ∧ axes.terminate = false)
    (hfam : goal.family = .scattering) (hb : axes.body = .point)
    (ho : axes.opacity = .transparent) (hsch : axes.scheduler ≠ .sequential ∧ axes.scheduler.boundedAsync = false)
    (hfl : axes.faults = .none) (hr : ∀ V, goal.scatterRadius = some V → 0 ≤ V)
include hext hfam hb ho hsch hfl hr

/-- No claim of such a model holds. -/
theorem not_claim (a c b t : Bound (compose axes goal (partsOf axes goal)).World) :
    ¬ Claim (compose axes goal (partsOf axes goal)) a c b t := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hw, hns⟩ := no_solver axes goal hext hfam hb ho hsch hfl hr alg
  exact hns (hall w hw)

/-- The impossibility, in the shape of the framework. -/
theorem question (a c b t : Bound (compose axes goal (partsOf axes goal)).World) :
    Question (compose axes goal (partsOf axes goal)) a c b t :=
  not_claim axes goal hext hfam hb ho hsch hfl hr a c b t

/-- Every time lower bound of such a model holds **vacuously**: no algorithm solves every
instance it admits. -/
theorem needsOmegaTime_vacuous (f : (compose axes goal (partsOf axes goal)).World → ℕ) :
    NeedsOmegaTime (compose axes goal (partsOf axes goal)) f := by
  intro alg hall
  obtain ⟨w, hw, hns⟩ := no_solver axes goal hext hfam hb ho hsch hfl hr alg
  exact absurd (hall w hw) hns

/-- No colour complexity of such a model holds: there is no solver. -/
theorem not_colourComplexity (c : ℕ) : ¬ ColourComplexityIs (compose axes goal (partsOf axes goal)) c := by
  rintro ⟨⟨alg, -, -, hall⟩, -⟩
  obtain ⟨w, hw, hns⟩ := no_solver axes goal hext hfam hb ho hsch hfl hr alg
  exact hns (hall w hw)

/-- No tightness of such a model holds: its upper half is a claim. -/
theorem not_thetaBoundTime (a c b t : Bound (compose axes goal (partsOf axes goal)).World)
    (f : (compose axes goal (partsOf axes goal)).World → ℕ) :
    ¬ ThetaBoundTime (compose axes goal (partsOf axes goal)) a c b t f :=
  fun h => not_claim axes goal hext hfam hb ho hsch hfl hr a c b t h.1

end Shapes

/-! ## The team-from-instance models (6 Nov 2026)

The generated models have the team in the instance since 6 Nov 2026: one program, uniform
across teams, with the team supplied by the instance (`Models.model_<variant>_teamAt`); read here
as `composeT axes goal (partsOf axes goal) _` (16 Nov 2026, task 90, round 4).  Every source
of the family is stated for every `n ≥ 2`, so every row has the class of all admitted teams,
`Bound.finite`.  The impossibility of the fixed-team model transfers
(`composeT_questionT_of_question`): the uniform program, run on the team of the co-located
start, is one fixed-team program, and that program fails there. -/

section ShapesT

variable (axes : PlaneAxes) (goal : PlaneGoal)
    (hext : axes.keepLight = false ∧ axes.terminate = false)
    (hfam : goal.family = .scattering) (hb : axes.body = .point)
    (ho : axes.opacity = .transparent) (hsch : axes.scheduler ≠ .sequential ∧ axes.scheduler.boundedAsync = false)
    (hfl : axes.faults = .none) (hr : ∀ V, goal.scatterRadius = some V → 0 ≤ V)
include hext hfam hb ho hsch hfl hr

/-- **The impossibility, in the uniform model**: no program, uniform across teams, meets the
goal on every admitted instance (the class of all admitted teams). -/
theorem questionT (c b t : Bound (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World) :
    QuestionT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) .finite c b t :=
  composeT_questionT_of_question (partsOf axes goal) (memoryOf_access _) c b t
    (question axes goal hext hfam hb ho hsch hfl hr _ _ _ _)

/-- No uniform program solves every instance it admits. -/
theorem no_solverT (u : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo) :
    ∃ w, (composeT axes goal (partsOf axes goal) (memoryOf_access _)).admits u w ∧ ¬ (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Solves u w := by
  by_contra hn
  push Not at hn
  obtain ⟨k, hk⟩ := TeamOk.exists goal.team
  obtain ⟨w, -, -⟩ := compose_instances_exist axes goal k hk
  exact questionT axes goal hext hfam hb ho hsch hfl hr .finite .finite .finite
    ⟨u, 0, ⟨⟨w, composeT_admits (partsOf axes goal) (memoryOf_access _) u w, trivial⟩, trivial, trivial, trivial,
      fun w hw => hn w hw.1⟩⟩

/-- No claim on the class of all admitted teams holds. -/
theorem not_claimT (c b t : Bound (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World) :
    ¬ ClaimT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) .finite c b t :=
  questionT axes goal hext hfam hb ho hsch hfl hr c b t

/-- No colour complexity on the class of all admitted teams holds: its upper half is a
claim. -/
theorem not_colourComplexityT (c : ℕ) : ¬ ColourComplexityIsT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) c .finite :=
  fun h => questionT axes goal hext hfam hb ho hsch hfl hr _ _ _ h.1

/-- No tightness on the class of all admitted teams holds: its upper half is a claim. -/
theorem not_thetaBoundTimeT (c b t : Bound (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World)
    (f : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World → ℕ) :
    ¬ ThetaBoundTimeT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) .finite c b t f :=
  fun h => questionT axes goal hext hfam hb ho hsch hfl hr c b t h.1

/-- Every time lower bound of the uniform model holds **vacuously**: no program solves every
instance it admits. -/
theorem needsOmegaTimeT_vacuous (f : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World → ℕ) :
    NeedsOmegaTimeT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) f := by
  intro u hs
  obtain ⟨w, hw, hns⟩ := no_solverT axes goal hext hfam hb ho hsch hfl hr u
  exact absurd (hs w hw trivial) hns

end ShapesT

end MobilityMatters.Survey.Scattering.Proofs
