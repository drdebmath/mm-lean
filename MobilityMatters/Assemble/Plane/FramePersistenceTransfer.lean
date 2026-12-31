module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Survey.PatternFormation.ExecutionAssumptions

@[expose] public section

/-!
# Transfers for plane frames fixed per run (hub task 2979)

[Feletti2023Schedulers] §2.4 p. 4, [Dieudonne2010Leader] §2 and [Bose2021Opaque] p. 6
describe the local coordinate systems and units of the robots. The results below concern the
engine option introduced for `PE-frames-per-activation` in task 1407.

| source | Lean name | status |
|---|---|---|
| admission inclusions for task 1407 | `Parts.eventAdmitted_of_perRun`, `Parts.admitted_of_perRun` | PROVED |
| universal solutions and their negations | `compose_solves_perRun`, `composeT_solves_perRun`, `compose_not_solves_of_perRun` | PROVED |
| existential goal reading | `compose_goal_of_perRun` | PROVED |
| uniform round and event bounds | `timeBound_perRun`, `events_timeBound_perRun`, `compose_timeBounded_perRun` | PROVED |
| task 1407 frame-schedule strictness at team 3 | `Parts.exists_frames_perActivation_not_perRun`, `exists_frames_perActivation_not_perRun_none` | PROVED for groups containing a non-identity similarity, including no agreement |
| event frame constraint at team 3 | `exists_framesOkRun_perActivation_not_perRun` | PROVED for no agreement and variable unit |
| ASYNC home execution at team 3 | `exists_admitted_roundRun_perRun` | PROVED for ASYNC and no faults |
| unit check from the task 1407 review | `frame_scale_eq_of_similarity_eq`, `Parts.eventScales_fixed_perRun` | PROVED |

`Frame.similarity` includes the positive scale. Per-run persistence fixes each robot's scale
to its initial value, even with a variable unit. The separate `PlaneUnit.withUnit` constraint
also requires scale 1 when the unit policy is `.known`.
-/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-- Fix each robot's similarity for the run. -/
def Parts.perRun (X : Parts) : Parts := { X with framePersistence := .perRun }

private theorem framesOkRun_mono (X : Parts) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} {adv : ℕ → (PlaneAlgo.system axes alg).Adv}
    (h : X.perRun.framesOkRun axes alg adv) : X.framesOkRun axes alg adv :=
  PlaneUnit.withUnit.map h (Model.FramePersistence.guard_of_perRun (p := X.framePersistence)) id

private theorem readings_frames_mono (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} {k : ℕ} {alg : PlaneAlgo axes k} {e : PlaneRun axes alg}
    (h : (X.perRun.readings axes goal contact).frames k alg e) :
    (X.readings axes goal contact).frames k alg e :=
  PlaneUnit.withUnit.map h
    (Model.FramePersistence.framesAllowed_of_perRun (p := X.framePersistence)) id

/-- An event run admitted with fixed frames is admitted under the original persistence. -/
theorem Parts.eventAdmitted_of_perRun (X : Parts) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k}
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (h : X.perRun.eventAdmitted axes c₀ r d) : X.eventAdmitted axes c₀ r d :=
  Parts.eventAdmitted_mono (X := X) (Y := X.perRun) rfl (fun h => ⟨h.1, framesOkRun_mono X h.2.1, h.2.2⟩) h

/-- A round run admitted with fixed frames is admitted under the original persistence. -/
theorem Parts.admitted_of_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} {k k' : ℕ} {prog : PlaneProgram axes k} {h : k' = k}
    {w : PlaneInstance k'} {e : PlaneRun axes (prog.at w.pattern)}
    (ha : Admitted (X.perRun.readings axes goal contact) prog h w e) :
    Admitted (X.readings axes goal contact) prog h w e :=
  ⟨ha.1, ha.2.1, readings_frames_mono X ha.2.2.1, ha.2.2.2⟩

/-- A solution under the original persistence is a solution with fixed frames. -/
theorem compose_solves_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} (alg : (compose axes goal X contact).Algo)
    (w : (compose axes goal X contact).World) (h : (compose axes goal X contact).Solves alg w) :
    (compose axes goal X.perRun contact).Solves alg w := by
  obtain ⟨hteam, hsolves⟩ := h
  refine ⟨hteam, ?_⟩
  by_cases hev : (X.readings axes goal contact).events
  · have hev' : (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_left hev] at hsolves
    rw [ite_eq_left hev']
    intro hk r d hadm
    exact hsolves hk r d (X.eventAdmitted_of_perRun hadm)
  · have hev' : ¬ (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_right hev] at hsolves
    rw [ite_eq_right hev']
    intro hk e hstart hsched hframes hfaults
    exact hsolves hk e hstart hsched (readings_frames_mono X hframes) hfaults

/-- The solution transfer also holds when the team is chosen from the instance. -/
theorem composeT_solves_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    (hacc : X.memory.access = axes.memory.access) {contact : Option ContactRule}
    (u : (composeT axes goal X hacc contact).Algo) (w : (composeT axes goal X hacc contact).World)
    (h : (composeT axes goal X hacc contact).Solves u w) :
    (composeT axes goal X.perRun hacc contact).Solves u w :=
  compose_solves_perRun X _ w h

/-- Failure to solve with fixed frames implies failure under the original persistence. -/
theorem compose_not_solves_of_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} (alg : (compose axes goal X contact).Algo)
    (w : (compose axes goal X contact).World)
    (h : ¬ (compose axes goal X.perRun contact).Solves alg w) :
    ¬ (compose axes goal X contact).Solves alg w :=
  fun hs => h (compose_solves_perRun X alg w hs)

/-- A run witnessing the goal with fixed frames also witnesses it under the original persistence. -/
theorem compose_goal_of_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} (alg : (compose axes goal X contact).Algo)
    (w : (compose axes goal X contact).World)
    (h : (compose axes goal X.perRun contact).goal alg w) :
    (compose axes goal X contact).goal alg w := by
  obtain ⟨hteam, hgoal⟩ := h
  refine ⟨hteam, ?_⟩
  by_cases hev : (X.readings axes goal contact).events
  · have hev' : (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_left hev'] at hgoal
    rw [ite_eq_left hev]
    obtain ⟨hk, r, d, hadm, hg⟩ := hgoal
    exact ⟨hk, r, d, X.eventAdmitted_of_perRun hadm, hg⟩
  · have hev' : ¬ (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_right hev'] at hgoal
    rw [ite_eq_right hev]
    obtain ⟨hk, e, hstart, hsched, hframes, hfaults, hg⟩ := hgoal
    exact ⟨hk, e, hstart, hsched, readings_frames_mono X hframes, hfaults, hg⟩

/-- A uniform bound on the original round runs also bounds the round runs with fixed frames. -/
theorem timeBound_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} {k : ℕ} (prog : PlaneProgram axes k) (w : PlaneWorld) (m : ℕ)
    (h : TimeBound (X.readings axes goal contact) prog w m) :
    TimeBound (X.perRun.readings axes goal contact) prog w m :=
  fun hk e hadm T hT => h hk e (X.admitted_of_perRun hadm) T hT

/-- A uniform bound on the original event runs also bounds the event runs with fixed frames. -/
theorem events_timeBound_perRun (X : Parts) {axes : PlaneAxes} {contact : Option ContactRule}
    {k : ℕ} (prog : PlaneProgram axes k) (w : PlaneWorld) (m : ℕ)
    (h : (X.events axes contact).timeBound k prog w m) :
    (X.perRun.events axes contact).timeBound k prog w m :=
  fun hk r d hadm T hT => h hk r d (X.eventAdmitted_of_perRun hadm) T hT

/-- The existence of a uniform time bound transfers to the model with fixed frames. -/
theorem compose_timeBounded_perRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {contact : Option ContactRule} (alg : (compose axes goal X contact).Algo)
    (w : (compose axes goal X contact).World)
    (h : (compose axes goal X contact).timeBounded alg w) :
    (compose axes goal X.perRun contact).timeBounded alg w := by
  change (if (X.readings axes goal contact).events then _ else _) at h
  change (if (X.perRun.readings axes goal contact).events then _ else _)
  by_cases hev : (X.readings axes goal contact).events
  · have hev' : (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_left hev] at h
    rw [ite_eq_left hev']
    obtain ⟨m, hm⟩ := h
    exact ⟨m, events_timeBound_perRun X _ _ m hm⟩
  · have hev' : ¬ (X.perRun.readings axes goal contact).events := hev
    rw [ite_eq_right hev] at h
    rw [ite_eq_right hev']
    obtain ⟨m, hm⟩ := h
    exact ⟨m, timeBound_perRun X _ _ m hm⟩

/-- A frame's similarity records its scale, so equal similarities give equal units. -/
theorem frame_scale_eq_of_similarity_eq {F G : Frame} (h : F.similarity = G.similarity) :
    F.scale = G.scale :=
  congrArg (fun g : Common.Plane.Similarity => g.scale.val) h

/-- The per-run event frame constraint implies the fixed-unit policy on the scales. -/
theorem Parts.eventScales_fixed_perRun (X : Parts) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} {adv : ℕ → (PlaneAlgo.system axes alg).Adv}
    (h : X.perRun.framesOkRun axes alg adv) :
    PlaneUnit.Holds .fixed (fun t i => ((show PlaneAdv k from adv t).frames i).scale) := by
  have hp := PlaneUnit.withUnit.left h
  exact ⟨fun i => ((show PlaneAdv k from adv 0).frames i).scale,
    fun t i => frame_scale_eq_of_similarity_eq (hp.2 t i)⟩

/-- At team three, a nontrivial frame group permits an activation schedule that changes frames. -/
theorem Parts.exists_frames_perActivation_not_perRun (X : Parts)
    (h : ∃ g ∈ X.frames.group.frames, g ≠ 1) :
    ∃ f : FrameSchedule Common.Plane.Similarity 3,
      FramesAllowed Common.Plane.Similarity X.frames.group
        Model.FramePersistence.perActivation.mode 3 f ∧
      ¬ FramesAllowed Common.Plane.Similarity X.frames.group X.perRun.framePersistence.mode 3 f :=
  Model.FramePersistence.exists_perActivation_not_perRun (by decide) h

/-- With no agreement the frame group contains a scaling by two, so the inclusion is strict. -/
theorem exists_frames_perActivation_not_perRun_none :
    ∃ f : FrameSchedule Common.Plane.Similarity 3,
      FramesAllowed Common.Plane.Similarity Common.Plane.noAgreement
        Model.FramePersistence.perActivation.mode 3 f ∧
      ¬ FramesAllowed Common.Plane.Similarity Common.Plane.noAgreement
        Model.FramePersistence.perRun.mode 3 f := by
  let g : Common.Plane.Similarity := ⟨1, ⟨2, by norm_num⟩⟩
  refine Model.FramePersistence.exists_perActivation_not_perRun (by decide)
    ⟨g, Subgroup.mem_top g, ?_⟩
  intro hg
  have hscale := congrArg (fun s : Common.Plane.Similarity => s.scale.val) hg
  change (2 : ℝ) = 1 at hscale
  norm_num at hscale

/-- With no agreement and a variable unit, an event adversary may use scale 1 initially and
scale 2 thereafter under per-activation persistence. The per-run frame constraint rejects it. -/
theorem exists_framesOkRun_perActivation_not_perRun (X : Parts) (axes : PlaneAxes) :
    let A := { axes with unit := .variable }
    let Y := { X with frames := Model.Frames.None.meaning }
    ∃ adv : ℕ → (PlaneAlgo.system A (idlePlaneAlgo A 3)).Adv,
      ({ Y with framePersistence := .perActivation } : Parts).framesOkRun A _ adv ∧
      ¬ Y.perRun.framesOkRun A _ adv := by
  dsimp only
  let adv : ℕ → PlaneAdv 3 := fun t =>
    ⟨fun _ => if t = 0 then compassFrame else
      { compassFrame with scale := 2, scale_pos := by norm_num }, fun _ => 1⟩
  refine ⟨adv, ?_, ?_⟩
  · change ∀ t i, ((adv t).frames i).similarity ∈ Common.Plane.noAgreement.frames
    exact fun _ _ => Subgroup.mem_top _
  · intro h
    obtain ⟨s, hs⟩ := Parts.eventScales_fixed_perRun _ h
    have hscale := (hs 1 0).trans (hs 0 0).symm
    change (2 : ℝ) = 1 at hscale
    norm_num at hscale

/-- For ASYNC with no faults, every three-robot algorithm has an admitted round run with fixed
frames from each initial configuration. -/
theorem exists_admitted_roundRun_perRun (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hs : X.scheduler = Model.Scheduler.Async.meaning)
    (hf : X.faults = Model.Faults.None.meaning) (alg : PlaneAlgo axes 3)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ∃ e : PlaneRun axes alg, e.conf 0 = c₀ ∧
      (X.perRun.readings axes goal).sched 3 alg e ∧
      (X.perRun.readings axes goal).frames 3 alg e ∧
      (X.perRun.readings axes goal).faults 3 alg e :=
  ⟨_, rfl, Survey.PatternFormation.Scope.homeExec_admitted_parts X.perRun axes goal hs hf alg
    (by decide) c₀⟩

end

end MobilityMatters.Assemble.Plane.Compose
