module

public import MobilityMatters.Survey.PatternFormation.ExecutionFacts
public import MobilityMatters.Survey.PatternFormation.Models.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.Models.Chirality
public import MobilityMatters.Survey.PatternFormation.Models.Compass
public import MobilityMatters.Survey.PatternFormation.Models.Limited
public import MobilityMatters.Survey.PatternFormation.Models.OneAxis
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueLights
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueLightsCompass
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueObliviousCompass
public import MobilityMatters.Survey.PatternFormation.Models.Randomized
public import MobilityMatters.Survey.PatternFormation.Models.RandomizedChirality
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Pattern formation: what the generated models can state

A **diagnostic** file (5 Nov 2026, revised the same day for the assembler fixes).  It
proves, over the generated models of `Survey/PatternFormation/Models.lean`, which
obligations of the family the models can and cannot carry.  The two fixes of
`Assemble/Plane.lean` it is written for:

* **fix 1, distinct starts**: in `PlaneWorld.WellFormed` the pattern-formation branch
  requires `Function.Injective w.2.start` (every source of the family assumes it);
* **fix 2, patterns that are sets**: when `PlaneGoal.patternSet` is set, the pattern
  has no point of multiplicity.  The generator sets it for `compass` and `one-axis`,
  whose only source, [Flocchini2008Arbitrary] §2.3, says "a pattern P is a set of
  points", with "no position occupied by more than one robot"
  (`scripts/generate_models.py`, `PLANE_PATTERN_SETS`).

What the file proves:

1. **The co-located start is gone** (`colocatedWorld_not_wellFormed`).  What stays true
   is a fact about the engine, not about a model: from a co-located start, the FSYNC run
   with equal frames keeps the robots on one point forever, whatever the program
   (`step_uniform`, `colocated_never_forms`).
2. **The pattern is an input of the program** (since the assembler change of 5 Nov 2026;
   `Assemble.Plane.PlaneProgram`).  Before it, the program read only the view, so one
   program had to form, from one start, every pattern the model admits; where patterns
   may have multiplicities no program solved every admitted instance (the former
   `no_solver_multiset`, `no_solver_<variant>` and `not_obligation_<row>_shape`), and the
   three `Question` rows of `opaque-oblivious-compass` were true by shape (the former
   `..._vacuous`).  Those theorems are **removed**: they are false now.  What stays here:
   * the initial configuration still does not read the pattern
     (`initialConf_pattern_irrel`: it enters through *Compute* only);
   * where patterns are sets (`compass`, `one-axis`), every two-point pattern is similar
     to every two-point start, so the idle program of **two** robots solves every
     admitted instance of its team (`idle_two_solves_set`); exact-two `ClaimT` and
     `ColourComplexityIsT` sub-family results are in `Proofs.lean`. The uniform rows
     remain open, and team two is outside the one-axis source's odd-team class;
   * the first program that reads the pattern is in `Survey/PatternFormation/CompassTwo.lean`
     (two robots, a common compass, multiset patterns: gather on a point taken twice, stay
     otherwise).
3. **Opacity is in the engine** (since 5 Nov 2026, `system_opaque_look`): the *Look* of
   an opaque variant keeps only the robots in sight.  The former `system_opaque_eq` and
   `opaque_oblivious_compass_iff` (the opaque compass model was the transparent one) are
   removed: they are false now.  With two robots nothing is hidden
   (`Assemble.Plane.sightRobots_two`), so the team-2 programs still run in the opaque
   variants; the co-located facts (`step_uniform`, `colocated_never_forms`) are stated for
   transparent variants.
4. **The former randomized goal required a multiplicity point**
   (`randomized_nodup_unsolvable`). Since hub task 308 the generated model uses
   `GoalTerminating`; the lemma below retains the former goal for reference.
   Both generated randomized variants still have oblivious state `Unit`
   (`planeState_oblivious`), so their programs read no random bits.
5. **Non-vacuity**: `goal_met_<variant>`, for the nine non-randomized models: the goal
   is met in an admitted instance (two robots at `(0,0), (1,0)`, the same pattern, the
   idle program).

**Legacy engine (16 Nov 2026, task 90).**  This file no longer imports the legacy assembler
`Assemble/Plane.lean`: its generic statements are stated over the composed model of the parts of
the axes, `compose axes goal (partsOf axes goal)` (the legacy `assemble axes goal`), with the parts'
readings (`partsOf`, `bodyOf`, `framesOf`, …), and the fixed-variant ones over the generated
parts; each changed statement is proved equivalent to its legacy form in
`Assemble/Plane/RestateCheck.lean`.
-/

namespace MobilityMatters.Survey.PatternFormation.Scope

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Specs
open MobilityMatters.Survey.PatternFormation.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT Parts uniformRun composeT_admits
  spreadConfig fat_spreadConfig idle_event_pos dist_planePoints)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf bodyOf framesOf memoryOf_access
  goalOf_patternFormation faultsOf_none)

/-! ## The adversary's frame -/

/-- The home frame is allowed by every value of the `frames` axis. -/
theorem homeFrame_mem (fr : PlaneFrames) (p : P) :
    (homeFrame p).similarity ∈ (framesOf fr).group.frames := by
  cases fr with
  | none => exact Subgroup.mem_top _
  | chirality =>
      show (homeFrame p).similarity ∈ Common.Plane.chiralityFrames
      rw [mem_chiralityFrames_similarity]
      simp [homeFrame]
  | oneAxis =>
      show (homeFrame p).similarity ∈ Common.Plane.oneAxisFrames
      rw [Common.Plane.mem_oneAxisFrames]
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1
      simp
  | compass =>
      show (homeFrame p).similarity ∈ Common.Plane.compassFrames
      rw [mem_compassFrames_similarity]
      rfl

section Run

variable {k : ℕ}

/-- **The home run is admitted** by every fault-free ASYNC model: its schedule is fair, it
is the trace of a fair asynchronous execution, its frames are allowed, and it has no
fault.  (Restated 16 Nov 2026, task 90, over the readings of the parts of the axes, for every
goal record: the scheduler, frames and faults readings do not read the goal.) -/
theorem homeExec_admitted (axes : PlaneAxes) (alg : PlaneAlgo axes k) (hk : 0 < k)
    (hsch : axes.scheduler = .async) (hfl : axes.faults = .none)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (goal : PlaneGoal) :
    ((partsOf axes goal).readings axes goal).sched _ _ (homeExec axes alg c0).toRun ∧
      ((partsOf axes goal).readings axes goal).frames _ _ (homeExec axes alg c0).toRun ∧
      ((partsOf axes goal).readings axes goal).faults _ _ (homeExec axes alg c0).toRun := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hfair : (homeExec axes alg c0).sched.Fair := fun _ t => ⟨t, le_rfl, trivial⟩
  refine ⟨?_, (partsOf axes goal).frames_of_one (fun t i => homeFrame_mem axes.frames _)
      (fun t i => rfl),
    ((partsOf axes goal).none_holdsRun _ (faultsOf_none hfl)).2 (homeExec axes alg c0).noFaults⟩
  show (SplitCheck.schedulerOf axes.scheduler).round _
  rw [hsch]
  exact ⟨hfair, Execution.isFairTrace _ hfair⟩

end Run

/-! ## The co-located start: excluded by fix 1, still a fact about the engine -/

/-- The **line pattern** of `k` points: `(0,0), (1,0), …, (k-1,0)`. -/
noncomputable def linePattern (k : ℕ) : Multiset P :=
  (Finset.univ : Finset (Fin k)).val.map (fun i => !₂[(i.val : ℝ), 0])

/-- The line pattern `linePattern k` has exactly `k` points: one for each index of `Fin k`, at `(i, 0)` for `i : Fin k`. -/
theorem card_linePattern (k : ℕ) : (linePattern k).card = k := by
  simp [linePattern]

/-- **A configuration with all robots at one point is not similar to the line pattern**
of `k ≥ 2` points: a similarity maps the two distinct points `(0,0)` and `(1,0)` to two
distinct points. -/
theorem not_similar_const_line {k : ℕ} (hk : 2 ≤ k) (p : P) :
    ¬ SimilarTo (fun _ => p : Config k) (linePattern k) := by
  rintro ⟨σ, ⟨r, hr, hdist⟩, hmap⟩
  have hmem : ∀ x : Fin k, σ (!₂[(x.val : ℝ), 0]) = p := by
    intro x
    have h1 : σ (!₂[(x.val : ℝ), 0]) ∈ (linePattern k).map σ :=
      Multiset.mem_map_of_mem σ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val x))
    rw [← hmap] at h1
    simp only [strongSnapshot, Multiset.map_const', Finset.card_val] at h1
    exact Multiset.eq_of_mem_replicate h1
  have h0 := hmem ⟨0, by omega⟩
  have h1 := hmem ⟨1, by omega⟩
  have hd := hdist (!₂[((⟨0, by omega⟩ : Fin k).val : ℝ), 0]) (!₂[((⟨1, by omega⟩ : Fin k).val : ℝ), 0])
  rw [h0, h1, dist_self, dist_planePoints] at hd
  norm_num at hd
  linarith

/-- Each reading of the goal asks for a round at which the configuration is similar to
the pattern. -/
theorem patternFormationHolds_similar {k : ℕ} (r : PatternReading) (c : ℕ → Config k)
    (F : Multiset P) (h : patternFormationHolds r c F) : ∃ t, SimilarTo (c t) F := by
  cases r with
  | goal => obtain ⟨T, hT⟩ := h; exact ⟨T, hT T le_rfl⟩
  | direct =>
      obtain ⟨T, hT⟩ := Survey.PatternFormation.goalDirect_imp_goal h
      exact ⟨T, hT T le_rfl⟩
  | terminating => obtain ⟨T, -, hT⟩ := h; exact ⟨T, hT⟩
  | multiplicity => obtain ⟨⟨T, hT⟩, -, -⟩ := h; exact ⟨T, hT T le_rfl⟩
  | fat => obtain ⟨-, T, -, hT⟩ := h; exact ⟨T, hT⟩

/-- Each reading of the goal asks the configuration to be similar to the pattern **from
some round on**. -/
theorem patternFormationHolds_eventually {k : ℕ} (r : PatternReading) (c : ℕ → Config k)
    (F : Multiset P) (h : patternFormationHolds r c F) : ∃ T, ∀ t ≥ T, SimilarTo (c t) F := by
  cases r with
  | goal => exact h
  | direct => exact Survey.PatternFormation.goalDirect_imp_goal h
  | terminating => exact Survey.PatternFormation.goalTerminating_imp_goal h
  | multiplicity => exact h.1
  | fat => exact Survey.PatternFormation.goalFat_imp_goal h

/-- The co-located instance of `k` robots: all at the origin, the line pattern. -/
noncomputable def colocatedWorld (k : ℕ) : PlaneWorld :=
  ⟨k, ⟨fun _ => !₂[0, 0], linePattern k⟩⟩

/-- **The co-located start is no longer an instance** of a pattern-formation model
(fix 1): the robots of a well-formed instance start on distinct points. -/
theorem colocatedWorld_not_wellFormed (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .patternFormation) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (partsOf axes goal).WellFormed axes goal (colocatedWorld k) := by
  intro hwf
  have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility
      (colocatedWorld k) := hwf.2.2
  rw [show (partsOf axes goal).goal = _ from goalOf_patternFormation hfam] at h
  have h01 := h.2.1 (a₁ := ⟨0, by show 0 < k; omega⟩) (a₂ := ⟨1, by show 1 < k; omega⟩) rfl
  exact absurd (congrArg Fin.val h01) (by simp)

/-- **From a co-located start no program forms the line pattern** (`k ≥ 2`), on the
FSYNC run with the home frames, whatever the frames axis, the memory, the visibility,
the multiplicity detection and the movement.  This is a fact about the engine.  It no
longer bears on a model of the family, since fix 1 excludes the start
(`colocatedWorld_not_wellFormed`). -/
theorem colocated_never_forms (axes : PlaneAxes) (ho : axes.opacity = .transparent) {k : ℕ}
    (hk : 2 ≤ k) (palg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes palg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (t : ℕ) :
    ¬ SimilarTo (fun i => ((homeExec axes palg c0).toRun.conf t i).1.1 : Config k)
      (linePattern k) := by
  let i0 : Fin k := ⟨0, by omega⟩
  have hpos : (fun i => ((homeExec axes palg c0).toRun.conf t i).1.1 : Config k) =
      fun _ => ((homeConf axes palg c0 t) i0).1.1 := by
    funext i
    exact congrArg (fun x => x.1.1) (homeConf_uniform axes ho palg c0 h0 t i i0)
  rw [hpos]
  exact not_similar_const_line hk _

/-! ## Well-formed instances -/

/-- The teams of the plane families have at least two robots. -/
theorem teamOk_two_le {t : Team} {k : ℕ} (h : TeamOk t k) : 2 ≤ k := by
  cases t <;> simp [TeamOk, MobilityMatters.Problems.GatherAny,
      MobilityMatters.Problems.GatherTwo, MobilityMatters.Problems.GatherThreePlus] at h <;> omega

/-- How a pattern-formation instance is **well formed**. -/
theorem wellFormed_pf {axes : PlaneAxes} {goal : PlaneGoal}
    (hfam : goal.family = .patternFormation) {k : ℕ} (inst : PlaneInstance k)
    (hT : TeamOk goal.team k) (hb : (bodyOf axes.body).holds inst.start)
    (hc : inst.pattern.card = k) (hi : Function.Injective inst.start)
    (hn : goal.patternSet = true → inst.pattern.Nodup) :
    (partsOf axes goal).WellFormed axes goal ⟨k, inst⟩ := by
  refine ⟨hT, hb, ?_⟩
  show (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨k, inst⟩
  rw [show (partsOf axes goal).goal = _ from goalOf_patternFormation hfam]
  exact ⟨hc, hi, hn⟩

/-- What a well-formed pattern-formation instance gives. -/
theorem pf_of_wellFormed {axes : PlaneAxes} {goal : PlaneGoal}
    (hfam : goal.family = .patternFormation) {k : ℕ} {inst : PlaneInstance k}
    (hwf : (partsOf axes goal).WellFormed axes goal ⟨k, inst⟩) :
    inst.pattern.card = k ∧ Function.Injective inst.start ∧
      (goal.patternSet = true → inst.pattern.Nodup) := by
  have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨k, inst⟩ :=
    hwf.2.2
  rw [show (partsOf axes goal).goal = _ from goalOf_patternFormation hfam] at h
  exact h

/-- The spread configuration satisfies the condition of every body. -/
theorem body_spreadConfig (axes : PlaneAxes) {k : ℕ} :
    (bodyOf axes.body).holds (spreadConfig : Config k) := by
  cases axes.body with
  | fat => exact fat_spreadConfig
  | point => trivial

/-! ## The pattern is an input of the program (since 5 Nov 2026)

Before the assembler change of 5 Nov 2026 the program (`PlaneAlgo.compute`) read only the
view, so one program had to form, from one start, every pattern the model admits, and no
program of a multiset model solved every admitted instance (the former
`no_solver_multiset`, with its corollaries `no_solver_<variant>` and
`not_obligation_<row>_shape`, all removed: they are false now).  The algorithm of the model
is now a `PlaneProgram`, whose *Compute* reads the pattern in the robot's own coordinates
([Flocchini2008Arbitrary] §2.3), and the run of an instance is the run of the program with
the pattern of the instance filled in (`PlaneProgram.at`).  The initial configuration still
does not read the pattern: it is the start of the instance, with the initial light and
state of the program. -/

/-- **The initial configuration does not read the pattern**: two instances with the same
start give the robots the same initial configuration (the pattern enters through *Compute*
only). -/
theorem initialConf_pattern_irrel (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (s : Config k) (F F' : Multiset P) :
    PlaneInstance.initialConf axes alg (rfl : k = k) ⟨s, F⟩ =
      PlaneInstance.initialConf axes alg (rfl : k = k) ⟨s, F'⟩ := rfl

/-- The **pattern of `k` points at the origin**: a pattern with a point of multiplicity
`k`. -/
noncomputable def pointPattern (k : ℕ) : Multiset P := Multiset.replicate k !₂[0, 0]

/-- The point pattern `pointPattern k` is `Multiset.replicate k !₂[0, 0]`, so its cardinality is exactly `k`. -/
theorem card_pointPattern (k : ℕ) : (pointPattern k).card = k := Multiset.card_replicate _ _

/-- A configuration similar to the point pattern has all its robots on one point. -/
theorem const_of_similar_point {k : ℕ} {c : Config k} (h : SimilarTo c (pointPattern k)) :
    ∀ i j, c i = c j := by
  obtain ⟨σ, -, hm⟩ := h
  have hall : ∀ i, c i = σ !₂[0, 0] := by
    intro i
    have h1 : c i ∈ strongSnapshot c := Multiset.mem_map_of_mem c (Finset.mem_univ_val i)
    rw [hm, pointPattern, Multiset.map_replicate] at h1
    exact Multiset.eq_of_mem_replicate h1
  intro i j
  rw [hall i, hall j]

/-! ## Opacity is in the engine (5 Nov 2026)

Before the assembler read the `opacity` axis, the system of `opaque-oblivious-compass` was
the system of `compass`, and this section proved the two models equal
(`system_opaque_eq`, `opaque_oblivious_compass_iff`, removed: they are false now).  The
*Look* of an opaque variant now keeps only the robots in sight (`Assemble.Plane.sightLook`,
with `Plane.SeesOpaque` for point robots), so the opaque model is not the transparent one.
With **two** robots nothing hides anything (`Assemble.Plane.sightRobots_two`), which is why
the team-2 programs of `CompassTwo.lean` still run in the opaque variants. -/

/-- The **transparent twin** of `model_opaque_oblivious_compass`: the axes of `compass`
with the goal of `opaque-oblivious-compass` read on multisets (patterns may have
multiplicities): the generated goal reads set patterns since hub task 307, so the twin resets
`patternSet := false` to keep its meaning. -/
noncomputable def model_compass_multiset : Model :=
  compose axes_compass { goal_opaque_oblivious_compass with patternSet := false }
    (partsOf axes_compass { goal_opaque_oblivious_compass with patternSet := false })

/-- **The opaque compass model reads the opacity axis**: the *Look* of its programs is the
opaque look, with the sight of point robots (`Plane.SeesOpaque`). -/
theorem system_opaque_look {k : ℕ} (a : PlaneProgram axes_opaque_oblivious_compass k)
    (F : Multiset P) :
    (PlaneAlgo.system axes_opaque_oblivious_compass (a.at F)).look =
      sightLook k (axes_opaque_oblivious_compass.multiplicity.level)
        (axes_opaque_oblivious_compass.visibility.visibility)
        (axes_opaque_oblivious_compass.memory.access) a.c
        (fun c i j => SeesOpaque c i j) :=
  PlaneAlgo.look_opaque _ rfl

/-! ## The randomized goal, and the randomized variants -/

/-- **The randomized variants carry no random bits**: they are oblivious, and the state of
an oblivious robot is `Unit`, so a "randomized" program of the generated model is a
deterministic one. -/
theorem planeState_oblivious : planeState PlaneMemory.oblivious = Unit := rfl

/-- The `memory` axis of `axes_randomized` is `.oblivious`: the randomized variant is oblivious, so its robots carry no state between rounds. -/
theorem axes_randomized_oblivious : axes_randomized.memory = .oblivious := rfl

/-- The `memory` axis of `axes_randomized_chirality` is `.oblivious`: the randomized-chirality variant is oblivious, so its robots carry no state between rounds. -/
theorem axes_randomized_chirality_oblivious : axes_randomized_chirality.memory = .oblivious := rfl

/-- The goal `goal_randomized` with its `reading` replaced by `.multiplicity`: the former randomized goal, kept for reference, requiring a multiplicity point in the pattern. -/
abbrev randomizedMultiplicityGoal : PlaneGoal :=
  { goal_randomized with reading := .multiplicity }

/-- The `Parts` of the axes `axes_randomized` read on `randomizedMultiplicityGoal`, obtained by `partsOf axes_randomized randomizedMultiplicityGoal`. -/
noncomputable abbrev randomizedMultiplicityParts : Parts :=
  partsOf axes_randomized randomizedMultiplicityGoal

/-- The composed model `composeT axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts (memoryOf_access _)`: the randomized variant read on the former `.multiplicity` goal. -/
noncomputable abbrev randomizedMultiplicityModel : Model :=
  composeT axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts
    (memoryOf_access _)

/-- In the former `randomized` goal, every solved target has a multiplicity point.
This is the fixed-team form of the diagnosis that led to the goal change in hub task 308. -/
theorem randomized_nodup_unsolvable_fixed
    (alg : (compose axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts).Algo)
    (w : (compose axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts).World)
    (hw : (compose axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts).admits alg w)
    (hnd : w.1.2.pattern.Nodup) :
    ¬ (compose axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts).Solves alg w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  obtain ⟨k', prog, hadm⟩ := alg
  have hkk : k' = k := hw
  subst hkk
  intro hsol
  have hk : 2 ≤ k' := hadm.2.2
  let palg := prog.at inst.pattern
  let c0 := PlaneInstance.initialConf axes_randomized palg (rfl : k' = k') inst
  have : Nonempty (Fin k') := ⟨⟨0, by omega⟩⟩
  -- the home run is a fair round run, hence an event run (11 Nov 2026: ASYNC runs are event runs)
  obtain ⟨-, hs⟩ := hsol
  have hev : (randomizedMultiplicityParts.readings axes_randomized randomizedMultiplicityGoal).events := ⟨rfl, rfl⟩
  simp only [hev, ↓reduceIte] at hs
  have hgoal := hs rfl _ _ (randomizedMultiplicityParts.eventAdmitted_wrun (show 0 < k' by omega) rfl
    (PlaneAlgo.noHalt_of_axes _ rfl)
    ((homeExec axes_randomized palg c0).toW
      (Assemble.PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)))
    rfl (fun _ t => ⟨t, le_rfl, trivial⟩) (fun t i => homeFrame_mem axes_randomized.frames _))
  have hgoal' : patternFormationHolds .multiplicity
      (PlaneEventRun.posAt (axes := axes_randomized) _) inst.pattern := hgoal
  obtain ⟨-, ⟨p, hp⟩, -⟩ := hgoal'
  have h1 : Multiset.count p inst.pattern ≤ 1 := (Multiset.nodup_iff_count_le_one.1 hnd) p
  omega

/-- In the uniform model with the former multiplicity goal, every solved target has
a multiplicity point. -/
theorem randomized_nodup_unsolvable (alg : randomizedMultiplicityModel.Algo)
    (w : randomizedMultiplicityModel.World) (hw : randomizedMultiplicityModel.admits alg w)
    (hnd : w.1.2.pattern.Nodup) :
    ¬ randomizedMultiplicityModel.Solves alg w := by
  change ¬ (compose axes_randomized randomizedMultiplicityGoal randomizedMultiplicityParts).Solves
    (uniformRun axes_randomized randomizedMultiplicityGoal
      (randomizedMultiplicityParts.readings axes_randomized randomizedMultiplicityGoal)
      (randomizedMultiplicityParts.admitsIdle axes_randomized randomizedMultiplicityGoal
        (memoryOf_access _)) alg () w.1.1) w
  exact randomized_nodup_unsolvable_fixed _ _ hw hnd

/-! ## What the models *can* host: two robots from distinct points

The positive half of the diagnosis.  A start of a well-formed instance has distinct
positions (fix 1), and, from it, the idle program of two robots meets every deterministic
reading of the goal (`goal`, `direct`, `terminating`) for every pattern of two distinct
points, in every fault-free model of the family: any two distinct points are directly
similar to any two distinct points (`two_points_direct`).  Where the patterns are sets
(fix 2: `compass`, `one-axis`), these are all the instances of team 2, and this is the
proof of the `Claim` rows **for the team of two robots** (`idle_two_solves_set`) -- a
fixed-team, degenerate proof, booked with the qualifier `(TEAM 2)` only
(`Survey/PatternFormation/Proofs.lean`). -/

open MobilityMatters.Survey.PatternFormation (SimilarToDirect IsDirectSimilarity signedArea
  StoppedFrom)

open Complex in
/-- The complex plane, as the plane of the robots. -/
noncomputable abbrev cE : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr

/-- The first coordinate of `cE w` is the real part `w.re` of the complex number `w`, where `cE` identifies `ℂ` with the plane `P`. -/
theorem cE_zero (w : ℂ) : (cE w) 0 = w.re := by
  show (cE w).ofLp 0 = w.re
  simp [cE, Complex.orthonormalBasisOneI_repr_apply]
/-- The second coordinate of `cE w` is the imaginary part `w.im` of the complex number `w`, where `cE` identifies `ℂ` with the plane `P`. -/
theorem cE_one (w : ℂ) : (cE w) 1 = w.im := by
  show (cE w).ofLp 1 = w.im
  simp [cE, Complex.orthonormalBasisOneI_repr_apply]

/-- The direct similarity `x ↦ p + z (x - u)`, read in the complex plane. -/
noncomputable def affC (p u z : ℂ) (x : P) : P := cE (p + z * (cE.symm x - u))

/-- For `p u z : ℂ` with `z ≠ 0`, the map `affC p u z` is a direct similarity: it scales every distance by `‖z‖` and preserves signed areas up to the factor `‖z‖ ^ 2`. -/
theorem affC_isDirect (p u z : ℂ) (hz : z ≠ 0) : IsDirectSimilarity (affC p u z) := by
  refine ⟨‖z‖, norm_pos_iff.2 hz, ?_, ?_⟩
  · intro x y
    unfold affC
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm,
      ← LinearIsometryEquiv.norm_map cE.symm (x - y), map_sub]
    rw [show p + z * (cE.symm x - u) - (p + z * (cE.symm y - u)) = z * (cE.symm x - cE.symm y) by ring,
      norm_mul]
  · intro x y w
    have hx : x = cE (cE.symm x) := (cE.apply_symm_apply x).symm
    have hy : y = cE (cE.symm y) := (cE.apply_symm_apply y).symm
    have hw : w = cE (cE.symm w) := (cE.apply_symm_apply w).symm
    unfold affC signedArea
    set X := cE.symm x
    set Y := cE.symm y
    set W := cE.symm w
    rw [hx, hy, hw]
    simp only [cE_zero, cE_one, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring

/-- For distinct points `p ≠ q` and distinct points `u ≠ v`, the two-robot configuration `![p, q]` is directly similar to the two-point pattern `u ::ₘ v ::ₘ 0`: there is a direct similarity sending `u` to `p` and `v` to `q`. -/
theorem two_points_direct {p q u v : P} (hpq : p ≠ q) (huv : u ≠ v) :
    SimilarToDirect (![p, q] : Config 2) (u ::ₘ v ::ₘ 0) := by
  have hUV : cE.symm v - cE.symm u ≠ 0 := sub_ne_zero.2 (fun h => huv (cE.symm.injective h).symm)
  have hPQ : cE.symm q - cE.symm p ≠ 0 := sub_ne_zero.2 (fun h => hpq (cE.symm.injective h).symm)
  let z := (cE.symm q - cE.symm p) / (cE.symm v - cE.symm u)
  refine ⟨affC (cE.symm p) (cE.symm u) z, affC_isDirect _ _ _ (div_ne_zero hPQ hUV), ?_⟩
  have h1 : affC (cE.symm p) (cE.symm u) z u = p := by
    unfold affC
    rw [sub_self, mul_zero, add_zero]
    exact cE.apply_symm_apply p
  have h2 : affC (cE.symm p) (cE.symm u) z v = q := by
    unfold affC
    rw [show cE.symm p + z * (cE.symm v - cE.symm u) = cE.symm q by
      simp only [z]; field_simp; ring]
    exact cE.apply_symm_apply q
  show Finset.univ.val.map ![p, q] = (u ::ₘ v ::ₘ 0).map _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, h1, h2, Fin.univ_val_map]
  rfl

/-- Two distinct points are similar to any two distinct points. -/
theorem two_points_similar {p q u v : P} (hpq : p ≠ q) (huv : u ≠ v) :
    SimilarTo (![p, q] : Config 2) (u ::ₘ v ::ₘ 0) := by
  obtain ⟨σ, ⟨r, hr, hd, -⟩, hm⟩ := two_points_direct hpq huv
  exact ⟨σ, ⟨r, hr, hd⟩, hm⟩

/-- **The idle program of two robots solves every admitted instance whose pattern has two
distinct points** (its start has two distinct points, by fix 1), for the deterministic
readings of the goal, in every fault-free pattern-formation model whose team admits two
robots. -/
theorem idle_two_solves (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hT : TeamOk goal.team 2)
    (inst : PlaneInstance 2) (hwf : (partsOf axes goal).WellFormed axes goal ⟨2, inst⟩)
    (hnd : inst.pattern.Nodup) :
    (compose axes goal (partsOf axes goal)).Solves ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
      (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩
      ⟨⟨2, inst⟩, hwf⟩ := by
  obtain ⟨hcard, hinj, -⟩ := pf_of_wellFormed hfam hwf
  have hg : (partsOf axes goal).goal = Assumptions.Family.PatternFormation.Goal.meaning goal :=
    goalOf_patternFormation hfam
  have hf : (partsOf axes goal).faults = Assumptions.Model.Faults.None.meaning := faultsOf_none hfl
  have hbody : (bodyOf axes.body).holds inst.start := hwf.2.1
  refine ⟨rfl, ?_⟩
  by_cases hev : ((partsOf axes goal).readings axes goal).events
  · -- event runs (11 Nov 2026): the idle program never moves
    rw [if_pos hev]
    intro h r d had
    obtain ⟨hr0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core had
    obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.1 hcard
    have hne : u ≠ v := by
      intro h'
      rw [huv, h'] at hnd
      simp at hnd
    have hstart : ∀ t, r.posAt t = ![inst.start 0, inst.start 1] := by
      intro t
      funext i
      have h1 : r.posAt t i = r.posAt 0 i := idle_event_pos axes (k := 2) r t i
      rw [h1]
      show ((r.c₀ i).1.1 : P) = _
      rw [hr0]
      fin_cases i <;> rfl
    have hpq : inst.start 0 ≠ inst.start 1 := fun h' => absurd (hinj h') (by decide)
    have hdir : SimilarToDirect (![inst.start 0, inst.start 1] : Config 2) inst.pattern := by
      rw [huv]; exact two_points_direct hpq hne
    have hsim : SimilarTo (![inst.start 0, inst.start 1] : Config 2) inst.pattern := by
      rw [huv]; exact two_points_similar hpq hne
    show (partsOf axes goal).goal.holdsEv (partsOf axes goal).faults r.posAt d.crashed d.crashAt
      inst.pattern
    rw [hg, hf]
    show patternFormationHolds goal.reading r.posAt inst.pattern
    obtain ⟨family, reading, measure, team, gk, ps⟩ := goal
    cases reading with
    | goal => exact ⟨0, fun t _ => by rw [hstart t]; exact hsim⟩
    | direct => exact ⟨0, fun t _ => by rw [hstart t]; exact hdir⟩
    | terminating =>
        refine ⟨0, fun i t' _ => by rw [hstart t', hstart 0], ?_⟩
        rw [hstart 0]; exact hsim
    | multiplicity => exact absurd rfl hread
    | fat =>
        refine ⟨fun t => ?_, 0, fun i t' _ => by rw [hstart t', hstart 0], ?_⟩
        · rw [hstart t]
          have hb : axes.body = .fat := hfat rfl
          rw [hb] at hbody
          have hfc : FatConfig inst.start := hbody
          convert hfc using 1
          funext i; fin_cases i <;> rfl
        · rw [hstart 0]; exact hsim
  rw [if_neg hev]
  intro h e he0 _ _ hfl'
  have hnf : NoFaults e := ((partsOf axes goal).none_holdsRun e hf).1 hfl'
  obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.1 hcard
  have hne : u ≠ v := by
    intro h'
    rw [huv, h'] at hnd
    simp at hnd
  have hstart : ∀ t, (fun i => (e.conf t i).1.1 : Config 2) = ![inst.start 0, inst.start 1] := by
    intro t
    funext i
    rw [idle_positions_const axes e hnf t i, he0]
    fin_cases i <;> rfl
  have hpq : inst.start 0 ≠ inst.start 1 := fun h' => absurd (hinj h') (by decide)
  have hdir : SimilarToDirect (![inst.start 0, inst.start 1] : Config 2) inst.pattern := by
    rw [huv]; exact two_points_direct hpq hne
  have hsim : SimilarTo (![inst.start 0, inst.start 1] : Config 2) inst.pattern := by
    rw [huv]; exact two_points_similar hpq hne
  show (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults e inst.pattern
  rw [hg, hf]
  show patternFormationHolds goal.reading (fun t i => (e.conf t i).1.1) inst.pattern
  obtain ⟨family, reading, measure, team, gk, ps⟩ := goal
  cases reading with
  | goal =>
      exact ⟨0, fun t _ => by
        show SimilarTo (fun i => (e.conf t i).1.1) _
        rw [hstart t]; exact hsim⟩
  | direct =>
      exact ⟨0, fun t _ => by
        show SimilarToDirect (fun i => (e.conf t i).1.1) _
        rw [hstart t]; exact hdir⟩
  | terminating =>
      refine ⟨0, fun i t' _ => idle_positions_const axes e hnf t' i, ?_⟩
      show SimilarTo (fun i => (e.conf 0 i).1.1) _
      rw [hstart 0]; exact hsim
  | multiplicity => exact absurd rfl hread
  | fat =>
      have hfc : FatConfig inst.start := by
        have hb := hfat rfl
        rw [hb] at hbody
        exact hbody
      refine ⟨fun t => ?_, 0, fun i t' _ => idle_positions_const axes e hnf t' i, ?_⟩
      · show FatConfig (fun i => (e.conf t i).1.1)
        rw [hstart t]
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hfc 0 1 (by decide)
        · exact hfc 1 0 (by decide)
        · exact absurd rfl hij
      · show SimilarTo (fun i => (e.conf 0 i).1.1) _
        rw [hstart 0]; exact hsim

/-- The two-robot instance of the witnesses: the robots at `(0,0)` and `(1,0)`, the
pattern `(0,0), (1,0)`. -/
noncomputable def twoInst : PlaneInstance 2 :=
  ⟨![!₂[0, 0], !₂[1, 0]], !₂[0, 0] ::ₘ !₂[1, 0] ::ₘ 0⟩

/-- The points `!₂[0, 0]` and `!₂[1, 0]` of `P` are distinct: their distance is `1`, not `0`. -/
theorem twoPoints_ne : (!₂[0, 0] : P) ≠ !₂[1, 0] := by
  intro h
  have := congrArg (fun x : P => dist x (!₂[0, 0] : P)) h
  simp only [dist_self, dist_planePoints] at this
  norm_num at this

theorem twoInst_injective : Function.Injective twoInst.start := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h twoPoints_ne
  · exact absurd h.symm twoPoints_ne
  · rfl

theorem twoInst_nodup : twoInst.pattern.Nodup := by
  simp only [twoInst, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
    not_false_eq_true, Multiset.nodup_zero, and_true]
  exact twoPoints_ne

/-- **Where the patterns are sets, the idle program of two robots solves every instance it
admits** (fix 2: the pattern of a well-formed instance has no point of multiplicity). -/
theorem idle_two_solves_set (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hps : goal.patternSet = true)
    (hT : TeamOk goal.team 2)
    (inst : PlaneInstance 2) (hwf : (partsOf axes goal).WellFormed axes goal ⟨2, inst⟩) :
    (compose axes goal (partsOf axes goal)).Solves ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
      (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩
      ⟨⟨2, inst⟩, hwf⟩ :=
  idle_two_solves axes goal hfl hfam hread hfat hT inst hwf ((pf_of_wellFormed hfam hwf).2.2 hps)

/-- **The goal is met in an admitted instance**, in every fault-free pattern-formation model
with a deterministic reading whose team admits two robots and whose body admits the start
`(0,0), (1,0)`. -/
theorem goal_met_of (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hT : TeamOk goal.team 2)
    (hb : (bodyOf axes.body).holds twoInst.start) :
    ∃ (alg : (compose axes goal (partsOf axes goal)).Algo)
      (w : (compose axes goal (partsOf axes goal)).World),
      (compose axes goal (partsOf axes goal)).admits alg w ∧
        (compose axes goal (partsOf axes goal)).Solves alg w ∧
        Function.Injective w.1.2.start :=
  have hwf : (partsOf axes goal).WellFormed axes goal ⟨2, twoInst⟩ :=
    wellFormed_pf hfam twoInst hT hb rfl twoInst_injective (fun _ => twoInst_nodup)
  ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
      (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩,
    ⟨⟨2, twoInst⟩, hwf⟩, rfl,
    idle_two_solves axes goal hfl hfam hread hfat hT twoInst hwf twoInst_nodup, twoInst_injective⟩

/-- **Non-vacuity, transferred to the uniform assembler**: the fixed-team witness of
`goal_met_of` is a uniform program (`PlaneUniformProgram.ofProgram`) that runs as itself at
the instance's team (`planeUniformRun_ofProgram`). -/
theorem goal_met_T_of (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hT : TeamOk goal.team 2) (hb : (bodyOf axes.body).holds twoInst.start) :
    ∃ (alg : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo)
      (w : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World),
      (composeT axes goal (partsOf axes goal) (memoryOf_access _)).admits alg w ∧
        (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Solves alg w ∧
        Function.Injective w.1.2.start := by
  obtain ⟨alg, w, hw, hs, hinj⟩ := goal_met_of axes goal hfl hfam hread hfat hT hb
  let u : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo :=
    (partsOf axes goal).uniformOf (memoryOf_access _) alg
  refine ⟨u, w, composeT_admits _ _ u w, ?_, hinj⟩
  have hr := (partsOf axes goal).uniformRun_ofProgram (memoryOf_access _) alg
  show (compose axes goal (partsOf axes goal)).Solves (uniformRun axes goal
    ((partsOf axes goal).readings axes goal)
    ((partsOf axes goal).admitsIdle axes goal (memoryOf_access _))
    ((partsOf axes goal).uniformOf (memoryOf_access _) alg) () w.1.1) w
  rw [show w.1.1 = alg.1 from hw.symm, hr]
  exact hs

/-- **`async_disoriented`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_async_disoriented :
    ∃ (alg : model_async_disoriented.Algo) (w : model_async_disoriented.World),
      model_async_disoriented.admits alg w ∧ model_async_disoriented.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_async_disoriented goal_async_disoriented rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`chirality`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_chirality :
    ∃ (alg : model_chirality.Algo) (w : model_chirality.World),
      model_chirality.admits alg w ∧ model_chirality.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_chirality goal_chirality rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`one_axis`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_one_axis :
    ∃ (alg : model_one_axis.Algo) (w : model_one_axis.World),
      model_one_axis.admits alg w ∧ model_one_axis.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_one_axis goal_one_axis rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`compass`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_compass :
    ∃ (alg : model_compass.Algo) (w : model_compass.World),
      model_compass.admits alg w ∧ model_compass.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_compass goal_compass rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`randomized_chirality`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_randomized_chirality :
    ∃ (alg : model_randomized_chirality.Algo) (w : model_randomized_chirality.World),
      model_randomized_chirality.admits alg w ∧ model_randomized_chirality.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_randomized_chirality goal_randomized_chirality rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`opaque_lights`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_opaque_lights :
    ∃ (alg : model_opaque_lights.Algo) (w : model_opaque_lights.World),
      model_opaque_lights.admits alg w ∧ model_opaque_lights.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_opaque_lights goal_opaque_lights rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`limited`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_limited :
    ∃ (alg : model_limited.Algo) (w : model_limited.World),
      model_limited.admits alg w ∧ model_limited.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_limited goal_limited rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`opaque_lights_compass`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_opaque_lights_compass :
    ∃ (alg : model_opaque_lights_compass.Algo) (w : model_opaque_lights_compass.World),
      model_opaque_lights_compass.admits alg w ∧ model_opaque_lights_compass.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_opaque_lights_compass goal_opaque_lights_compass rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

/-- **`opaque_oblivious_compass`: the goal is met in an admitted instance** (non-vacuity of the model; the
instance has distinct starting points). -/
theorem goal_met_opaque_oblivious_compass :
    ∃ (alg : model_opaque_oblivious_compass.Algo) (w : model_opaque_oblivious_compass.World),
      model_opaque_oblivious_compass.admits alg w ∧ model_opaque_oblivious_compass.Solves alg w ∧
        Function.Injective w.1.2.start :=
  goal_met_T_of axes_opaque_oblivious_compass goal_opaque_oblivious_compass rfl rfl (by decide) (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial

end MobilityMatters.Survey.PatternFormation.Scope
