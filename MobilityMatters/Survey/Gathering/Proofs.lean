module

public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Survey.Gathering.OneColourErasure
public import MobilityMatters.Survey.Gathering.OneColourLower
public import MobilityMatters.Survey.Gathering.ByzantineBridge
public import MobilityMatters.Survey.Gathering.IndulgentBridge
public import MobilityMatters.Survey.Gathering.FaultGoalWitness
public import MobilityMatters.Survey.Gathering.FaultNonvacuity
public import MobilityMatters.Survey.Gathering.FaultContracts
public import MobilityMatters.Assemble.Plane.FaultGoalSanity
public import MobilityMatters.Variants.Gathering.NoMultiplicity
public import MobilityMatters.Variants.Gathering.ByzantineSsync
public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Survey.Gathering.FsyncTwoMidpoint
public import MobilityMatters.Survey.Gathering.LightsAsyncOneColour
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.Models.ByzantineSsync
public import MobilityMatters.Survey.Gathering.Models.Homonymous
public import MobilityMatters.Survey.Gathering.Models.LightsSsync
public import MobilityMatters.Survey.Gathering.Models.LimitedCompass
public import MobilityMatters.Survey.Gathering.Models.NoMultiplicity
public import MobilityMatters.Survey.Gathering.Models.TwoLightsCrash
public import MobilityMatters.Survey.Gathering.Models.TwoSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.ByzantineSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Homonymous
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompass
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLightsCrash
public import MobilityMatters.Survey.Gathering.Models.Assumptions.NoMultiplicity

@[expose] public section

/-!
# Gathering: the obligations over the generated models

**Since 6 Nov 2026 the generated models are the composed `composeT`** (the legacy
`Assemble.Plane.assembleT`, 16 Nov 2026): one program, uniform across teams, the team supplied
by the instance.  The proofs below and in the bridges are written for the fixed-team model
`compose axes_<v> goal_<v> parts_<v>`, and the `…_discharged` theorems carry them to the
generated rows (`QuestionT`, `QuestionOnT`) by the transfers of `Assemble/Plane/ComposeFacts.lean`
and `TeamClass.lean`; a fixed-team statement whose name moved is
`…_fixed`.  The non-vacuity witnesses over the uniform models are in `TeamShapes.lean`.

The one-colour full-light SSYNC lower bound is discharged by `OneColourLower.question`.
The bridge supplies native fair counterexecutions with common chirality and an actual
three-colour solver from every admitted three-robot start. `OneColourLower.nonvacuous`
also exhibits a one-colour program admitted on three distinct positions. The survey's
two-colour upper bound and ASYNC lower bound remain stated only.

* The disconnected-start impossibility for limited visibility is retained below
  over a separately scoped model. It does not discharge the connected-start row.
* `no-multiplicity`: NOT BRIDGED.  In the generated view `seen` is the set of the positions
  of the **other** robots (`visibleRobots` has `j ≠ i`), so `own ∈ seen` iff another robot
  is at the robot's own point: a robot detects that it shares its point.  In
  `Variants.Gathering.NoMultiplicity` the view is the set of all occupied points, own point
  included, so that a robot cannot tell.  The adversary of the variant module (blacks and
  white with the same view) is not an adversary of the generated model.
* `byzantine-ssync`: the native three-robot, one-Byzantine counterexecution and
  exact `QuestionOn` are proved. `FaultNonvacuity` supplies a solved admitted world
  and a separate successful native execution from distinct positions.
* `two-lights-crash`: the native adaptive scheduler, crash suffix and fairness
  proof establish the exact impossibility statement, with the same paired
  nonvacuity checks. No uniform solver is claimed for an impossible problem.
* two-robot light variants (5 Nov 2026), `TwoRobotNormalised.lean`: the adversary gives each
  robot the frame with itself at the origin and the other robot at `(1, 0)`, so a view is a
  function of the colours (`TwoRobotColourGame.lean`).  `two-fcom-ssync`: the two-colour lower
  bound (Otaka, Okumura rows) and the exact colour complexity `3` are discharged, non-vacuously
  (`two_fcom_ssync_nonvacuous`, with Algorithm 3 of `TwoFcomSolves`).  The ASYNC FCOM, FSTA and
  ASYNC LUMI lower-bound rows are proved but named `_vacuous` (no solver is known in those
  models; for FSTA none exists, `fsta_models_no_solver`, a property of the frames axis).
  **11 Nov 2026**: the five FCOM/FSTA variants other than `two-fcom-ssync` now route the
  sources' unit of distance (`PlaneUnit`, `proof/plane-unit-distance-fix.md`); the normalised
  adversary is not admitted there, and their rows are STATED ONLY (`fsta_vd_no_solver` keeps
  the diagnostic of the variable-disorientation reading).
* `lights-async` (5 Nov 2026), `LightsAsyncOneColour.lean`: the one-colour SSYNC
  counterexecution is a fair ASYNC trace; the row is proved but named `_vacuous` (no ASYNC
  solver is formalised).
* `fsync` (5 Nov 2026), `FsyncTwoMidpoint.lean`: the generated `Claim` and colour row are met by
  a two-robot midpoint program; the survey's every-`n` result is not formalised.
-/

namespace MobilityMatters.Survey.Gathering.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Compose (compose composeT solves_iff_runs dist_planePoints
  idle_event_pos composeT_questionT_of_question composeT_questionOnT_colours_of_questionOn
  compose_solves_gathers_round)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-- The frame of the adversary: the origin is the robot's position, unit scale, identity
rotation (a common compass). -/
noncomputable def unitFrame (p : P) : Frame where
  origin := p
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp


open MobilityMatters.Survey.Gathering.Models

/-- Source-scoped model for the disconnected-start impossibility, retaining variable
    units independently of the connected-start model of the positive variant. -/
def axes_disconnected_compass : PlaneAxes :=
  { axes_limited_compass with
    unit := .variable
    connectedGatheringStart := false
    connectedGatheringStart_valid := by simp }

noncomputable def model_disconnected_compass : Model :=
  composeT axes_disconnected_compass goal_limited_compass (partsOf axes_disconnected_compass
      goal_limited_compass) (memoryOf_access _)

theorem model_disconnected_compass_assumptions :
    model_disconnected_compass.assumptions = Claims.gathering.assumptions_limited_compass := by
  exact model_limited_compass_assumptions

section LC
variable {k : ℕ} (alg : PlaneAlgo axes_disconnected_compass k)

/-- The displacement a robot with an empty view computes. -/
noncomputable def dEmpty : P :=
  (alg.compute (⟨0, {0}⟩ : planeView .none .none 1 k)).2.2

/-- The adversary's choice: unit frames at the robots' positions, moves reach destinations. -/
noncomputable def advOf (c : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory)) : PlaneAdv k :=
  ⟨fun i => unitFrame (c i).1.1, fun _ => 1⟩

/-- The configurations of the execution. -/
noncomputable def confOf (c0 : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_disconnected_compass alg)
      (planeState axes_disconnected_compass.memory)
  | 0 => c0
  | t + 1 => step (PlaneAlgo.system axes_disconnected_compass alg)
      (PlaneAlgo.algorithm axes_disconnected_compass alg) Set.univ (advOf alg (confOf c0 t)) (confOf c0 t)


/-- The position of robot `i`, as a point of the plane. -/
def posOf (c : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory)) (i : Fin k) : P := (c i).1.1

theorem look_view (c : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory))
    (hfar : ∀ i j, i ≠ j → 1 < dist (posOf alg c i) (posOf alg c j)) (i : Fin k) :
    planeSnapshot.view (d := axes_disconnected_compass.multiplicity.level) (c := alg.c) (n := k)
      axes_disconnected_compass.memory.access
      ((PlaneAlgo.system axes_disconnected_compass alg).look (advOf alg c) (fun j => (c j).1) i)
      = (⟨0, {0}⟩ : planeView .none .none 1 k) := by
  have hmem : axes_disconnected_compass.memory = .oblivious := rfl
  show (⟨(unitFrame (posOf alg c i)).toLocal (posOf alg c i),
    Multiplicity.observe .none (visiblePositions (.limited 1) (unitFrame (posOf alg c i))
      (fun j => (c j).1.1) i)⟩ : View .none) = ⟨0, {0}⟩
  have hvis : visibleRobots (.limited 1) (fun j => (c j).1.1) i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hj' : j ≠ i ∧ Visibility.Sees (.limited 1) (fun j => (c j).1.1) i j := by
      simpa [visibleRobots] using hj
    have hle : dist (posOf alg c i) (posOf alg c j) ≤ 1 := hj'.2
    exact absurd hle (not_le.2 (hfar i j hj'.1.symm))
  have hown : (unitFrame (posOf alg c i)).toLocal (posOf alg c i) = 0 := by
    simp [Frame.toLocal, unitFrame]
  rw [hown]
  simp only [visiblePositions, hvis]
  have hown' : (unitFrame (posOf alg c i)).toLocal (c i).1.1 = 0 := hown
  simp [Multiplicity.observe, hown']


theorem step_pos (c : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory))
    (hfar : ∀ i j, i ≠ j → 1 < dist (posOf alg c i) (posOf alg c j)) (i : Fin k) :
    posOf alg (step (PlaneAlgo.system axes_disconnected_compass alg)
      (PlaneAlgo.algorithm axes_disconnected_compass alg) Set.univ (advOf alg c) c) i
      = posOf alg c i + dEmpty alg := by
  have hv := look_view alg c hfar i
  have h1 := step_active_position (PlaneAlgo.system axes_disconnected_compass alg)
    (PlaneAlgo.algorithm axes_disconnected_compass alg) Set.univ (advOf alg c) c (i := i)
    (Set.mem_univ i)
  show (step (PlaneAlgo.system axes_disconnected_compass alg)
      (PlaneAlgo.algorithm axes_disconnected_compass alg) Set.univ (advOf alg c) c i).1.1 = _
  rw [h1]
  show (PlaneAlgo.system axes_disconnected_compass alg).move (advOf alg c) (fun j => (c j).1) i
      (alg.compute (planeSnapshot.view (d := axes_disconnected_compass.multiplicity.level)
        (c := alg.c) (n := k) axes_disconnected_compass.memory.access
        ((PlaneAlgo.system axes_disconnected_compass alg).look (advOf alg c)
          (fun j => (c j).1) i))).2.2 = _
  rw [hv]
  show stopPoint (posOf alg c i) ((unitFrame (posOf alg c i)).toGlobal (dEmpty alg)) 1 1 = _
  rw [stopPoint, dif_pos le_rfl]
  apply (WithLp.equiv (2 : ENNReal) (Fin 2 → ℝ)).injective
  simp [Frame.toGlobal, unitFrame]


/-- The starting points: robot `i` at `(2i, 0)`, pairwise at distance at least `2 > 1`. -/
noncomputable def startLC (k : ℕ) : Fin k → P := fun i => !₂[2 * (i.val : ℝ), 0]

theorem startLC_dist {k : ℕ} (i j : Fin k) (h : i ≠ j) : 1 < dist (startLC k i) (startLC k j) := by
  unfold startLC
  rw [dist_planePoints]
  have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)]; linarith

theorem confOf_pos (c0 : Configuration (PlaneAlgo.system axes_disconnected_compass alg)
    (planeState axes_disconnected_compass.memory))
    (h0 : ∀ i, posOf alg c0 i = startLC k i) (t : ℕ) (i : Fin k) :
    posOf alg (confOf alg c0 t) i = startLC k i + (t : ℝ) • dEmpty alg := by
  induction t generalizing i with
  | zero => simpa using (show posOf alg (confOf alg c0 0) i = _ from h0 i)
  | succ t ih =>
    have hfar : ∀ i j, i ≠ j → 1 < dist (posOf alg (confOf alg c0 t) i)
        (posOf alg (confOf alg c0 t) j) := by
      intro i j hij
      rw [ih i, ih j, dist_add_right]
      exact startLC_dist i j hij
    have := step_pos alg (confOf alg c0 t) hfar i
    rw [show confOf alg c0 (t + 1) = step (PlaneAlgo.system axes_disconnected_compass alg)
      (PlaneAlgo.algorithm axes_disconnected_compass alg) Set.univ (advOf alg (confOf alg c0 t))
      (confOf alg c0 t) from rfl, this, ih i]
    push_cast
    rw [add_smul, one_smul, add_assoc]

end LC


/-- **Lemma 4.7 of `Flocchini2005Limited`, over the disconnected-start model**: no algorithm of any
team `k ≥ 2` gathers from every admitted instance; the instance is `k` robots on a line at
mutual distance `≥ 2 > V = 1`, so that every view is empty. -/
theorem limited_compass_disconnected_question :
    Question (compose axes_disconnected_compass goal_limited_compass (partsOf
        axes_disconnected_compass goal_limited_compass)) Bound.finite Bound.finite Bound.finite
        Bound.finite := by
  rintro ⟨⟨k, prog, hadm⟩, -, -, -, -, -, hall⟩
  have hk : 2 ≤ k := hadm.2.2
  haveI : NeZero k := ⟨by omega⟩
  -- the instance's pattern is `0`; the program runs with it
  let alg := prog.at 0
  let w : (compose axes_disconnected_compass goal_limited_compass (partsOf
      axes_disconnected_compass goal_limited_compass)).World :=
    ⟨⟨k, ⟨startLC k, 0⟩⟩, ⟨hk, trivial, trivial⟩⟩
  have hS := hall w rfl
  let c0 := PlaneInstance.initialConf axes_disconnected_compass alg (rfl : k = k) w.1.2
  have h0 : ∀ i, posOf alg c0 i = startLC k i := fun i => by
    simp [posOf, c0, PlaneInstance.initialConf, w]
  let ex : Execution (PlaneAlgo.system axes_disconnected_compass alg)
      (PlaneAlgo.algorithm axes_disconnected_compass alg) :=
    { conf := confOf alg c0
      sched := fun _ => Set.univ
      adv := fun t => advOf alg (confOf alg c0 t)
      step_eq := fun t => rfl }
  have hfair : ex.sched.Fair := fun a t => ⟨t, le_rfl, trivial⟩
  -- the FSYNC round run is an event run (11 Nov 2026: ASYNC runs are event runs)
  have hres := compose_solves_gathers_round
    (partsOf axes_disconnected_compass goal_limited_compass) (g := goal_limited_compass)
    ⟨rfl, rfl⟩ rfl rfl _ w hS (show 0 < k by omega) rfl ex rfl hfair
    (by
      intro t i
      show (unitFrame _).similarity ∈ Common.Plane.compassFrames
      exact mem_compassFrames_similarity.2 rfl)
  simp only [gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hres
  obtain ⟨T', p, hp⟩ := hres
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have e0 : posOf alg (confOf alg c0 T') i0 = p := hp T' le_rfl i0
  have e1 : posOf alg (confOf alg c0 T') i1 = p := hp T' le_rfl i1
  rw [confOf_pos alg c0 h0] at e0 e1
  have : startLC k i0 = startLC k i1 := add_right_cancel (e0.trans e1.symm)
  have hd := startLC_dist i0 i1 (fun h => by have := congrArg Fin.val h; simp [i0, i1] at this)
  rw [this, dist_self] at hd
  exact absurd hd (by norm_num)

/-- The obligation, discharged over the disconnected-start model. -/
theorem obligation_lb_Flocchini2005Limited_limited_compass_0_disconnected :
    Claims.gathering.obligation_lb_Flocchini2005Limited_limited_compass_0 model_disconnected_compass
      model_disconnected_compass_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ limited_compass_disconnected_question

theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- In the disconnected-source model, the idle algorithm meets the goal on a co-located
instance. This does not establish a uniform solver. -/
theorem limited_compass_disconnected_goal_met :
    ∃ (alg : (compose axes_disconnected_compass goal_limited_compass (partsOf
        axes_disconnected_compass goal_limited_compass)).Algo) (w : (compose
        axes_disconnected_compass goal_limited_compass (partsOf axes_disconnected_compass
        goal_limited_compass)).World),
      (compose axes_disconnected_compass goal_limited_compass (partsOf axes_disconnected_compass
          goal_limited_compass)).admits alg w ∧ (compose axes_disconnected_compass
          goal_limited_compass (partsOf axes_disconnected_compass
          goal_limited_compass)).Solves alg w := by
  have hadm : (partsOf axes_disconnected_compass goal_limited_compass).AlgoAdmissible
      axes_disconnected_compass goal_limited_compass
      (idlePlaneAlgo axes_disconnected_compass 2) :=
    Compose.Parts.idle_algoAdmissible _ (memoryOf_access _) (by show 2 ≤ 2; omega)
  let w : (compose axes_disconnected_compass goal_limited_compass (partsOf
      axes_disconnected_compass goal_limited_compass)).World :=
    ⟨⟨2, ⟨fun _ => 0, 0⟩⟩, ⟨by show 2 ≤ 2; omega, trivial, trivial⟩⟩
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes_disconnected_compass 2),
      (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩, w, rfl,
    rfl, ?_⟩
  -- event runs (11 Nov 2026): the idle program never moves
  rw [if_pos ⟨rfl, rfl⟩]
  intro h r d hadmE
  obtain ⟨hr0, -, -, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  have hc : ∀ t i, r.posAt t i = 0 := by
    intro t i
    have h1 : r.posAt t i = r.posAt 0 i :=
      idle_event_pos axes_disconnected_compass (k := 2) r t i
    rw [h1]
    show ((r.c₀ i).1.1 : P) = _
    rw [hr0]
    rfl
  show gatheringHolds r.posAt
  exact ⟨0, 0, fun t _ i => hc t i⟩

/-- The old round proof of `limited_compass_disconnected_goal_met`, kept as a check of the
round engine (the idle program never moves in a round run either). -/
theorem limited_compass_disconnected_goal_met_rounds
    (e : PlaneRun axes_disconnected_compass (idlePlaneAlgo axes_disconnected_compass 2))
    (he0 : e.conf 0 = PlaneInstance.initialConf axes_disconnected_compass
      (idlePlaneAlgo axes_disconnected_compass 2) rfl ⟨fun _ => 0, 0⟩)
    (hfl : ((partsOf axes_disconnected_compass goal_limited_compass).readings
      axes_disconnected_compass goal_limited_compass).faults _ _ e) :
    ∃ p : P, ∀ t ≥ 0, ∀ i, ((e.conf t i).1.1 : P) = p := by
  let w : (compose axes_disconnected_compass goal_limited_compass (partsOf
      axes_disconnected_compass goal_limited_compass)).World :=
    ⟨⟨2, ⟨fun _ => 0, 0⟩⟩, ⟨by show 2 ≤ 2; omega, trivial, trivial⟩⟩
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun
    (partsOf axes_disconnected_compass goal_limited_compass) e rfl).1 hfl
  have hconst : ∀ t i, posOf (idlePlaneAlgo axes_disconnected_compass 2) (e.conf t) i = 0 := by
    intro t
    induction t with
    | zero => intro i; simp [posOf, he0, PlaneInstance.initialConf, w]
    | succ t ih =>
      intro i
      have hstep := hnf t i
      simp only [posOf] at ih ⊢
      by_cases hi : i ∈ e.sched t
      · have h1 := step_active_position (PlaneAlgo.system axes_disconnected_compass
          (idlePlaneAlgo axes_disconnected_compass 2))
          (PlaneAlgo.algorithm axes_disconnected_compass (idlePlaneAlgo axes_disconnected_compass 2))
          (e.sched t) (e.adv t) (e.conf t) hi
        rw [hstep, h1]
        show stopPoint ((e.conf t i).1.1 : P)
          (((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal (e.conf t i).1.1))
          ((e.adv t).travel i) 1 = (0 : P)
        have hg : ((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal ((e.conf t i).1.1 : P))
            = ((e.conf t i).1.1 : P) := Frame.toGlobal_toLocal _ _
        have hs := stopPoint_self ((e.conf t i).1.1 : P) ((e.adv t).travel i) 1
        rw [hg] at *
        exact hs.trans (ih i)
      · have := RelaxedExecution.inactive_unchanged hstep hi
        rw [this]; exact ih i
  exact ⟨(0 : P), fun t _ i => hconst t i⟩

/-- **Non-vacuity**: in `(Compose.compose axes_no_multiplicity goal_no_multiplicity
  parts_no_multiplicity)`, the idle algorithm of three robots meets the
goal in the admitted instance in which both robots start at the same point. -/
theorem no_multiplicity_goal_met :
    ∃ (alg : (Compose.compose axes_no_multiplicity goal_no_multiplicity
        parts_no_multiplicity).Algo) (w : (Compose.compose axes_no_multiplicity
        goal_no_multiplicity parts_no_multiplicity).World),
      (Compose.compose axes_no_multiplicity goal_no_multiplicity parts_no_multiplicity).admits alg
          w ∧ (Compose.compose axes_no_multiplicity goal_no_multiplicity
          parts_no_multiplicity).Solves alg w := by
  have hadm : parts_no_multiplicity.AlgoAdmissible axes_no_multiplicity goal_no_multiplicity
      (idlePlaneAlgo axes_no_multiplicity 3) :=
    Compose.Parts.idle_algoAdmissible _ rfl (by show 3 ≤ 3; omega)
  let w : (Compose.compose axes_no_multiplicity goal_no_multiplicity parts_no_multiplicity).World :=
    ⟨⟨3, ⟨fun _ => 0, 0⟩⟩, ⟨by show 3 ≤ 3; omega, trivial, trivial⟩⟩
  refine ⟨⟨3, PlaneProgram.ofAlgo (idlePlaneAlgo axes_no_multiplicity 3),
      (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩, w, rfl,
    (solves_iff_runs _ (fun h => by cases h.1) _ _).2 ⟨rfl, ?_⟩⟩
  rintro h e ⟨he0, hsch, hfr, hfl⟩
  change PlaneRun _ (idlePlaneAlgo _ _) at e
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun _ e rfl).1 hfl
  have hconst : ∀ t i, ((e.conf t i).1.1 : P) = (0 : P) := by
    intro t
    induction t with
    | zero => intro i; rw [he0]; rfl
    | succ t ih =>
      intro i
      have hstep := hnf t i
      by_cases hi : i ∈ e.sched t
      · have h1 := step_active_position (PlaneAlgo.system axes_no_multiplicity
          (idlePlaneAlgo axes_no_multiplicity 3))
          (PlaneAlgo.algorithm axes_no_multiplicity (idlePlaneAlgo axes_no_multiplicity 3))
          (e.sched t) (e.adv t) (e.conf t) hi
        rw [hstep, h1]
        show stopPoint ((e.conf t i).1.1 : P)
          (((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal (e.conf t i).1.1))
          ((e.adv t).travel i) 1 = (0 : P)
        have hg : ((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal ((e.conf t i).1.1 : P))
            = ((e.conf t i).1.1 : P) := Frame.toGlobal_toLocal _ _
        have hs := stopPoint_self ((e.conf t i).1.1 : P) ((e.adv t).travel i) 1
        rw [hg] at *
        exact hs.trans (ih i)
      · have := RelaxedExecution.inactive_unchanged hstep hi
        rw [this]; exact ih i
  refine ⟨0, (0 : P), fun t _ i => ?_⟩
  exact hconst t i

/-- The three rows of `no-multiplicity` that are `Question`s, discharged over the uniform
model: the fixed-team impossibility of `Bridge` rules out the run of every uniform program on
the team of the instance (`composeT_questionT_of_question`). -/
theorem obligation_lb_Prencipe2007Impossibility_no_multiplicity_0_discharged :
    Claims.gathering.obligation_lb_Prencipe2007Impossibility_no_multiplicity_0 model_no_multiplicity
      model_no_multiplicity_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.no_multiplicity_question

theorem obligation_optimal_colours_no_multiplicity_discharged :
    Claims.gathering.obligation_optimal_colours_no_multiplicity model_no_multiplicity
      model_no_multiplicity_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.no_multiplicity_question

theorem obligation_optimal_time_no_multiplicity_discharged :
    Claims.gathering.obligation_optimal_time_no_multiplicity model_no_multiplicity
      model_no_multiplicity_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.no_multiplicity_question

/-- **Non-vacuity**: in `(Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync)`, the idle
  algorithm of two robots meets the
goal in the admitted instance in which both robots start at the same point. -/
theorem two_ssync_goal_met :
    ∃ (alg : (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).Algo) (w :
        (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).World),
      (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).admits alg w ∧
          (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).Solves alg w := by
  have hadm : parts_two_ssync.AlgoAdmissible axes_two_ssync goal_two_ssync
      (idlePlaneAlgo axes_two_ssync 2) :=
    Compose.Parts.idle_algoAdmissible _ rfl (by show 2 = 2; rfl)
  let w : (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).World :=
    ⟨⟨2, ⟨fun _ => 0, 0⟩⟩, ⟨by show 2 = 2; rfl, trivial, trivial⟩⟩
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes_two_ssync 2),
      (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩, w, rfl,
    (solves_iff_runs _ (fun h => by cases h.1) _ _).2 ⟨rfl, ?_⟩⟩
  rintro h e ⟨he0, hsch, hfr, hfl⟩
  change PlaneRun _ (idlePlaneAlgo _ _) at e
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun _ e rfl).1 hfl
  have hconst : ∀ t i, ((e.conf t i).1.1 : P) = (0 : P) := by
    intro t
    induction t with
    | zero => intro i; rw [he0]; rfl
    | succ t ih =>
      intro i
      have hstep := hnf t i
      by_cases hi : i ∈ e.sched t
      · have h1 := step_active_position (PlaneAlgo.system axes_two_ssync
          (idlePlaneAlgo axes_two_ssync 2))
          (PlaneAlgo.algorithm axes_two_ssync (idlePlaneAlgo axes_two_ssync 2))
          (e.sched t) (e.adv t) (e.conf t) hi
        rw [hstep, h1]
        show stopPoint ((e.conf t i).1.1 : P)
          (((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal (e.conf t i).1.1))
          ((e.adv t).travel i) 1 = (0 : P)
        have hg : ((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal ((e.conf t i).1.1 : P))
            = ((e.conf t i).1.1 : P) := Frame.toGlobal_toLocal _ _
        have hs := stopPoint_self ((e.conf t i).1.1 : P) ((e.adv t).travel i) 1
        rw [hg] at *
        exact hs.trans (ih i)
      · have := RelaxedExecution.inactive_unchanged hstep hi
        rw [this]; exact ih i
  refine ⟨0, (0 : P), fun t _ i => ?_⟩
  exact hconst t i

theorem obligation_optimal_colours_two_ssync_discharged :
    Claims.gathering.obligation_optimal_colours_two_ssync model_two_ssync
      model_two_ssync_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.two_ssync_question

theorem obligation_optimal_time_two_ssync_discharged :
    Claims.gathering.obligation_optimal_time_two_ssync model_two_ssync
      model_two_ssync_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.two_ssync_question

/-- Row 6, fixed-team form: no program of the fixed-team assembler gathers from a start with
exactly two distinct points (two robots). -/
theorem obligation_lb_Flocchini2016Constant_two_ssync_0_fixed :
    ∀ alg : (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).Algo, ∀ w :
        (Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync).World, ((Compose.compose
        axes_two_ssync goal_two_ssync parts_two_ssync).size w = 2) → ¬ (Compose.compose
        axes_two_ssync goal_two_ssync parts_two_ssync).Solves alg w := by
  rintro ⟨k, alg, hadm⟩ ⟨⟨k', inst⟩, hwf⟩ hsize
  by_cases hkk : k = k'
  · subst hkk
    have hk2 : k = 2 := hadm.2.2
    subst hk2
    have hinj : Function.Injective inst.start := by
      have h : (Finset.univ.image inst.start).card = 2 := hsize
      have h2 : (Finset.univ.image inst.start).card = (Finset.univ : Finset (Fin 2)).card := by
        rw [h]; simp
      exact fun a b hab => Finset.card_image_iff.1 h2 (Finset.mem_coe.2 (Finset.mem_univ a))
        (Finset.mem_coe.2 (Finset.mem_univ b)) hab
    exact Bridge.not_solves goal_two_ssync rfl (m := 0) alg hadm inst hwf hinj
  · exact fun hs => hkk hs.1

/-- **Row 6**: no uniform program gathers from a start with exactly two distinct points; the
run of the program on the team of the instance is a fixed-team program. -/
theorem obligation_lb_Flocchini2016Constant_two_ssync_0_discharged :
    Claims.gathering.obligation_lb_Flocchini2016Constant_two_ssync_0 model_two_ssync
      model_two_ssync_assumptions := fun u w hsize =>
  obligation_lb_Flocchini2016Constant_two_ssync_0_fixed
    (Compose.uniformRun axes_two_ssync goal_two_ssync
      (parts_two_ssync.readings axes_two_ssync goal_two_ssync)
      (parts_two_ssync.admitsIdle axes_two_ssync goal_two_ssync rfl) u () w.1.1) w hsize

/-- **Non-vacuity**: in `(Compose.compose axes_homonymous goal_homonymous parts_homonymous)`, the
  idle algorithm of two robots meets the
goal in the admitted instance in which both robots start at the same point. -/
theorem homonymous_goal_met :
    ∃ (alg : (Compose.compose axes_homonymous goal_homonymous parts_homonymous).Algo) (w :
        (Compose.compose axes_homonymous goal_homonymous parts_homonymous).World),
      (Compose.compose axes_homonymous goal_homonymous parts_homonymous).admits alg w ∧
          (Compose.compose axes_homonymous goal_homonymous parts_homonymous).Solves alg w := by
  have hadm : parts_homonymous.AlgoAdmissible axes_homonymous goal_homonymous
      (idlePlaneAlgo axes_homonymous 2) :=
    Compose.Parts.idle_algoAdmissible _ rfl (by show 2 ≤ 2; omega)
  let w : (Compose.compose axes_homonymous goal_homonymous parts_homonymous).World :=
    ⟨⟨2, ⟨fun _ => 0, 0⟩⟩, ⟨by show 2 ≤ 2; omega, trivial, trivial⟩⟩
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes_homonymous 2),
      (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩, w, rfl,
    (solves_iff_runs _ (fun h => by cases h.1) _ _).2 ⟨rfl, ?_⟩⟩
  rintro h e ⟨he0, hsch, hfr, hfl⟩
  change PlaneRun _ (idlePlaneAlgo _ _) at e
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun _ e rfl).1 hfl
  have hconst : ∀ t i, ((e.conf t i).1.1 : P) = (0 : P) := by
    intro t
    induction t with
    | zero => intro i; rw [he0]; rfl
    | succ t ih =>
      intro i
      have hstep := hnf t i
      by_cases hi : i ∈ e.sched t
      · have h1 := step_active_position (PlaneAlgo.system axes_homonymous
          (idlePlaneAlgo axes_homonymous 2))
          (PlaneAlgo.algorithm axes_homonymous (idlePlaneAlgo axes_homonymous 2))
          (e.sched t) (e.adv t) (e.conf t) hi
        rw [hstep, h1]
        show stopPoint ((e.conf t i).1.1 : P)
          (((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal (e.conf t i).1.1))
          ((e.adv t).travel i) 1 = (0 : P)
        have hg : ((e.adv t).frames i).toGlobal (((e.adv t).frames i).toLocal ((e.conf t i).1.1 : P))
            = ((e.conf t i).1.1 : P) := Frame.toGlobal_toLocal _ _
        have hs := stopPoint_self ((e.conf t i).1.1 : P) ((e.adv t).travel i) 1
        rw [hg] at *
        exact hs.trans (ih i)
      · have := RelaxedExecution.inactive_unchanged hstep hi
        rw [this]; exact ih i
  refine ⟨0, (0 : P), fun t _ i => ?_⟩
  exact hconst t i

/-- Row 10, in the anonymous case (the engine does not model identifiers; `ids = homonymous 1`
is the survey's own precondition "with one identifier"). -/
theorem obligation_lb_Asahiro2025MAS_homonymous_0_discharged :
    Claims.gathering.obligation_lb_Asahiro2025MAS_homonymous_0 model_homonymous
      model_homonymous_assumptions :=
  composeT_questionT_of_question _ _ _ _ _ Bridge.homonymous_question

/-- One colour does not suffice for full-light SSYNC gathering, with native
counterexecutions and a global solving witness; see `OneColourLower.nonvacuous`. -/
theorem obligation_lb_Prencipe2007Impossibility_lights_ssync_0_discharged :
    Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_ssync_0 model_lights_ssync
      model_lights_ssync_assumptions :=
  TeamClass.questionOnT_of_exact_teams _ _ _ _ _ trivial fun j =>
    composeT_questionOnT_colours_of_questionOn _ _ _ j 1 OneColourLower.question

/-- Native Byzantine SSYNC impossibility. The paired certificates are proved in `FaultNonvacuity`; they do not
assert a uniform solver. -/
theorem obligation_lb_Agmon2006Fault_byzantine_ssync_0_discharged :
    Claims.gathering.obligation_lb_Agmon2006Fault_byzantine_ssync_0 model_byzantine_ssync
      model_byzantine_ssync_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 3 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.byzantineSsyncScopedQuestion)

theorem obligation_optimal_colours_byzantine_ssync_discharged :
    Claims.gathering.obligation_optimal_colours_byzantine_ssync model_byzantine_ssync
      model_byzantine_ssync_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 3 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.byzantineSsyncScopedQuestion)

theorem obligation_optimal_time_byzantine_ssync_discharged :
    Claims.gathering.obligation_optimal_time_byzantine_ssync model_byzantine_ssync
      model_byzantine_ssync_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 3 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.byzantineSsyncScopedQuestion)

/-- Native stand-up indulgent rendezvous impossibility, for any number of
colours. The three obligation names below share the one mathematical result. -/
theorem obligation_lb_Bramas2023Indulgent_two_lights_crash_0_discharged :
    Claims.gathering.obligation_lb_Bramas2023Indulgent_two_lights_crash_0 model_two_lights_crash
      model_two_lights_crash_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 2 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.indulgentScopedQuestion)

theorem obligation_optimal_colours_two_lights_crash_discharged :
    Claims.gathering.obligation_optimal_colours_two_lights_crash model_two_lights_crash
      model_two_lights_crash_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 2 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.indulgentScopedQuestion)

theorem obligation_optimal_time_two_lights_crash_discharged :
    Claims.gathering.obligation_optimal_time_two_lights_crash model_two_lights_crash
      model_two_lights_crash_assumptions :=
  TeamClass.assembleT_questionOnT_exact_of_team _ _ 2 _ _ _
    ((scopedQuestion_finite_iff_questionOn _ _).1 FaultContracts.indulgentScopedQuestion)

end MobilityMatters.Survey.Gathering.Proofs
