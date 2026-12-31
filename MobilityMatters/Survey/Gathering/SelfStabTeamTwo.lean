module

public import MobilityMatters.Survey.Gathering.HeribanTwoLightsConvergence
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.Models.LightsSsyncSelfstab
public import MobilityMatters.Formalization.Claims.Gathering.LightsSsyncSelfstab
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsyncSelfstab

@[expose] public section

/-!
# `lights-ssync-selfstab` at team two: one colour fails, two colours suffice

The variant `lights-ssync-selfstab` (full lights, SSYNC, strong multiplicity detection, rigid
moves, no common frame, every team `n ≥ 2`) is the uniform model
`model_lights_ssync_selfstab_program_lights = Compose.composeT axes_lights_ssync_selfstab
  goal_lights_ssync_selfstab parts_lights_ssync_selfstab rfl`
(6 Nov 2026): one program for every team, the team supplied by the instance.  A uniform program
must therefore also solve the instances of team two, and there the argument of Suzuki and
Yamashita ([Suzuki1999Formation], Theorem 3.1) applies.

* **The obstruction** (`lights_one_not_solves_m`): the engine argument of
  `TwoRobotNormalised` (the normalised adversary: each robot sees itself at the origin and the
  other robot at `(1, 0)`; moves reach their destination) is repeated here over the axes
  `axes2m d mem mv sch`, which differ from `axes2` only by the multiplicity level `d`.  With two
  robots at distinct points the view is a function of the colours whatever the level
  (`view_lights_m`), so a one-colour program loses the colour game (`wins_of_own`).  The
  frames axis of the variant is `none` (every similarity, re-chosen each round), the scheduler
  is SSYNC and rigid moves reach their destination: the adversary is legal in the model.
* **The witness** (`algorithmS_solves`): Algorithm 1 of [Heriban2018Optimally], read through the
  support of the strong-multiplicity view (`toNone`), solves every instance of team two in the
  same model, with two colours (rigid moves are the travel `τ = 1` of the convergence proof
  `HeribanTwoLights.rendezvous_gathers`).

Rows of `verify/survey/gathering.md`:

* row 84, `obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0`: **proved** as generated
  (`obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_discharged_program_lights`); non-vacuity:
  `nonvacuousT_program_lights` (a two-colour solver of team two in the same model, and a one-colour program
  covering a start of two distinct robots);
* row 83 (two colours suffice) and row 85 (exactly two colours): proved on the **sub-family**
  team two (`Bound.exact 2`); the every-`n` algorithm of [Bonnet2026Deterministic] is not
  formalised.
-/

namespace MobilityMatters.Survey.Gathering.SelfStabTeamTwo

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotColourGame
  MobilityMatters.Survey.Gathering.TwoRobotNormalised
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering memoryOf_access)

/-! ## The two-robot axes with a multiplicity level -/

/-- The axes of `axes2` with the multiplicity level `d`. -/
def axes2m (d : PlaneMultiplicity) (mem : PlaneMemory) (mv : PlaneMovement)
    (sch : PlaneScheduler) : PlaneAxes where
  body := .point
  scheduler := sch
  memory := mem
  frames := .none
  movement := mv
  multiplicity := d
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

theorem axes_lights_ssync_selfstab_eq :
    axes_lights_ssync_selfstab = axes2m .strong .lights .rigid .ssync := rfl

/-! ## The engine under normalised frames (as `TwoRobotNormalised`, any multiplicity) -/

section Engine

variable {d : PlaneMultiplicity} {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
  (alg : PlaneAlgo (axes2m d mem mv sch) 2)

/-- The configurations of the engine for the algorithm. -/
abbrev Cf := Configuration (PlaneAlgo.system (axes2m d mem mv sch) alg)
  (planeState (axes2m d mem mv sch).memory)

/-- The colours of the algorithm. -/
abbrev Lt := (PlaneAlgo.system (axes2m d mem mv sch) alg).Light

/-- The normalised adversary. -/
noncomputable def advOf (c : Cf alg) : PlaneAdv 2 :=
  ⟨fun i => frameAt (c i).1.1 (c (oth i)).1.1, fun _ => 1⟩

variable (cv : Lt alg → Lt alg →
  planeView (axes2m d mem mv sch).multiplicity.level (axes2m d mem mv sch).memory.access alg.c 2)

/-- The view hypothesis: under the normalised adversary, the view of a robot is `cv` of its
own colour and the other robot's colour. -/
def ViewIs : Prop :=
  ∀ c : Cf alg, (c 0).1.1 ≠ (c 1).1.1 → ∀ i,
    planeSnapshot.view (d := (axes2m d mem mv sch).multiplicity.level) (c := alg.c) (n := 2)
      (axes2m d mem mv sch).memory.access
      ((PlaneAlgo.system (axes2m d mem mv sch) alg).look (advOf alg c) (fun j => (c j).1) i)
      = cv (c i).1.2 (c (oth i)).1.2

/-- The colour game of the algorithm under the normalised adversary. -/
noncomputable def gameOf : Game (Lt alg) where
  x := alg.initLight
  D := fun a b => cls (alg.compute (cv a b)).2.2
  N := fun a b => (alg.compute (cv a b)).2.1

theorem step_active (hv : ViewIs alg cv) (c : Cf alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    step (PlaneAlgo.system (axes2m d mem mv sch) alg) (PlaneAlgo.algorithm (axes2m d mem mv sch) alg)
        A (advOf alg c) c i =
      (((frameAt (c i).1.1 (c (oth i)).1.1).toGlobal
          (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.2,
        (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.1),
        (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).1) := by
  have h := hv c hne i
  have hc : (PlaneAlgo.algorithm (axes2m d mem mv sch) alg).compute (c i).2
      ((PlaneAlgo.system (axes2m d mem mv sch) alg).look (advOf alg c) (fun j => (c j).1) i) =
      alg.compute (cv (c i).1.2 (c (oth i)).1.2) := by
    show alg.compute (planeSnapshot.view (d := (axes2m d mem mv sch).multiplicity.level)
        (c := alg.c) (n := 2) (axes2m d mem mv sch).memory.access
        ((PlaneAlgo.system (axes2m d mem mv sch) alg).look (advOf alg c)
          (fun j => (c j).1) i)) = _
    rw [h]
  simp only [step, if_pos hi]
  rw [hc]
  have hm := planeMove_travel_one (axes2m d mem mv sch).movement (advOf alg c)
    (fun j => (c j).1) i (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.2 rfl
  exact congrArg (fun x => ((x, _), _)) hm

/-- **A safe move keeps the robots apart**, and the colours follow the game. -/
theorem step_safe (hv : ViewIs alg cv) (c : Cf alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (m : Move)
    (hs : (gameOf alg cv).safe ((c 0).1.2, (c 1).1.2) m) :
    let c' := step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) (actSet m) (advOf alg c) c
    (c' 0).1.1 ≠ (c' 1).1.1 ∧
      ((c' 0).1.2, (c' 1).1.2) = (gameOf alg cv).next ((c 0).1.2, (c 1).1.2) m := by
  intro c'
  have hF0 : frameAt (c 0).1.1 (c (oth 0)).1.1 = nf (c 0).1.1 (c 1).1.1 hne := frameAt_of_ne hne
  have hF1 : frameAt (c 1).1.1 (c (oth 1)).1.1 = nf (c 1).1.1 (c 0).1.1 (Ne.symm hne) :=
    frameAt_of_ne (Ne.symm hne)
  have a0 : ∀ A : Set (Fin 2), 0 ∈ A → step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) A (advOf alg c) c 0 =
      (((nf (c 0).1.1 (c 1).1.1 hne).toGlobal (alg.compute (cv (c 0).1.2 (c 1).1.2)).2.2,
        (alg.compute (cv (c 0).1.2 (c 1).1.2)).2.1), (alg.compute (cv (c 0).1.2 (c 1).1.2)).1) := by
    intro A hA
    rw [step_active alg cv hv c hne A 0 hA, hF0]
    rfl
  have a1 : ∀ A : Set (Fin 2), 1 ∈ A → step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) A (advOf alg c) c 1 =
      (((nf (c 1).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal
          (alg.compute (cv (c 1).1.2 (c 0).1.2)).2.2,
        (alg.compute (cv (c 1).1.2 (c 0).1.2)).2.1), (alg.compute (cv (c 1).1.2 (c 0).1.2)).1) := by
    intro A hA
    rw [step_active alg cv hv c hne A 1 hA, hF1]
    rfl
  have i0 : ∀ A : Set (Fin 2), 0 ∉ A → step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) A (advOf alg c) c 0 = c 0 :=
    fun A hA => step_inactive _ _ A _ c hA
  have i1 : ∀ A : Set (Fin 2), 1 ∉ A → step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) A (advOf alg c) c 1 = c 1 :=
    fun A hA => step_inactive _ _ A _ c hA
  set D0 := (alg.compute (cv (c 0).1.2 (c 1).1.2)).2.2 with hD0
  set D1 := (alg.compute (cv (c 1).1.2 (c 0).1.2)).2.2 with hD1
  have g0 := nf_toGlobal_eq_other (c 0).1.1 (c 1).1.1 hne D0
  have g1 := nf_toGlobal_eq_other (c 1).1.1 (c 0).1.1 (Ne.symm hne) D1
  have z0 := nf_toGlobal_eq_self (c 0).1.1 (c 1).1.1 hne D0
  have z1 := nf_toGlobal_eq_self (c 1).1.1 (c 0).1.1 (Ne.symm hne) D1
  cases m with
  | r0 =>
    have hs' : cls D0 ≠ .hit := hs
    rw [Ne, cls_hit] at hs'
    simp only [c', actSet]
    rw [a0 _ (Set.mem_singleton 0), i1 _ (by simp)]
    refine ⟨fun h => hs' (g0.1 h), rfl⟩
  | r1 =>
    have hs' : cls D1 ≠ .hit := hs
    rw [Ne, cls_hit] at hs'
    simp only [c', actSet]
    rw [a1 _ (Set.mem_singleton 1), i0 _ (by simp)]
    refine ⟨fun h => hs' (g1.1 h.symm), rfl⟩
  | both =>
    have hs' : (cls D0 = .hit ∧ cls D1 ≠ .stay) ∨ (cls D1 = .hit ∧ cls D0 ≠ .stay) ∨
        (cls D0 = .stay ∧ cls D1 = .stay) := hs
    simp only [c', actSet]
    rw [a0 _ (Set.mem_univ 0), a1 _ (Set.mem_univ 1)]
    refine ⟨?_, rfl⟩
    show (nf (c 0).1.1 (c 1).1.1 hne).toGlobal D0 ≠ (nf (c 1).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal D1
    rcases hs' with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
    · intro h
      have e : (nf (c 0).1.1 (c 1).1.1 hne).toGlobal D0 = (c 1).1.1 := g0.2 (cls_hit.1 h0)
      have hz : D1 = 0 := z1.1 (h.symm.trans e)
      exact h1 (by rw [hz]; exact cls_zero)
    · intro h
      have e : (nf (c 1).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal D1 = (c 0).1.1 := g1.2 (cls_hit.1 h1)
      have hz : D0 = 0 := z0.1 (h.trans e)
      exact h0 (by rw [hz]; exact cls_zero)
    · intro h
      have hD0 : D0 ≠ e1 := fun h' => by rw [cls_hit.2 h'] at h0; exact absurd h0 (by decide)
      have hD1 : D1 ≠ e1 := fun h' => by rw [cls_hit.2 h'] at h1; exact absurd h1 (by decide)
      have e0 := z0.2 ((cls_stay hD0).1 h0)
      have e1' := z1.2 ((cls_stay hD1).1 h1)
      exact hne (e0.symm.trans (h.trans e1'))

/-- The configurations of the execution that plays the schedule `μ`. -/
noncomputable def confSeq (μ : ℕ → Move) (c0 : Cf alg) : ℕ → Cf alg
  | 0 => c0
  | t + 1 => step (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) (actSet (μ t))
      (advOf alg (confSeq μ c0 t)) (confSeq μ c0 t)

theorem confSeq_apart (hv : ViewIs alg cv) (μ : ℕ → Move)
    (hs : ∀ t, (gameOf alg cv).safe ((gameOf alg cv).state μ t) (μ t))
    (c0 : Cf alg) (h0 : (c0 0).1.1 ≠ (c0 1).1.1) (hl0 : (c0 0).1.2 = alg.initLight)
    (hl1 : (c0 1).1.2 = alg.initLight) (t : ℕ) :
    (confSeq alg μ c0 t 0).1.1 ≠ (confSeq alg μ c0 t 1).1.1 ∧
      ((confSeq alg μ c0 t 0).1.2, (confSeq alg μ c0 t 1).1.2) = (gameOf alg cv).state μ t := by
  induction t with
  | zero =>
    refine ⟨h0, ?_⟩
    show ((c0 0).1.2, (c0 1).1.2) = (alg.initLight, alg.initLight)
    rw [hl0, hl1]
    exact rfl
  | succ t ih =>
    have hsafe := hs t
    rw [← ih.2] at hsafe
    obtain ⟨hne', hcol⟩ := step_safe alg cv hv (confSeq alg μ c0 t) ih.1 (μ t) hsafe
    refine ⟨hne', ?_⟩
    show _ = (gameOf alg cv).next ((gameOf alg cv).state μ t) (μ t)
    rw [← ih.2]
    exact hcol

/-- **A winning colour game defeats the algorithm** (any multiplicity level). -/
theorem not_solves_of_wins (goal : PlaneGoal) (hg : goal.family = .gathering)
    (hsch : sch = .ssync ∨ sch = .async) (hv : ViewIs alg cv) (hw : (gameOf alg cv).Wins)
    (hadm : (partsOf (axes2m d mem mv sch) goal).AlgoAdmissible (axes2m d mem mv sch) goal alg)
        (inst : PlaneInstance 2)
    (hwf : (partsOf (axes2m d mem mv sch) goal).WellFormed (axes2m d mem mv sch) goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2m d mem mv sch) goal (partsOf (axes2m d mem mv sch) goal)).Solves
      ⟨2, PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
          ⟨⟨2, inst⟩, hwf⟩ := by
  intro hS
  obtain ⟨μ, hs, hf0, hf1⟩ := hw
  let c0 : Cf alg := PlaneInstance.initialConf (axes2m d mem mv sch) alg rfl inst
  have h0 : (c0 0).1.1 ≠ (c0 1).1.1 := hne
  let ex : Execution (PlaneAlgo.system (axes2m d mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2m d mem mv sch) alg) :=
    { conf := confSeq alg μ c0
      sched := fun t => actSet (μ t)
      adv := fun t => advOf alg (confSeq alg μ c0 t)
      step_eq := fun _ => rfl }
  have hfair : ex.sched.Fair := by
    intro a t
    fin_cases a
    · obtain ⟨t', ht', h⟩ := hf0 t
      exact ⟨t', ht', mem_actSet_zero h⟩
    · obtain ⟨t', ht', h⟩ := hf1 t
      exact ⟨t', ht', mem_actSet_one h⟩
  -- the goal on the round run: directly (SSYNC), or through the event run that the round run
  -- is (ASYNC, `compose_solves_gathers_round`, 11 Nov 2026)
  have hres : gatheringHolds (fun t i => (ex.conf t i).1.1) := by
    rcases hsch with rfl | rfl
    · have hev : ¬ ((partsOf (axes2m d mem mv .ssync) goal).readings (axes2m d mem mv .ssync)
          goal).events := fun h => by cases h.1
      have hsol := ((solves_iff_runs _ hev _ _).1 hS).2
      have hsched : ((partsOf (axes2m d mem mv .ssync) goal).readings (axes2m d mem mv .ssync)
          goal).sched _ _ ex.toRun := ⟨fun t => actSet_nonempty (μ t), hfair⟩
      have := hsol rfl ex.toRun ⟨rfl, hsched, by intro t i; exact Subgroup.mem_top _,
        (Parts.none_holdsRun (partsOf (axes2m d mem mv .ssync) goal) ex.toRun rfl).2 ex.noFaults⟩
      exact (Parts.gathering_goalRun_none (partsOf (axes2m d mem mv .ssync) goal) ex.toRun _
        (goalOf_gathering hg) rfl).1 this
    · exact compose_solves_gathers_round (partsOf (axes2m d mem mv .async) goal) ⟨rfl, rfl⟩ rfl
        (goalOf_gathering hg) _ _ hS (by norm_num) rfl ex rfl hfair (fun t i => Subgroup.mem_top _)
  simp only [gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hres
  obtain ⟨T', p, hp⟩ := hres
  have hT := (confSeq_apart alg cv hv μ hs c0 h0 rfl rfl T').1
  exact hT ((hp T' le_rfl 0).trans (hp T' le_rfl 1).symm)

end Engine

/-! ## The full-light view under the normalised adversary, any multiplicity level -/

theorem frameAt_self_other_m {d : PlaneMultiplicity} {mem : PlaneMemory} {mv : PlaneMovement}
    {sch : PlaneScheduler} {alg : PlaneAlgo (axes2m d mem mv sch) 2} (c : Cf alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c i).1.1 = 0 ∧
      (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c (oth i)).1.1 = e1 := by
  have h : (c i).1.1 ≠ (c (oth i)).1.1 := by
    fin_cases i
    · exact hne
    · exact Ne.symm hne
  rw [frameAt_of_ne h]
  exact ⟨nf_toLocal_self _ _ h, nf_toLocal_other _ _ h⟩

section Lights

variable {d : PlaneMultiplicity} {mv : PlaneMovement} {sch : PlaneScheduler}
  (alg : PlaneAlgo (axes2m d .lights mv sch) 2)

/-- The LUMI view under the normalised adversary, at the multiplicity level `d`: the robot at
the origin, the two points, its own colour, and the two robots with their colours. -/
noncomputable def cvLightsM (a b : Lt alg) :
    planeView (axes2m d .lights mv sch).multiplicity.level (axes2m d .lights mv sch).memory.access
      alg.c 2 :=
  (⟨0, Multiplicity.observe d.level (0 ::ₘ {e1}), some a,
      Multiplicity.observe d.level ((0, a) ::ₘ {(e1, b)})⟩ :
    LightView d.level (Fin alg.c) 2)

theorem view_lights_m : ViewIs alg (cvLightsM alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameAt_self_other_m c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advOf alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe d.level (visiblePositions .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) i), some (c i).1.2,
      Multiplicity.observe d.level ((((advOf alg c).frames i).toLocal (c i).1.1, (c i).1.2) ::ₘ
        (visibleColoredRobots .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) (fun j => (c j).1.2) i))⟩ : LightView d.level (Fin alg.c) 2) = _
  simp only [visiblePositions, visibleColoredRobots, advOf, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

/-- **No one-colour LUMI program gathers two robots**, at any multiplicity level (any movement;
SSYNC or ASYNC), from any start with two distinct points. -/
theorem lights_one_not_solves_m (goal : PlaneGoal) (hg : goal.family = .gathering)
    (hsch : sch = .ssync ∨ sch = .async) (hc : alg.c ≤ 1)
    (hadm : (partsOf (axes2m d .lights mv sch) goal).AlgoAdmissible (axes2m d .lights mv sch) goal
        alg) (inst : PlaneInstance 2)
    (hwf : (partsOf (axes2m d .lights mv sch) goal).WellFormed (axes2m d .lights mv sch)
        goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2m d .lights mv sch) goal (partsOf (axes2m d .lights mv sch) goal)).Solves
      ⟨2, PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
          ⟨⟨2, inst⟩, hwf⟩ := by
  have : Subsingleton (Lt alg) :=
    ⟨fun a b => Fin.ext (by have := (a : Fin alg.c).isLt; have := (b : Fin alg.c).isLt; omega)⟩
  exact not_solves_of_wins alg (cvLightsM alg) goal hg hsch (view_lights_m alg)
    (wins_of_own _ (fun a b b' => by rw [Subsingleton.elim b b'])
      (fun a b b' => by rw [Subsingleton.elim b b'])) hadm inst hwf hne

end Lights

/-! ## The model `lights-ssync-selfstab` at team two -/

/-- Shorthand for the fixed-team model of the variant. -/
noncomputable abbrev MS := Compose.compose axes_lights_ssync_selfstab goal_lights_ssync_selfstab
    parts_lights_ssync_selfstab

theorem wf2 : parts_lights_ssync_selfstab.WellFormed axes_lights_ssync_selfstab
    goal_lights_ssync_selfstab
    ⟨2, inst2⟩ :=
  ⟨show 2 ≤ 2 from le_rfl, trivial, trivial⟩

/-- The instance of team two with the robots at `0` and `(1, 0)`. -/
noncomputable def w2 : model_lights_ssync_selfstab_program_lights.World := ⟨⟨2, inst2⟩, wf2⟩

/-- **The fixed-team obstruction**: no admitted program of team two with at most one colour
solves the start `0, (1, 0)` of the model. -/
theorem fixed_one_not_solves (p : PlaneProgram axes_lights_ssync_selfstab 2)
    (hp : parts_lights_ssync_selfstab.Admissible axes_lights_ssync_selfstab
        goal_lights_ssync_selfstab p) (hc : p.c ≤ 1) :
    ¬ MS.Solves ⟨2, p, hp⟩ ⟨⟨2, inst2⟩, wf2⟩ :=
  lights_one_not_solves_m (d := .strong) (mv := .rigid) (sch := .ssync) (p.at inst2.pattern)
    goal_lights_ssync_selfstab rfl (Or.inl rfl) hc (Compose.Parts.algoAdmissible_at _ hp _)
        inst2 wf2 inst2_ne

/-- The uniform run of a program at the team of `w2`. -/
theorem run_at_two (u : model_lights_ssync_selfstab_program_lights.Algo) :
    uniformRun axes_lights_ssync_selfstab goal_lights_ssync_selfstab
      (parts_lights_ssync_selfstab.readings axes_lights_ssync_selfstab goal_lights_ssync_selfstab)
      (parts_lights_ssync_selfstab.admitsIdle axes_lights_ssync_selfstab goal_lights_ssync_selfstab
        rfl) u () 2 =
      ⟨2, u.1.run 2, u.2 2 (show 2 ≤ 2 from le_rfl)⟩ := by
  unfold uniformRun
  exact dite_eq_left_of_eq_true
    (eq_true (show TeamOk goal_lights_ssync_selfstab.team 2 from show 2 ≤ 2 from le_rfl))

/-- **No uniform one-colour program solves the team-two instance `w2`.** -/
theorem uniform_one_not_solves (u : model_lights_ssync_selfstab_program_lights.Algo)
    (hc : model_lights_ssync_selfstab_program_lights.coloursAt u w2 ≤ 1) :
    ¬ model_lights_ssync_selfstab_program_lights.Solves u w2 := by
  intro hs
  change MS.Solves (uniformRun axes_lights_ssync_selfstab goal_lights_ssync_selfstab
    (parts_lights_ssync_selfstab.readings axes_lights_ssync_selfstab goal_lights_ssync_selfstab)
    (parts_lights_ssync_selfstab.admitsIdle axes_lights_ssync_selfstab goal_lights_ssync_selfstab
      rfl) u () 2) w2 at hs
  change MS.colours (uniformRun axes_lights_ssync_selfstab goal_lights_ssync_selfstab
    (parts_lights_ssync_selfstab.readings axes_lights_ssync_selfstab goal_lights_ssync_selfstab)
    (parts_lights_ssync_selfstab.admitsIdle axes_lights_ssync_selfstab goal_lights_ssync_selfstab
      rfl) u () 2) ≤ 1 at hc
  rw [run_at_two] at hs hc
  exact fixed_one_not_solves (u.1.run 2) _ hc hs

/-- The uniform impossibility on any team class that covers `w2`. -/
theorem questionOnT_of_covers_w2 (a : Bound model_lights_ssync_selfstab_program_lights.World)
    (ha : ∀ C u, a.teamIn C w2 (model_lights_ssync_selfstab_program_lights.teamAt u w2)) :
    QuestionOnT model_lights_ssync_selfstab_program_lights (fun _ => True) a
      (Bound.atMost (fun _ => 1)) .finite .finite := by
  rintro ⟨u, C, -, hc, -, -, hs⟩
  have hcov : Covers model_lights_ssync_selfstab_program_lights a C u w2 ∧ True :=
    ⟨⟨composeT_admits parts_lights_ssync_selfstab rfl u w2, ha C u⟩, trivial⟩
  exact uniform_one_not_solves u (hc w2 hcov) (hs w2 hcov)

/-- **Row 84, `obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0`, discharged**: no
uniform one-colour program solves every admitted instance of `model_lights_ssync_selfstab_program_lights`
(it would solve the team-two start `0, (1, 0)`, where the normalised adversary of two
oblivious robots wins, [Suzuki1999Formation] Theorem 3.1).  Non-vacuity: `nonvacuousT_program_lights`. -/
theorem obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_discharged_program_lights :
    Claims.gathering.obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0
      model_lights_ssync_selfstab_program_lights model_lights_ssync_selfstab_program_lights_assumptions :=
  questionOnT_of_covers_w2 .finite (fun _ _ => trivial)

/-- The same impossibility on the sub-family team two. -/
theorem lower_team2_program_lights :
    QuestionOnT model_lights_ssync_selfstab_program_lights (fun _ => True) (Bound.exact 2)
      (Bound.atMost (fun _ => 1)) .finite .finite :=
  questionOnT_of_covers_w2 (Bound.exact 2) (fun _ _ => rfl)

/-! ## Heriban's Algorithm 1 under strong multiplicity and rigid moves -/

/-- The full-light view of the variant with two robots and two colours. -/
abbrev ViewS := planeView .strong .both 2 2

/-- Forget the multiplicities: the support of the strong view. -/
noncomputable def toNone (v : ViewS) : HeribanTwoLights.View :=
  (⟨v.own, v.seen.support, v.ownLight, v.othersLights.support⟩ : LightView .none (Fin 2) 2)

/-- Algorithm 1 of [Heriban2018Optimally], reading the support of the strong view. -/
noncomputable def planeAlgorithmS : PlaneAlgo axes_lights_ssync_selfstab 2 where
  c := 2
  init := fun _ => false
  initLight := HeribanTwoLights.white
  compute := fun v => let r := HeribanTwoLights.localRule (toNone v); (fun _ => false, r.1, r.2)

theorem planeAlgorithmS_admissible :
    parts_lights_ssync_selfstab.AlgoAdmissible axes_lights_ssync_selfstab
        goal_lights_ssync_selfstab planeAlgorithmS := by
  refine ⟨lightConstraint_both _, ?_, show 2 ≤ 2 from le_rfl⟩
  intro s s' v
  rfl

/-- The actual strong view of robot `i`. -/
noncomputable def actualViewS (adv : PlaneAdv 2) (cfg : HeribanTwoLights.Config) (i : Fin 2) :
    ViewS :=
  planeSnapshot.view .both
    ((planeLightSystem 2 .strong .unlimited .rigid .both 2).look adv cfg i)

theorem toNone_actual (adv : PlaneAdv 2) (cfg : HeribanTwoLights.Config) (i : Fin 2) :
    toNone (actualViewS adv cfg i) = HeribanTwoLights.actualView adv cfg i := by
  show (⟨_, (Multiset.toFinsupp _).support, _, (Multiset.toFinsupp _).support⟩ :
    LightView .none (Fin 2) 2) = ⟨_, Multiset.toFinset _, _, Multiset.toFinset _⟩
  rw [Multiset.toFinsupp_support, Multiset.toFinsupp_support]
  rfl

theorem native_stepS (act : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync_selfstab planeAlgorithmS)
      (planeState axes_lights_ssync_selfstab.memory)) :
    (fun i => (Common.step (PlaneAlgo.system axes_lights_ssync_selfstab planeAlgorithmS)
      (PlaneAlgo.algorithm axes_lights_ssync_selfstab planeAlgorithmS) act adv cfg i).1) =
      HeribanTwoLights.step 1 act (fun _ => 1) (fun i => (cfg i).1) := by
  funext i
  by_cases hi : i ∈ act
  · simp only [Common.step, hi, ↓reduceIte, HeribanTwoLights.step]
    have hc : HeribanTwoLights.localRule (toNone (actualViewS adv (fun j => (cfg j).1) i)) =
        HeribanTwoLights.localRule (HeribanTwoLights.actualView adv (fun j => (cfg j).1) i) :=
      congrArg HeribanTwoLights.localRule (toNone_actual adv _ i)
    rw [← HeribanTwoLights.native_rule adv (fun j => (cfg j).1) i, stopPoint,
      dif_pos le_rfl, ← hc]
    rfl
  · simp only [Common.step, hi, ↓reduceIte, HeribanTwoLights.step]

/-- Every fair SSYNC execution of the program gathers. -/
theorem native_gathersS
    (e : Execution (PlaneAlgo.system axes_lights_ssync_selfstab planeAlgorithmS)
      (PlaneAlgo.algorithm axes_lights_ssync_selfstab planeAlgorithmS)) (hfair : e.sched.Fair) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  apply HeribanTwoLights.rendezvous_gathers hfair one_pos (fun t i => (e.conf t i).1)
    (fun _ _ => 1)
  intro t
  rw [e.step_eq t]
  exact native_stepS _ _ _

/-- The fixed-team algorithm of team two. -/
noncomputable def algorithmS : MS.Algo :=
  ⟨2, PlaneProgram.ofAlgo planeAlgorithmS, (Compose.Parts.admissible_ofAlgo _ _
      planeAlgorithmS_admissible.1 planeAlgorithmS_admissible.2.1 planeAlgorithmS_admissible.2.2)⟩

/-- **The two-colour program solves every instance of team two** of the model (fair SSYNC
runs, rigid moves, every frame of the frames axis `none`). -/
theorem algorithmS_solves (w : MS.World) (hw : w.1.1 = 2) : MS.Solves algorithmS w := by
  refine ⟨hw.symm, ?_⟩
  intro h e _he0 hs _hf hfl
  have hnf : NoFaults e := (Parts.none_holdsRun parts_lights_ssync_selfstab e rfl).1 hfl
  exact native_gathersS (e.toExecution hnf) hs.2

/-- **Row 83, sub-family team two**: a uniform two-colour program (the uniformization of
`algorithmS`) meets the goal on every instance of team two. -/
theorem proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2_program_lights :
    ClaimT model_lights_ssync_selfstab_program_lights (Bound.exact 2) (Bound.atMost (fun _ => 2))
      .finite .finite :=
  composeT_claim_exact_of_solver _ _ algorithmS 2 (le_of_eq rfl) ⟨⟨⟨2, inst2⟩, wf2⟩, rfl⟩
    (fun w hw => algorithmS_solves w hw.symm)

/-- **Row 85, sub-family team two**: exactly two colours on the instances of team two. -/
theorem proof_optimal_colours_lights_ssync_selfstab_team2_program_lights :
    ColourComplexityIsT model_lights_ssync_selfstab_program_lights 2 (Bound.exact 2) :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 1)
    proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2_program_lights lower_team2_program_lights

/-- **Non-vacuity of row 84**: a uniform two-colour program meets the goal on every instance of
team two of the same model, and a uniform one-colour program covers the start of two distinct
robots `w2`. -/
theorem nonvacuousT_program_lights :
    ClaimT model_lights_ssync_selfstab_program_lights (Bound.exact 2) (Bound.atMost (fun _ => 2))
      .finite .finite ∧
    ∃ (u : model_lights_ssync_selfstab_program_lights.Algo) (w : model_lights_ssync_selfstab_program_lights.World),
      Covers model_lights_ssync_selfstab_program_lights .finite 0 u w ∧
        model_lights_ssync_selfstab_program_lights.coloursAt u w = 1 ∧ Function.Injective w.1.2.start := by
  refine ⟨proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2_program_lights, ?_⟩
  let a : MS.Algo := ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo _ 2),
    parts_lights_ssync_selfstab.admitsIdle axes_lights_ssync_selfstab goal_lights_ssync_selfstab rfl
      2 (show 2 ≤ 2 from le_rfl)⟩
  obtain ⟨u, hu, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ a w2 rfl
  exact ⟨u, w2, hu, hcu, inst2_injective⟩

/-! ## The generated rows, over the model with arbitrary initial colours (6 Nov 2026)

The variant is self-stabilizing ([Bonnet2026Deterministic]: "any initial positions and
colours"), so `model_lights_ssync_selfstab` is the arbitrary-light composed model (fix queue
item 9).  Heriban's Algorithm 1 through the strong view gathers from every configuration
(`native_gathersS` reads no initial colour), and the one-colour impossibility of the model with
program-chosen colours holds here (its instances are instances of this one). -/

/-- The uniformization of `algorithmS`. -/
noncomputable def algorithmSU : model_lights_ssync_selfstab.Algo :=
  ⟨PlaneUniformProgram.ofProgram algorithmS.2.1, Parts.uniform_admissible
      parts_lights_ssync_selfstab
    axes_lights_ssync_selfstab goal_lights_ssync_selfstab rfl _⟩

/-- **The two-colour program solves every instance of team two**, from every start and every
pair of colours. -/
theorem algorithmSU_solves (w : model_lights_ssync_selfstab.World) (hw : w.1.base.1 = 2) :
    model_lights_ssync_selfstab.Solves algorithmSU w :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.solves_of_runs axes_lights_ssync_selfstab
    goal_lights_ssync_selfstab parts_lights_ssync_selfstab algorithmS.2.1 _
    (fun _ e hs _ hfl => native_gathersS (e.toExecution
      ((Parts.none_holdsRun parts_lights_ssync_selfstab e rfl).1 hfl)) hs.2) w hw
    (by intro h; cases h.1)

/-- **Row 83, sub-family team two**: a uniform two-colour program meets the goal on every
instance of team two, from arbitrary initial colours. -/
theorem proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2 :
    ClaimT model_lights_ssync_selfstab (Bound.exact 2) (Bound.atMost (fun _ => 2))
      .finite .finite :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.claimT_exact_of_solves _ _ _ algorithmSU 2 2
    (MobilityMatters.Assemble.PlaneArbitraryLights.Compose.liftWorld parts_lights_ssync_selfstab rfl
      algorithmSU.1 w2) rfl
    (fun _ => le_of_eq rfl) algorithmSU_solves

/-- **Row 84, `obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0`, discharged** over the
generated model: no uniform one-colour program solves every admitted instance. -/
theorem obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_discharged :
    Claims.gathering.obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0
      model_lights_ssync_selfstab model_lights_ssync_selfstab_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.questionOnT_of_old _ _ _ rfl 1
    obligation_lb_Suzuki1999Formation_lights_ssync_selfstab_0_discharged_program_lights

/-- The same impossibility on the sub-family team two. -/
theorem lower_team2 :
    QuestionOnT model_lights_ssync_selfstab (fun _ => True) (Bound.exact 2)
      (Bound.atMost (fun _ => 1)) .finite .finite :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.questionOnT_exact_of_old _ _ _ rfl 2 1
    lower_team2_program_lights

/-- **Row 85, sub-family team two**: exactly two colours on the instances of team two. -/
theorem proof_optimal_colours_lights_ssync_selfstab_team2 :
    ColourComplexityIsT model_lights_ssync_selfstab 2 (Bound.exact 2) :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 1)
    proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2 lower_team2

/-- **Non-vacuity of row 84**, in the generated model. -/
theorem nonvacuousT :
    ClaimT model_lights_ssync_selfstab (Bound.exact 2) (Bound.atMost (fun _ => 2))
      .finite .finite ∧
    ∃ (u : model_lights_ssync_selfstab.Algo) (w : model_lights_ssync_selfstab.World),
      Covers model_lights_ssync_selfstab .finite 0 u w ∧
        model_lights_ssync_selfstab.coloursAt u w = 1 ∧ Function.Injective w.1.base.2.start := by
  refine ⟨proof_Bonnet2026Deterministic_lights_ssync_selfstab_0_team2, ?_⟩
  obtain ⟨-, u, w, -, hc, hinj⟩ := nonvacuousT_program_lights
  obtain ⟨hcov, hcol⟩ := MobilityMatters.Assemble.PlaneArbitraryLights.Compose.covers_lift
    axes_lights_ssync_selfstab goal_lights_ssync_selfstab parts_lights_ssync_selfstab rfl u w
  exact ⟨u, MobilityMatters.Assemble.PlaneArbitraryLights.Compose.liftWorld
    parts_lights_ssync_selfstab rfl u.1 w, hcov, hcol.trans hc, hinj⟩

end MobilityMatters.Survey.Gathering.SelfStabTeamTwo
