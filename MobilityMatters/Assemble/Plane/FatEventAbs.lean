module

public import MobilityMatters.Assemble.Plane.OpaqueEventAbs
public import MobilityMatters.Assemble.Plane.Fat
public import MobilityMatters.Survey.PatternFormation.Models.FatLights
public import MobilityMatters.Formalization.Bound.PatternFormation.FatLights

@[expose] public section

/-!
# An ASYNC event abstraction for fat luminous robots (Bose boundary sight), with a bridge to the
row of [Bose2020Fat] Thm 1

Subtask of hub task 935.  The fat analogue of `Assemble/Plane/OpaqueEventAbs` (#1990) for the
generated model `model_fat_lights` (ASYNC, non-rigid moves `δ = 1`, one axis, known unit, lights,
unit discs, boundary-point sight `SeesFatBoundary`, unlimited visibility, contact rule
`touchAllowed`).  The abstraction `GS`, `gstep`, `IsRun` of `OpaqueEventAbs` is generic in the
sight and the movement and is reused; this file instantiates it with the engine's fat sight
`fatSight` and the movement `.nonRigid 1`.

* `ruleOfF`: the abstract rule of an algorithm of the variant (colour, local destination).
* `FatFormsOn Pw u`: on every admitted instance of the class `Pw` (as many pattern points as
  robots, injective start, nodup pattern, at least three robots, non-overlapping start
  `FatConfig`), every fair abstract
  run of the program with one-axis frames of scale `1` (known unit) from the idle start keeps the
  discs apart at every event (`GoalFat`, which includes stopping at the pattern) and is swept
  collision free (`CollisionFreeRun .touchAllowed`).
* `row_of_fat_forms`: a uniform program with at most 10 colours with `FatFormsOn` on the class
  `¬ MirrorPairedStart` proves `obligation_Bose2020Fat_fat_lights_0_at_model`.
* `fat_row_inhabited`: the class witness of the row (#706 rule).
-/

namespace MobilityMatters.Assemble.Plane.FatEventAbs

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.OpaqueEventAbs
open MobilityMatters.Formalization MobilityMatters.Survey.PatternFormation.Models

noncomputable section

/-- The sight of the variant as the engine reads it (`PlaneAxes.sight` of `axes_fat_lights`:
boundary-point sight of unit discs, `SeesFatBoundary`). -/
def fatSight (n : ℕ) : Config n → Fin n → Fin n → Prop :=
  fun c i j => axes_fat_lights.sight c i j

/-- **The abstract rule of an algorithm of the variant**: its colour and its local destination. -/
def ruleOfF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) :
    LightView .none (Fin alg.c) k → Fin alg.c × P :=
  fun v => ((alg.compute v).2.1, (alg.compute v).2.2)

/-- **The abstract hypothesis** for the fat variant: on every instance of the class `Pw` that the
variant admits, every fair abstract run of the program (fat boundary sight, non-rigid moves with
`δ = 1`, unlimited visibility, one-axis frames of unit scale) from the idle start keeps the discs
apart and forms the pattern and stops (`GoalFat`), and every step is swept collision free with
touching allowed. -/
def FatFormsOn (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_fat_lights) : Prop :=
  ∀ w : PlaneWorld, Pw w → w.2.pattern.card = w.1 → Function.Injective w.2.start →
    w.2.pattern.Nodup → 3 ≤ w.1 → FatConfig w.2.start →
    ∀ (g : ℕ → GS w.1 (Fin u.c)) (fr : ℕ → Fin w.1 → MobilityMatters.Plane.Frame)
      (tr : ℕ → Fin w.1 → ℝ) (ev : ℕ → Ev w.1 P),
      IsRun .unlimited (fatSight w.1) (.nonRigid 1) (ruleOfF ((u.run w.1).at w.2.pattern))
        g fr tr ev →
      (∀ t i, (fr t i).R 0 1 = 0 ∧ (fr t i).R 1 1 = 1 ∧ (fr t i).scale = 1) →
      g 0 = ⟨w.2.start, fun _ => u.initLight, fun _ => .idle⟩ →
      Survey.PatternFormation.GoalFat (fun t => (g t).pos) w.2.pattern ∧
        CollisionFreeRun .touchAllowed (fun t => (g t).pos)

/-! ## The engine bridge for `model_fat_lights` -/

/-- The system of an algorithm of the variant. -/
abbrev SysF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) :=
  PlaneAlgo.system axes_fat_lights alg
/-- The engine's algorithm. -/
abbrev EngF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) :=
  PlaneAlgo.algorithm axes_fat_lights alg
/-- The engine's paths. -/
abbrev PthF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) :=
  MobilityMatters.Assemble.PlaneEvents.planePaths axes_fat_lights alg
/-- The engine's event states. -/
abbrev StF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) :=
  EState (SysF alg) (planeState axes_fat_lights.memory)

/-- The global phase of a phase of the event model. -/
def absPhF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) (j : Fin k) :
    Phase (SysF alg) → GPh k (Fin alg.c)
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).frames j)
      ((show PlaneAdv k from a).travel j) (fun l => ((cf l).1, (cf l).2))
  | .moving y => .moving y

/-- The global state of a state of the event model (the internal state is dropped). -/
def absSF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) (s : StF alg) : GS k (Fin alg.c) :=
  ⟨fun j => (s.conf j).1.1, fun j => (s.conf j).1.2, fun j => absPhF alg j (s.phase j)⟩

/-- Pointwise form of `Function.update` on a configuration of the fat variant: for a configuration `c` of the system of `alg`, a robot `i` and a new entry `v` (position, colour and internal state), the updated configuration at `j` is `v` if `j = i` and `c j` otherwise. It is `Function.update_apply` specialised to configurations, used to unfold single-robot updates in `abs_runF`. -/
theorem conf_updF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k)
    (c : Configuration (SysF alg) (planeState axes_fat_lights.memory)) (i j : Fin k)
    (v : ((SysF alg).Pos × (SysF alg).Light) × planeState axes_fat_lights.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

/-- **The event model of the fat variant is simulated by the abstraction** with the fat sight and
non-rigid moves `δ = 1`. -/
theorem abs_runF {k : ℕ} (alg : PlaneAlgo axes_fat_lights k) (s : StF alg)
    (adv : (SysF alg).Adv) (ev : Ev k P) :
    absSF alg (s.run (EngF alg) (PthF alg) adv ev) =
      gstep .unlimited (fatSight k) (.nonRigid 1) (ruleOfF alg) (absSF alg s)
        (show PlaneAdv k from adv).frames (show PlaneAdv k from adv).travel ev := by
  have hph' : ∀ j, (absSF alg s).ph j = absPhF alg j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      simp only [EState.run, gstep, hph, hph', absPhF]
      refine GS.ext' rfl rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h
        simp only [absSF, Function.update_self]
        rfl
      · simp [absSF, Function.update_of_ne h]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhF]
    | moving y => simp only [EState.run, gstep, hph, hph', absPhF]
  · cases hph : s.phase i with
    | looked a cf =>
      simp only [EState.run, gstep, hph, hph', absPhF]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absSF]
        rw [conf_updF]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absSF]
        rw [conf_updF]
        by_cases h : j = i
        · subst h
          simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => Fin alg.c) j _
            (fun j => (s.conf j).1.2)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => Fin alg.c) h _
            (fun j => (s.conf j).1.2)).symm
      · show absPhF alg j (Function.update s.phase i _ j) = Function.update (absSF alg s).ph i _ j
        by_cases h : j = i
        · subst h
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhF]
    | moving y => simp only [EState.run, gstep, hph, hph', absPhF]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPhF]
      split_ifs with h1 h2 h2
      · refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) rfl
        · simp only [absSF]
          rw [conf_updF]
          by_cases h : j = i
          · subst h; simp only [↓reduceIte]
            exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
          · simp only [h, ↓reduceIte]
            exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
        · simp only [absSF]
          rw [conf_updF]
          split_ifs with h
          · subst h; rfl
          · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhF]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhF]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPhF]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absSF]
        rw [conf_updF]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absSF]
        rw [conf_updF]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absSF, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhF]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhF]

/-- **Every admitted event run** of the program on an instance of the class keeps the discs apart,
forms the pattern and stops, and is swept collision free. -/
theorem event_solvesF (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_fat_lights)
    (hF : FatFormsOn Pw u) (w : PlaneWorld) (hP : Pw w)
    (r : PlaneEventRun axes_fat_lights ((u.run w.1).at w.2.pattern)) (d : PlaneEventCrash r)
    (hcard : w.2.pattern.card = w.1) (hinj : Function.Injective w.2.start)
    (hnd : w.2.pattern.Nodup) (h3 : 3 ≤ w.1) (hfat : FatConfig w.2.start)
    (hadm : parts_fat_lights.eventAdmitted axes_fat_lights
      (PlaneInstance.initialConf axes_fat_lights ((u.run w.1).at w.2.pattern) rfl w.2) r d) :
    Survey.PatternFormation.GoalFat r.posAt w.2.pattern ∧
      CollisionFreeRun .touchAllowed r.posAt := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfr' : ∀ m i, ((show PlaneAdv w.1 from r.adv m).frames i).R 0 1 = 0 ∧
      ((show PlaneAdv w.1 from r.adv m).frames i).R 1 1 = 1 ∧
      ((show PlaneAdv w.1 from r.adv m).frames i).scale = 1 := fun m i =>
    ⟨(mem_oneAxisFrames_similarity.1 (hfr.1 m i)).1,
      (mem_oneAxisFrames_similarity.1 (hfr.1 m i)).2, hfr.2 m i⟩
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let alg := (u.run w.1).at w.2.pattern
  let g : ℕ → GS w.1 (Fin u.c) := fun t => absSF alg (r.state t)
  have hIR : IsRun .unlimited (fatSight w.1) (.nonRigid 1) (ruleOfF alg) g
      (fun t => (show PlaneAdv w.1 from r.adv t).frames)
      (fun t => (show PlaneAdv w.1 from r.adv t).travel) r.ev := by
    refine ⟨fun t => abs_runF alg (r.state t) (r.adv t) (r.ev t), ?_⟩
    intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show absPhF alg i ((r.state t).phase i) = _
    rw [hy]; rfl
  have hg0 : g 0 = ⟨w.2.start, fun _ => u.initLight, fun _ => .idle⟩ := by
    show absSF alg ⟨r.c₀, fun _ => .idle⟩ = _
    rw [h0]; rfl
  exact hF w hP hcard hinj hnd h3 hfat g _ _ _ hIR hfr' hg0

/-- The readings of the variant (with its contact rule). -/
abbrev RdF := parts_fat_lights.readings axes_fat_lights goal_fat_lights (some .touchAllowed)

/-- **The engine bridge**: a uniform program with at most 10 colours with `FatFormsOn` on an
inhabited class proves `ClaimTOn model_fat_lights` on that class, for teams of at least three. -/
theorem claimTOn_of_fat_forms (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_fat_lights)
    (hc : u.c ≤ 10) (hinh : ∃ w : model_fat_lights.World, Pw w.1)
    (hF : FatFormsOn Pw u) :
    ClaimTOn model_fat_lights (fun w => Pw w.1) (Bound.atLeast fun _ => 3)
      (Bound.atMost fun _ => 10) Bound.finite Bound.finite := by
  let uu : Compose.UniformAlgo RdF goal_fat_lights :=
    ⟨u, parts_fat_lights.uniform_admissible axes_fat_lights goal_fat_lights rfl u⟩
  have hrun : ∀ w : model_fat_lights.World,
      Compose.uniformRun axes_fat_lights goal_fat_lights RdF
        (parts_fat_lights.admitsIdle axes_fat_lights goal_fat_lights rfl) uu () w.1.1 =
      ⟨w.1.1, u.run w.1.1, uu.2 _ w.2.1⟩ := by
    intro w
    have hkT : TeamOk goal_fat_lights.team w.1.1 := w.2.1
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  obtain ⟨w₀, hw₀⟩ := hinh
  have h3 : ∀ w : model_fat_lights.World, 3 ≤ w.1.1 := fun w => w.2.1
  refine ⟨uu, 0, ⟨⟨w₀, ⟨?_, ?_⟩, hw₀⟩, ?_, trivial, trivial, ?_⟩⟩
  · show (Compose.uniformRun axes_fat_lights goal_fat_lights RdF
        (parts_fat_lights.admitsIdle axes_fat_lights goal_fat_lights rfl) uu () w₀.1.1).1 = w₀.1.1
    rw [hrun w₀]
  · exact h3 w₀
  · intro w _
    show (Compose.modelOf axes_fat_lights goal_fat_lights RdF).colours
      (Compose.uniformRun axes_fat_lights goal_fat_lights RdF
        (parts_fat_lights.admitsIdle axes_fat_lights goal_fat_lights rfl) uu () w.1.1) ≤ 10
    rw [hrun w]
    exact hc
  · rintro w ⟨-, hP⟩
    show (Compose.modelOf axes_fat_lights goal_fat_lights RdF).Solves
      (Compose.uniformRun axes_fat_lights goal_fat_lights RdF
        (parts_fat_lights.admitsIdle axes_fat_lights goal_fat_lights rfl) uu () w.1.1) w
    rw [hrun w]
    show _ = _ ∧ (if RdF.events then _ else _)
    refine ⟨rfl, ?_⟩
    have hev : RdF.events :=
      (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧
        axes_fat_lights.atomicAsync = false)
    simp only [hev, ↓reduceIte]
    intro hw r d hadm
    obtain ⟨hcard, hinj, hset⟩ :
        w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
          (goal_fat_lights.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
    exact event_solvesF Pw u hF w.1 hP r d hcard hinj (hset rfl) (h3 w) w.2.2.1 hadm

/-- Three fat robots spread out (three units apart), with their own positions as the pattern: an
instance of the variant. -/
def threeFat : model_fat_lights.World :=
  ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
      refine ⟨by simp [TeamOk, goal_fat_lights, Problems.GatherThreePlus],
        Compose.fat_spreadConfig, ?_⟩
      refine ⟨?_, Compose.spreadConfig_injective, fun _ => ?_⟩
      · simp [strongSnapshot]
      · exact Multiset.Nodup.map Compose.spreadConfig_injective Finset.univ.nodup⟩

/-- **The row of [Bose2020Fat] Thm 1 (sufficiency) from the abstract hypothesis**. -/
theorem row_of_fat_forms (u : PlaneUniformProgram axes_fat_lights) (hc : u.c ≤ 10)
    (hF : FatFormsOn (fun w => ¬ Symmetry.MirrorPairedStart w.2) u) :
    Claims.pattern_formation.obligation_Bose2020Fat_fat_lights_0_at_model :=
  claimTOn_of_fat_forms (fun w => ¬ Symmetry.MirrorPairedStart w.2) u hc
    ⟨threeFat, not_mirror_three _⟩ hF

/-- **The class of the row is inhabited** by an admitted instance (#706 rule). -/
theorem fat_row_inhabited :
    Claims.pattern_formation.obligation_Bose2020Fat_fat_lights_0_at_model_inhabited := by
  let uu : Compose.UniformAlgo RdF goal_fat_lights :=
    ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_fat_lights 3)), parts_fat_lights.uniform_admissible
      axes_fat_lights goal_fat_lights rfl _⟩
  refine ⟨uu, threeFat, ?_, not_mirror_three _⟩
  show (Compose.uniformRun axes_fat_lights goal_fat_lights RdF
      (parts_fat_lights.admitsIdle axes_fat_lights goal_fat_lights rfl) uu () 3).1 = 3
  have hk : TeamOk goal_fat_lights.team 3 := by
    simp [TeamOk, goal_fat_lights, Problems.GatherThreePlus]
  simp only [Compose.uniformRun, hk, ↓reduceDIte]

end

end MobilityMatters.Assemble.Plane.FatEventAbs
