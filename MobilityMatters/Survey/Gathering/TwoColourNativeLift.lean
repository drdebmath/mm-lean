module

public import MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
public import MobilityMatters.Survey.Gathering.TwoColourNativeSingleton
public import MobilityMatters.Survey.Gathering.SignedFrames
public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# Lifting analytical executions of the two-colour program to the native engine

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and its model (SSYNC, fair,
non-rigid with minimum move `δ`, two full lights, local-unaware; PDF pp. 6--9).

The analytical transcription of one round of Algorithm 1 is `globalStep`
(`Variants/Gathering/TwoColourProgram.lean`): every active robot reads its
local-unaware snapshot in global coordinates, applies the rule table, and the
adversary stops it on its path at the fraction `τ i` (at least `δ`).  This file
shows that every analytical execution of `globalStep 1` is an execution of the
native plane engine of the survey's model `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)`: the adversary
gives every robot the identity frame `idFrame` (origin `0`, unit scale, rotation
`1`, so it has determinant `1` and obeys the common-chirality axis) and the
travel fractions `τ`.  The private state of the native program is the constant
`fun _ => false` in every round, because `planeAlgorithm` returns it from every
*Compute*.

Consequently, a fair SSYNC analytical execution from an all-A start that never
gathers is a legal run of the model from the instance of its start, and the
program `planeAlgorithm n` does not solve that instance (`not_solves`).  The
concrete three-robot execution that exhibits such a run is a separate module;
this file is generic in the execution.

| Source item | Lean declaration | Status |
|---|---|---|
| global frame as an admitted local frame (chirality, PDF p. 7) | `idFrame`, `idFrame_chirality` | PROVED |
| one native round equals one analytical round (Algorithm 1 under `.nonRigid 1`) | `step_liftConf` | PROVED |
| analytical execution is a native execution with identity frames | `liftExec`, `lift` | PROVED |
| instances of `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` are well formed for every start | `wellFormed` | PROVED |
| a non-gathering fair SSYNC analytical execution refutes `Solves` | `not_solves` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.TwoColourNativeLift

open Classical
open MobilityMatters
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering
open MobilityMatters.Survey.Gathering.Bridge
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
open MobilityMatters.Variants.Gathering.TwoColourProgram

variable {n : ℕ}

/-! ## The identity frame -/

/-- The global frame itself, offered to a robot as its local frame: origin `0`,
unit scale, rotation the identity matrix.  Its determinant is `1`, so the
common-chirality axis admits it (`idFrame_chirality`). -/
noncomputable def idFrame : Frame := sframe 1 (by norm_num) 0

/-- The identity frame reads every global point as itself. -/
@[simp] theorem idFrame_toLocal (x : P) : idFrame.toLocal x = x := by
  rw [idFrame, sframe_toLocal]
  simp

/-- The identity frame writes every local point back as itself. -/
@[simp] theorem idFrame_toGlobal (u : P) : idFrame.toGlobal u = u := by
  rw [idFrame, sframe_toGlobal]
  simp

/-- The identity frame belongs to the group of frames of common chirality. -/
theorem idFrame_chirality :
    idFrame.similarity ∈ Assumptions.Model.Frames.Chirality.meaning.group.frames :=
  sframe_chirality 1 (by norm_num) 0

/-- In the identity frame the local configuration is the global one. -/
@[simp] theorem localConfig_idFrame (cfg : Variants.Gathering.TwoColourProgram.Config n) :
    localConfig idFrame cfg = cfg := by
  funext j
  simp [localConfig]

/-! ## The adversary and the configurations of the lift -/

/-- The adversary of one round: the identity frame for every robot, and the
travel fractions `τ` of the analytical execution. -/
noncomputable def idAdv (τ : Fin n → ℝ) : PlaneAdv n := ⟨fun _ => idFrame, τ⟩

@[simp] theorem idAdv_frames (τ : Fin n → ℝ) (i : Fin n) : (idAdv τ).frames i = idFrame := rfl

@[simp] theorem idAdv_travel (τ : Fin n → ℝ) (i : Fin n) : (idAdv τ).travel i = τ i := rfl

/-- The engine configuration carrying an analytical configuration: the positions
and lights of `cfg`, and the constant private state the program never changes. -/
def liftConf (cfg : Variants.Gathering.TwoColourProgram.Config n) :
    Configuration (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
      (planeState axes_lights_ssync.memory) :=
  fun i => (cfg i, fun _ => false)

@[simp] theorem liftConf_fst (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    (liftConf cfg i).1 = cfg i := rfl

/-- The private state that `planeAlgorithm` returns from every *Compute*. -/
theorem compute_state_eq (v : LightView2 n) :
    ((planeAlgorithm n).compute v).1 = fun _ => false := rfl

/-- One round of the native engine on identity frames and travel `τ` is one
round of the analytical rule `globalStep 1` (Algorithm 1 under `.nonRigid 1`). -/
theorem step_liftConf (active : Set (Fin n)) (τ : Fin n → ℝ)
    (cfg : Variants.Gathering.TwoColourProgram.Config n) :
    Common.step (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
        (PlaneAlgo.algorithm axes_lights_ssync (planeAlgorithm n)) active (idAdv τ)
        (liftConf cfg) =
      liftConf (globalStep 1 active τ cfg) := by
  funext i
  by_cases hi : i ∈ active
  · have hpos := native_step_eq active (idAdv τ) (liftConf cfg) i
    simp only [hi, ↓reduceIte] at hpos
    have hstate : (Common.step (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
        (PlaneAlgo.algorithm axes_lights_ssync (planeAlgorithm n)) active (idAdv τ)
        (liftConf cfg) i).2 = fun _ => false := by
      simp only [Common.step, hi, ↓reduceIte]
      rfl
    refine Prod.ext ?_ hstate
    rw [hpos]
    simp only [liftConf, globalStep, hi, ↓reduceIte, fullLightRule_actual, idAdv_frames,
      idAdv_travel, localConfig_idFrame, idFrame_toGlobal]
    rfl
  · simp only [Common.step, hi, ↓reduceIte, liftConf, globalStep]

/-- The native execution with identity frames and the travel choices `τ` that
carries an analytical execution of `globalStep 1`. -/
noncomputable def liftExec (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t)) :
    Execution ((planeAlgorithm n).system axes_lights_ssync)
      ((planeAlgorithm n).algorithm axes_lights_ssync) where
  conf := fun t => liftConf (cfg t)
  sched := σ
  adv := fun t => idAdv (τ t)
  step_eq := fun t => by rw [step_liftConf, hstep]

@[simp] theorem liftExec_conf (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t)) (t : ℕ) (i : Fin n) :
    (liftExec cfg σ τ hstep).conf t i = (cfg t i, fun _ => false) := rfl

@[simp] theorem liftExec_sched (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t)) :
    (liftExec cfg σ τ hstep).sched = σ := rfl

/-- Every round of the lifted execution uses frames of common chirality. -/
theorem liftExec_chirality (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t)) :
    axes_lights_ssync.unit.withUnit
      (Common.FramesAllowed Common.Plane.Similarity Assumptions.Model.Frames.Chirality.meaning.group
        .selfInconsistent n
        (fun t i => Frame.similarity (((liftExec cfg σ τ hstep).toRun.adv t).frames i)))
      (fun t i => (((liftExec cfg σ τ hstep).toRun.adv t).frames i).scale) := by
  intro t i
  exact idFrame_chirality

/-- The native engine run on identity frames with the travel choices `τ`
reproduces `globalStep 1`: every analytical execution of the two-colour program
is the position-and-light projection of an execution of the native engine under
the same schedule, with frames of common chirality. -/
theorem lift (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t)) :
    ∃ e : Execution ((planeAlgorithm n).system axes_lights_ssync)
        ((planeAlgorithm n).algorithm axes_lights_ssync),
      (∀ t i, (e.conf t i).1 = cfg t i) ∧ e.sched = σ ∧
      axes_lights_ssync.unit.withUnit
        (Common.FramesAllowed Common.Plane.Similarity
            Assumptions.Model.Frames.Chirality.meaning.group
          .selfInconsistent n (fun t i => Frame.similarity ((e.toRun.adv t).frames i)))
        (fun t i => ((e.toRun.adv t).frames i).scale) :=
  ⟨liftExec cfg σ τ hstep, fun _ _ => rfl, rfl, liftExec_chirality cfg σ τ hstep⟩

/-! ## The survey's model -/

/-- Every start of at least three point robots is a well-formed instance of the
model `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)`: the team is three-plus, the body axis is `point`
(no condition), and the gathering family ignores the pattern. -/
theorem wellFormed (hn : 3 ≤ n) (start : Fin n → P) :
    (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync).wellFormed ⟨n, ⟨start, 0⟩⟩ :=
  ⟨hn, trivial, trivial⟩

/-- The lifted execution starts at the initial configuration of the instance of
the start, provided every robot starts with the light `A`. -/
theorem liftExec_initial (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t))
    (hA : ∀ i, (cfg 0 i).2 = A) :
    (liftExec cfg σ τ hstep).conf 0 =
      PlaneInstance.initialConf axes_lights_ssync (planeAlgorithm n) rfl
        ⟨fun i => (cfg 0 i).1, 0⟩ := by
  funext i
  exact Prod.ext (Prod.ext rfl (hA i)) rfl

/-- A fair SSYNC analytical execution of the two-colour program from an all-A
start that never gathers shows that the program does not solve that instance of
the survey's model `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` (full lights, SSYNC, common chirality,
non-rigid moves with `δ = 1`, team three-plus). -/
theorem not_solves (hn : 3 ≤ n)
    (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (σ : RoundSchedule (Fin n)) (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t))
    (hss : IsSSync σ) (hA : ∀ i, (cfg 0 i).2 = A)
    (hbad : ¬ Gathers (fun t i => (cfg t i).1))
    (hwf : (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync).wellFormed
      ⟨n, ⟨fun i => (cfg 0 i).1, 0⟩⟩) :
    ¬ (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves ⟨n, PlaneProgram.ofAlgo (planeAlgorithm n),
      Compose.Parts.admissible_ofAlgo _ _ (planeAlgorithm_admissible n hn).1
        (planeAlgorithm_admissible n hn).2.1 (planeAlgorithm_admissible n hn).2.2⟩
      ⟨⟨n, ⟨fun i => (cfg 0 i).1, 0⟩⟩, hwf⟩ := by
  rintro ⟨-, hs⟩
  let e := liftExec cfg σ τ hstep
  have hres := hs rfl e.toRun (liftExec_initial cfg σ τ hstep hA)
    (show IsSSync e.sched from hss) (liftExec_chirality cfg σ τ hstep)
    ((Compose.Parts.none_holdsRun parts_lights_ssync e.toRun rfl).2 e.noFaults)
  exact hbad ((Compose.Parts.gathering_goalRun_none parts_lights_ssync (g := goal_lights_ssync)
    e.toRun _ rfl rfl).1 hres)

end MobilityMatters.Survey.Gathering.TwoColourNativeLift
