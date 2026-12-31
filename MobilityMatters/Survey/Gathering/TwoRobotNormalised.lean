module

public import MobilityMatters.Survey.Gathering.TwoFcomSolves
public import MobilityMatters.Survey.Gathering.TwoRobotColourGame
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.Models.TwoFcom
public import MobilityMatters.Survey.Gathering.Models.TwoFcomRigid
public import MobilityMatters.Survey.Gathering.Models.TwoFcomSsync
public import MobilityMatters.Survey.Gathering.Models.TwoFsta
public import MobilityMatters.Survey.Gathering.Models.TwoFstaAsync
public import MobilityMatters.Survey.Gathering.Models.TwoFstaRigid
public import MobilityMatters.Survey.Gathering.Models.TwoLights
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLights

@[expose] public section

/-!
# Two robots under normalised frames: the colour game runs in the generated engine

The generated two-robot models of the family `gathering` (`two-fcom-ssync`, `two-fcom`,
`two-fcom-rigid`, `two-fsta`, `two-fsta-rigid`, `two-fsta-async`, `two-lights`) all have the
frames axis `none`: the adversary chooses, in every round, any similarity as the frame of each
robot (`PlaneAdv`, the self-inconsistent frames of [Izumi2012TwoRobots]).  It may therefore
give a robot at `p`, which sees the other robot at `q ≠ p`, the frame `normFrame p q` in which
the robot is at the origin and the other robot at `e₁ = (1, 0)`.  Under these frames the view of
a robot is a function of the colours only (`view_fcom`, `view_fsta`, `view_lights`), and its
destination counts only through its class in `TwoRobotColourGame` (the other robot's point,
its own point, or another point).  With moves that reach their destination (`travel = 1`,
legal for rigid and non-rigid movement alike), a winning schedule of the colour game is an
execution of the engine in which the robots never meet (`not_solves_of_wins`), under SSYNC
and, through `Execution.isFairTrace`, under ASYNC.

What this gives over the generated models (the tracker is `verify/survey/gathering.md`):

* `fcom_two_colours_fail`: no FCOM program with at most two colours solves the two-robot
  variants (SSYNC or ASYNC, rigid or not) -- Theorem 1 of [Otaka2026TwoState], here in the
  generated models, by the finite game `TwoRobotColourGame.wins_fcom_two`.  With the three-colour
  Algorithm 3 of [Flocchini2016Constant] (`TwoFcomSolves.algorithm_solves`) it gives the exact
  colour complexity of `two-fcom-ssync`;
* `own_colour_fails`: no FSTA program, with **any** number of colours, solves the two-robot
  FSTA variants, and no one-colour LUMI program solves `two-lights`.  For FSTA this is a
  property of the generated frames axis (a robot cannot compare distances from one round to the
  next), not the survey's claim: the FSTA algorithms of [Flocchini2016Constant] and
  [Masuzawa2026Disorientation] use a common or a fixed own unit of distance.  So the FSTA
  upper-bound rows cannot be discharged in the generated models, and the FSTA lower-bound rows
  hold for a reason that has nothing to do with colours (they are booked `VACUOUS`).

**11 Nov 2026 (`proof/plane-unit-distance-fix.md`).**  The assembler now has a **unit of
distance** (`PlaneUnit`), and the generator routes it from the sources: `two-fcom` and
`two-fsta` read `known` (δ known), `two-fcom-rigid`, `two-fsta-rigid` and `two-fsta-async` read
`fixed` (each robot keeps its own unit).  The normalised frame rescales at every *Look*, so the
statements of this file hold for the variable-disorientation reading (`axes2`, the generated
models of `two-fcom-ssync` and `two-lights`) only; the rows of the five re-routed variants are no
longer discharged here (section *The rows of `two-fcom`, …*).
-/

namespace MobilityMatters.Survey.Gathering.TwoRobotNormalised

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotColourGame
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering memoryOf
  memoryOf_access)

/-! ## The axes of the two-robot variants -/

/-- The axes shared by the two-robot variants: point robots, no common frame, no multiplicity
detection, unlimited visibility, no faults; the memory, the movement and the scheduler vary. -/
def axes2 (mem : PlaneMemory) (mv : PlaneMovement) (sch : PlaneScheduler) : PlaneAxes where
  body := .point
  scheduler := sch
  memory := mem
  frames := .none
  movement := mv
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

theorem axes_two_fcom_ssync_eq : axes_two_fcom_ssync = axes2 .fcom (.nonRigid 1) .ssync := rfl
theorem axes_two_fcom_eq : axes_two_fcom =
    { axes2 .fcom (.nonRigid 1) .async with unit := .known, terminate := true } := rfl
theorem axes_two_fcom_rigid_eq : axes_two_fcom_rigid =
    { axes2 .fcom .rigid .async with unit := .fixed, keepLight := true } := rfl
theorem axes_two_fsta_eq : axes_two_fsta = { axes2 .fsta (.nonRigid 1) .ssync with unit := .known } := rfl
theorem axes_two_fsta_rigid_eq : axes_two_fsta_rigid = { axes2 .fsta .rigid .ssync with unit := .fixed } := rfl
theorem axes_two_fsta_async_eq : axes_two_fsta_async = { axes2 .fsta (.nonRigid 1) .async with unit := .fixed } := rfl
theorem axes_two_lights_eq : axes_two_lights = axes2 .lights (.nonRigid 1) .async := rfl

/-! ## The normalised frame -/

/-- The point `(1, 0)`. -/
noncomputable def e1 : P := !₂[1, 0]

/-- The distance between `p` and `q`, written with coordinates. -/
noncomputable def rr (p q : P) : ℝ := Real.sqrt ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)

theorem sum_sq_pos {p q : P} (h : p ≠ q) : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  apply h
  ext k
  fin_cases k
  · simp; linarith
  · simp; linarith

theorem rr_pos {p q : P} (h : p ≠ q) : 0 < rr p q := Real.sqrt_pos.2 (sum_sq_pos h)

theorem rr_sq (p q : P) : rr p q * rr p q = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- **The normalised frame** of a robot at `p` that sees a robot at `q ≠ p`: the robot is at the
origin, the other robot at `(1, 0)`. -/
noncomputable def nf (p q : P) (h : p ≠ q) : Frame where
  origin := p
  scale := (rr p q)⁻¹
  scale_pos := inv_pos.2 (rr_pos h)
  R := !![(q 0 - p 0) / rr p q, (q 1 - p 1) / rr p q;
          -((q 1 - p 1) / rr p q), (q 0 - p 0) / rr p q]
  orthogonal := by
    have hr := rr_pos h
    have hs := rr_sq p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hs]

theorem nf_toLocal_self (p q : P) (h : p ≠ q) : (nf p q h).toLocal p = 0 := by
  ext k
  fin_cases k <;> simp [Frame.toLocal, nf]

theorem nf_toLocal_other (p q : P) (h : p ≠ q) : (nf p q h).toLocal q = e1 := by
  have hr := rr_pos h
  have hs := rr_sq p q
  ext k
  fin_cases k <;> simp [Frame.toLocal, nf, dotProduct, Fin.sum_univ_two, e1]
  · field_simp
    nlinarith [hs]
  · right
    ring

theorem nf_toGlobal_zero (p q : P) (h : p ≠ q) : (nf p q h).toGlobal 0 = p := by
  rw [← nf_toLocal_self p q h, Frame.toGlobal_toLocal]

theorem nf_toGlobal_e1 (p q : P) (h : p ≠ q) : (nf p q h).toGlobal e1 = q := by
  rw [← nf_toLocal_other p q h, Frame.toGlobal_toLocal]

theorem nf_toGlobal_eq_other (p q : P) (h : p ≠ q) (D : P) :
    (nf p q h).toGlobal D = q ↔ D = e1 := by
  constructor
  · intro hD
    have := congrArg (nf p q h).toLocal hD
    rwa [Frame.toLocal_toGlobal, nf_toLocal_other] at this
  · rintro rfl; exact nf_toGlobal_e1 p q h

theorem nf_toGlobal_eq_self (p q : P) (h : p ≠ q) (D : P) :
    (nf p q h).toGlobal D = p ↔ D = 0 := by
  constructor
  · intro hD
    have := congrArg (nf p q h).toLocal hD
    rwa [Frame.toLocal_toGlobal, nf_toLocal_self] at this
  · rintro rfl; exact nf_toGlobal_zero p q h

theorem toGlobal_injective (F : Frame) : Function.Injective F.toGlobal := fun a b hab => by
  rw [← F.toLocal_toGlobal a, hab, F.toLocal_toGlobal]

/-- A frame with the robot at its origin and the global unit and axes (used only when the two
robots share a point, which never happens in the executions below). -/
noncomputable def idFrame (p : P) : Frame where
  origin := p
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- The frame the adversary gives a robot at `p` that sees a robot at `q`. -/
noncomputable def frameAt (p q : P) : Frame := if h : p = q then idFrame p else nf p q h

theorem frameAt_of_ne {p q : P} (h : p ≠ q) : frameAt p q = nf p q h := dif_neg h

/-! ## The engine under normalised frames -/

/-- The other robot. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem visibleRobots_two (pos : Fin 2 → P) (i : Fin 2) :
    visibleRobots .unlimited pos i = {oth i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited, oth]

/-- A move that reaches its destination: whatever the movement, the robot ends at the global
point of its local destination. -/
theorem planeMove_travel_one {L : Type} (m : PlaneMovement) (adv : PlaneAdv 2)
    (cfg : Fin 2 → P × L) (i : Fin 2) (a : P) (h : adv.travel i = 1) :
    planeMove m.movement adv cfg i a = (adv.frames i).toGlobal a := by
  cases m with
  | rigid => rfl
  | nonRigid δ => simp [PlaneMovement.movement, planeMove, stopPoint, h]

/-- The class of a local destination. -/
noncomputable def cls (D : P) : Cls := if D = e1 then .hit else if D = 0 then .stay else .other

theorem cls_hit {D : P} : cls D = .hit ↔ D = e1 := by
  unfold cls; split_ifs <;> simp_all

theorem cls_stay {D : P} (h : D ≠ e1) : cls D = .stay ↔ D = 0 := by
  unfold cls; split_ifs <;> simp_all

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : P => v 0) h
  simp [e1] at this

theorem cls_zero : cls 0 = .stay := by
  unfold cls; rw [if_neg (Ne.symm e1_ne_zero), if_pos rfl]

/-- The robots activated by a move of the colour game. -/
def actSet : Move → Set (Fin 2)
  | .r0 => {0}
  | .r1 => {1}
  | .both => Set.univ

section Engine

variable {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
  (alg : PlaneAlgo (axes2 mem mv sch) 2)

/-- The configurations of the engine for the algorithm. -/
abbrev Cf := Configuration (PlaneAlgo.system (axes2 mem mv sch) alg)
  (planeState (axes2 mem mv sch).memory)

/-- The colours of the algorithm. -/
abbrev Lt := (PlaneAlgo.system (axes2 mem mv sch) alg).Light

/-- The normalised adversary: each robot sees itself at the origin and the other robot at
`(1, 0)`, and every move reaches its destination. -/
noncomputable def advOf (c : Cf alg) : PlaneAdv 2 :=
  ⟨fun i => frameAt (c i).1.1 (c (oth i)).1.1, fun _ => 1⟩

variable (cv : Lt alg → Lt alg →
  planeView (axes2 mem mv sch).multiplicity.level (axes2 mem mv sch).memory.access alg.c 2)

/-- The view hypothesis: under the normalised adversary, the view of a robot is `cv` of its
own colour and the other robot's colour. -/
def ViewIs : Prop :=
  ∀ c : Cf alg, (c 0).1.1 ≠ (c 1).1.1 → ∀ i,
    planeSnapshot.view (d := (axes2 mem mv sch).multiplicity.level) (c := alg.c) (n := 2)
      (axes2 mem mv sch).memory.access
      ((PlaneAlgo.system (axes2 mem mv sch) alg).look (advOf alg c) (fun j => (c j).1) i)
      = cv (c i).1.2 (c (oth i)).1.2

/-- The colour game of the algorithm under the normalised adversary. -/
noncomputable def gameOf : Game (Lt alg) where
  x := alg.initLight
  D := fun a b => cls (alg.compute (cv a b)).2.2
  N := fun a b => (alg.compute (cv a b)).2.1

/-- One round of an active robot: its new position is the global point of its destination in
the normalised frame, and its new colour is the one its program shows. -/
theorem step_active (hv : ViewIs alg cv) (c : Cf alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    step (PlaneAlgo.system (axes2 mem mv sch) alg) (PlaneAlgo.algorithm (axes2 mem mv sch) alg)
        A (advOf alg c) c i =
      (((frameAt (c i).1.1 (c (oth i)).1.1).toGlobal
          (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.2,
        (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.1),
        (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).1) := by
  have h := hv c hne i
  have hc : (PlaneAlgo.algorithm (axes2 mem mv sch) alg).compute (c i).2
      ((PlaneAlgo.system (axes2 mem mv sch) alg).look (advOf alg c) (fun j => (c j).1) i) =
      alg.compute (cv (c i).1.2 (c (oth i)).1.2) := by
    show alg.compute (planeSnapshot.view (d := (axes2 mem mv sch).multiplicity.level)
        (c := alg.c) (n := 2) (axes2 mem mv sch).memory.access
        ((PlaneAlgo.system (axes2 mem mv sch) alg).look (advOf alg c)
          (fun j => (c j).1) i)) = _
    rw [h]
  simp only [step, if_pos hi]
  rw [hc]
  have hm := planeMove_travel_one (axes2 mem mv sch).movement (advOf alg c)
    (fun j => (c j).1) i (alg.compute (cv (c i).1.2 (c (oth i)).1.2)).2.2 rfl
  exact congrArg (fun x => ((x, _), _)) hm

/-- **A safe move keeps the robots apart**, and the colours follow the game. -/
theorem step_safe (hv : ViewIs alg cv) (c : Cf alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (m : Move)
    (hs : (gameOf alg cv).safe ((c 0).1.2, (c 1).1.2) m) :
    let c' := step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) (actSet m) (advOf alg c) c
    (c' 0).1.1 ≠ (c' 1).1.1 ∧
      ((c' 0).1.2, (c' 1).1.2) = (gameOf alg cv).next ((c 0).1.2, (c 1).1.2) m := by
  intro c'
  have hF0 : frameAt (c 0).1.1 (c (oth 0)).1.1 = nf (c 0).1.1 (c 1).1.1 hne := frameAt_of_ne hne
  have hF1 : frameAt (c 1).1.1 (c (oth 1)).1.1 = nf (c 1).1.1 (c 0).1.1 (Ne.symm hne) :=
    frameAt_of_ne (Ne.symm hne)
  have a0 : ∀ A : Set (Fin 2), 0 ∈ A → step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) A (advOf alg c) c 0 =
      (((nf (c 0).1.1 (c 1).1.1 hne).toGlobal (alg.compute (cv (c 0).1.2 (c 1).1.2)).2.2,
        (alg.compute (cv (c 0).1.2 (c 1).1.2)).2.1), (alg.compute (cv (c 0).1.2 (c 1).1.2)).1) := by
    intro A hA
    rw [step_active alg cv hv c hne A 0 hA, hF0]
    rfl
  have a1 : ∀ A : Set (Fin 2), 1 ∈ A → step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) A (advOf alg c) c 1 =
      (((nf (c 1).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal
          (alg.compute (cv (c 1).1.2 (c 0).1.2)).2.2,
        (alg.compute (cv (c 1).1.2 (c 0).1.2)).2.1), (alg.compute (cv (c 1).1.2 (c 0).1.2)).1) := by
    intro A hA
    rw [step_active alg cv hv c hne A 1 hA, hF1]
    rfl
  have i0 : ∀ A : Set (Fin 2), 0 ∉ A → step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) A (advOf alg c) c 0 = c 0 :=
    fun A hA => step_inactive _ _ A _ c hA
  have i1 : ∀ A : Set (Fin 2), 1 ∉ A → step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) A (advOf alg c) c 1 = c 1 :=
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
  | t + 1 => step (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) (actSet (μ t))
      (advOf alg (confSeq μ c0 t)) (confSeq μ c0 t)

/-- **Along a safe schedule the robots stay apart**, and their colours are the ones of the
colour game. -/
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

theorem mem_actSet_zero {m : Move} (h : m.act0 = true) : (0 : Fin 2) ∈ actSet m := by
  cases m <;> simp_all [Move.act0, actSet]

theorem mem_actSet_one {m : Move} (h : m.act1 = true) : (1 : Fin 2) ∈ actSet m := by
  cases m <;> simp_all [Move.act1, actSet]

theorem actSet_nonempty (m : Move) : (actSet m).Nonempty := by
  cases m
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, trivial⟩

/-- **A winning colour game defeats the algorithm**: from a start with two distinct points, the
normalised adversary plays the winning schedule; the run is SSYNC (or, through
`Execution.isFairTrace`, the trace of a fair ASYNC execution), its frames are allowed (the
frames axis is `none`), it is fault-free, and the robots never meet. -/
theorem not_solves_of_wins (goal : PlaneGoal) (hg : goal.family = .gathering)
    (hsch : sch = .ssync ∨ sch = .async) (hv : ViewIs alg cv) (hw : (gameOf alg cv).Wins)
    (hadm : (partsOf (axes2 mem mv sch) goal).AlgoAdmissible (axes2 mem mv sch) goal alg) (inst :
        PlaneInstance 2)
    (hwf : (partsOf (axes2 mem mv sch) goal).WellFormed (axes2 mem mv sch) goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).Solves ⟨2,
        PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
        ⟨⟨2, inst⟩, hwf⟩ := by
  intro hS
  obtain ⟨μ, hs, hf0, hf1⟩ := hw
  let c0 : Cf alg := PlaneInstance.initialConf (axes2 mem mv sch) alg rfl inst
  have h0 : (c0 0).1.1 ≠ (c0 1).1.1 := hne
  let ex : Execution (PlaneAlgo.system (axes2 mem mv sch) alg)
      (PlaneAlgo.algorithm (axes2 mem mv sch) alg) :=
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
  -- is (ASYNC, `compose_solves_gathers_round`)
  have hres : gatheringHolds (fun t i => (ex.conf t i).1.1) := by
    rcases hsch with rfl | rfl
    · have hev : ¬ ((partsOf (axes2 mem mv .ssync) goal).readings (axes2 mem mv .ssync)
          goal).events := fun h => by cases h.1
      have hsol := ((solves_iff_runs _ hev _ _).1 hS).2
      have hsched : ((partsOf (axes2 mem mv .ssync) goal).readings (axes2 mem mv .ssync)
          goal).sched _ _ ex.toRun := ⟨fun t => actSet_nonempty (μ t), hfair⟩
      have := hsol rfl ex.toRun ⟨rfl, hsched, by intro t i; exact Subgroup.mem_top _,
        (Parts.none_holdsRun (partsOf (axes2 mem mv .ssync) goal) ex.toRun rfl).2 ex.noFaults⟩
      exact (Parts.gathering_goalRun_none (partsOf (axes2 mem mv .ssync) goal) ex.toRun _
        (goalOf_gathering hg) rfl).1 this
    · exact compose_solves_gathers_round (partsOf (axes2 mem mv .async) goal) ⟨rfl, rfl⟩ rfl
        (goalOf_gathering hg) _ _ hS (by norm_num) rfl ex rfl hfair (fun t i => Subgroup.mem_top _)
  simp only [gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hres
  obtain ⟨T', p, hp⟩ := hres
  have hT := (confSeq_apart alg cv hv μ hs c0 h0 rfl rfl T').1
  exact hT ((hp T' le_rfl 0).trans (hp T' le_rfl 1).symm)

end Engine

/-! ## The views under the normalised adversary -/

/-- The two points a robot sees under the normalised adversary: itself and `(1, 0)`. -/
noncomputable def seen2 : Multiplicity.View .none P := Multiplicity.observe .none (0 ::ₘ {e1})

theorem frameAt_self_other {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    {alg : PlaneAlgo (axes2 mem mv sch) 2} (c : Cf alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (i : Fin 2) :
    (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c i).1.1 = 0 ∧
      (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c (oth i)).1.1 = e1 := by
  have h : (c i).1.1 ≠ (c (oth i)).1.1 := by
    fin_cases i
    · exact hne
    · exact Ne.symm hne
  rw [frameAt_of_ne h]
  exact ⟨nf_toLocal_self _ _ h, nf_toLocal_other _ _ h⟩

section Fcom

variable {mv : PlaneMovement} {sch : PlaneScheduler} (alg : PlaneAlgo (axes2 .fcom mv sch) 2)

/-- The FCOM view under the normalised adversary: the robot at the origin, the two points, no
own colour, and the other robot's colour at `(1, 0)`. -/
noncomputable def cvFcom (_a b : Lt alg) :
    planeView (axes2 .fcom mv sch).multiplicity.level (axes2 .fcom mv sch).memory.access alg.c 2 :=
  (⟨0, seen2, none, Multiplicity.observe .none {(e1, b)}⟩ : LightView .none (Fin alg.c) 2)

theorem view_fcom : ViewIs alg (cvFcom alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameAt_self_other c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advOf alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) i), none,
      Multiplicity.observe .none (visibleColoredRobots .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) (fun j => (c j).1.2) i)⟩ : LightView .none (Fin alg.c) 2) = _
  simp only [visiblePositions, visibleColoredRobots, advOf, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

end Fcom

section Fsta

variable {mv : PlaneMovement} {sch : PlaneScheduler} (alg : PlaneAlgo (axes2 .fsta mv sch) 2)

/-- The FSTA view under the normalised adversary: the robot at the origin, the two points, its
own colour, no other colour. -/
noncomputable def cvFsta (a _b : Lt alg) :
    planeView (axes2 .fsta mv sch).multiplicity.level (axes2 .fsta mv sch).memory.access alg.c 2 :=
  (⟨0, seen2, some a, Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ :
    LightView .none (Fin alg.c) 2)

theorem view_fsta : ViewIs alg (cvFsta alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameAt_self_other c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advOf alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) i), some (c i).1.2,
      Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ :
        LightView .none (Fin alg.c) 2) = _
  simp only [visiblePositions, advOf, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

end Fsta

section Lights

variable {mv : PlaneMovement} {sch : PlaneScheduler} (alg : PlaneAlgo (axes2 .lights mv sch) 2)

/-- The LUMI view under the normalised adversary: the robot at the origin, the two points, its
own colour, and the two robots with their colours. -/
noncomputable def cvLights (a b : Lt alg) :
    planeView (axes2 .lights mv sch).multiplicity.level (axes2 .lights mv sch).memory.access
      alg.c 2 :=
  (⟨0, seen2, some a, Multiplicity.observe .none ((0, a) ::ₘ {(e1, b)})⟩ :
    LightView .none (Fin alg.c) 2)

theorem view_lights : ViewIs alg (cvLights alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameAt_self_other c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advOf alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) i), some (c i).1.2,
      Multiplicity.observe .none ((((advOf alg c).frames i).toLocal (c i).1.1, (c i).1.2) ::ₘ
        (visibleColoredRobots .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) (fun j => (c j).1.2) i))⟩ : LightView .none (Fin alg.c) 2) = _
  simp only [visiblePositions, visibleColoredRobots, advOf, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

end Lights

/-! ## The programs that lose -/

section Losers

variable {mv : PlaneMovement} {sch : PlaneScheduler} (goal : PlaneGoal)
  (hg : goal.family = .gathering) (hsch : sch = .ssync ∨ sch = .async)
include hg hsch

/-- **No FCOM program with at most two colours gathers two robots** in the generated model
(any movement; SSYNC or ASYNC), from any start with two distinct points. -/
theorem fcom_not_solves (alg : PlaneAlgo (axes2 .fcom mv sch) 2) (hc : alg.c ≤ 2)
    (hadm : (partsOf (axes2 .fcom mv sch) goal).AlgoAdmissible (axes2 .fcom mv sch) goal alg) (inst
        : PlaneInstance 2)
    (hwf : (partsOf (axes2 .fcom mv sch) goal).WellFormed (axes2 .fcom mv sch) goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2 .fcom mv sch) goal (partsOf (axes2 .fcom mv sch) goal)).Solves ⟨2,
        PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
        ⟨⟨2, inst⟩, hwf⟩ := by
  letI : Fintype (Lt alg) := inferInstanceAs (Fintype (Fin alg.c))
  have hcard : Fintype.card (Lt alg) ≤ 2 := by
    show Fintype.card (Fin alg.c) ≤ 2
    rw [Fintype.card_fin]; exact hc
  exact not_solves_of_wins alg (cvFcom alg) goal hg hsch (view_fcom alg)
    (wins_fcom_two _ hcard (fun _ _ _ => rfl) (fun _ _ _ => rfl)) hadm inst hwf hne

/-- **No FSTA program, with any number of colours, gathers two robots** in the generated model
(any movement; SSYNC or ASYNC), from any start with two distinct points.  This is a property of
the generated frames axis (a new scale in every round), not a result on colours. -/
theorem fsta_not_solves (alg : PlaneAlgo (axes2 .fsta mv sch) 2)
    (hadm : (partsOf (axes2 .fsta mv sch) goal).AlgoAdmissible (axes2 .fsta mv sch) goal alg) (inst
        : PlaneInstance 2)
    (hwf : (partsOf (axes2 .fsta mv sch) goal).WellFormed (axes2 .fsta mv sch) goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)).Solves ⟨2,
        PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
        ⟨⟨2, inst⟩, hwf⟩ :=
  not_solves_of_wins alg (cvFsta alg) goal hg hsch (view_fsta alg)
    (wins_of_own _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)) hadm inst hwf hne

/-- **No one-colour LUMI program gathers two robots** in the generated model (any movement;
SSYNC or ASYNC), from any start with two distinct points. -/
theorem lights_one_not_solves (alg : PlaneAlgo (axes2 .lights mv sch) 2) (hc : alg.c ≤ 1)
    (hadm : (partsOf (axes2 .lights mv sch) goal).AlgoAdmissible (axes2 .lights mv sch) goal alg)
        (inst : PlaneInstance 2)
    (hwf : (partsOf (axes2 .lights mv sch) goal).WellFormed (axes2 .lights mv sch) goal ⟨2, inst⟩)
    (hne : inst.start 0 ≠ inst.start 1) :
    ¬ (compose (axes2 .lights mv sch) goal (partsOf (axes2 .lights mv sch) goal)).Solves ⟨2,
        PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1 hadm.2.1 hadm.2.2)⟩
        ⟨⟨2, inst⟩, hwf⟩ := by
  have : Subsingleton (Lt alg) :=
    ⟨fun a b => Fin.ext (by have := (a : Fin alg.c).isLt; have := (b : Fin alg.c).isLt; omega)⟩
  exact not_solves_of_wins alg (cvLights alg) goal hg hsch (view_lights alg)
    (wins_of_own _ (fun a b b' => by rw [Subsingleton.elim b b'])
      (fun a b b' => by rw [Subsingleton.elim b b'])) hadm inst hwf hne

end Losers

/-! ## Over the generated models -/

/-- Two robots at `0` and `(1, 0)`. -/
noncomputable def inst2 : PlaneInstance 2 := ⟨![0, e1], 0⟩

theorem inst2_ne : inst2.start 0 ≠ inst2.start 1 := by
  simpa [inst2] using e1_ne_zero.symm

theorem inst2_injective : Function.Injective inst2.start := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij inst2_ne
  · exact absurd hij.symm inst2_ne
  · rfl

theorem wf_inst2 {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two) :
    (partsOf (axes2 mem mv sch) goal).WellFormed (axes2 mem mv sch) goal ⟨2, inst2⟩ :=
  ⟨by rw [ht]; rfl, trivial, by
    show (goalOf goal).start _ _ _
    rw [goalOf_gathering hg]
    simp [Assumptions.Family.Gathering.Goal.meaning, axes2]⟩

theorem colours_eq {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    {goal : PlaneGoal} (hm : mem ≠ .oblivious) (alg : (compose (axes2 mem mv sch) goal (partsOf
        (axes2 mem mv sch) goal)).Algo) :
    (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).colours alg =
        alg.2.1.c := by
  show (memoryOf mem).colours alg.2.1.c = _
  cases mem
  · exact absurd rfl hm
  all_goals rfl

theorem team_two {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    {goal : PlaneGoal} (ht : goal.team = .two) {k : ℕ} {alg : PlaneProgram (axes2 mem mv sch) k}
    (hadm : (partsOf (axes2 mem mv sch) goal).Admissible (axes2 mem mv sch) goal alg) : k = 2 := by
  have := hadm.2.2
  rw [ht] at this
  exact this

/-- **Two FCOM colours do not suffice** (Theorem 1 of [Otaka2026TwoState]) over every generated
two-robot FCOM model: the uniform `QuestionOn` of the survey's lower bound. -/
theorem fcom_question {mv : PlaneMovement} {sch : PlaneScheduler} (goal : PlaneGoal)
    (hg : goal.family = .gathering) (ht : goal.team = .two) (hsch : sch = .ssync ∨ sch = .async) :
    QuestionOn (compose (axes2 .fcom mv sch) goal (partsOf (axes2 .fcom mv sch) goal)) (fun _ =>
        True) Bound.finite
      (Bound.atMost fun _ => 2) Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, -, hc, -, -, ⟨w, -, -⟩, hall⟩
  obtain rfl := team_two ht hadm
  have hcle : alg.c ≤ 2 :=
    (colours_eq (goal := goal) (mem := .fcom) (mv := mv) (sch := sch) (by decide) ⟨2, alg, hadm⟩).symm.trans_le (hc w)
  exact fcom_not_solves goal hg hsch (alg.at inst2.pattern) hcle (Parts.algoAdmissible_at _ hadm _)
      inst2 (wf_inst2 goal hg ht) inst2_ne
    (hall ⟨⟨2, inst2⟩, wf_inst2 goal hg ht⟩ rfl trivial)

/-- **No FSTA program solves a generated two-robot FSTA model** (diagnostic of the frames
axis; see the module docstring). -/
theorem fsta_no_solver {mv : PlaneMovement} {sch : PlaneScheduler} (goal : PlaneGoal)
    (hg : goal.family = .gathering) (ht : goal.team = .two) (hsch : sch = .ssync ∨ sch = .async)
    (alg : (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)).Algo) :
    ¬ ∀ w, (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)).admits alg w →
      (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)).Solves alg w := by
  obtain ⟨k, alg, hadm⟩ := alg
  obtain rfl := team_two ht hadm
  intro hall
  exact fsta_not_solves goal hg hsch (alg.at inst2.pattern) (Parts.algoAdmissible_at _ hadm _)
      inst2 (wf_inst2 goal hg ht) inst2_ne
    (hall ⟨⟨2, inst2⟩, wf_inst2 goal hg ht⟩ rfl)

/-- The FSTA lower bound in the uniform shape (it holds for every number of colours). -/
theorem fsta_question {mv : PlaneMovement} {sch : PlaneScheduler} (goal : PlaneGoal)
    (hg : goal.family = .gathering) (ht : goal.team = .two) (hsch : sch = .ssync ∨ sch = .async)
    (b : Bound (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)).World) :
    QuestionOn (compose (axes2 .fsta mv sch) goal (partsOf (axes2 .fsta mv sch) goal)) (fun _ =>
        True) Bound.finite b
      Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact fsta_no_solver goal hg ht hsch alg (fun w hw => hall w hw trivial)

/-- **One LUMI colour does not suffice** over every generated two-robot LUMI model. -/
theorem lights_one_question {mv : PlaneMovement} {sch : PlaneScheduler} (goal : PlaneGoal)
    (hg : goal.family = .gathering) (ht : goal.team = .two) (hsch : sch = .ssync ∨ sch = .async) :
    QuestionOn (compose (axes2 .lights mv sch) goal (partsOf (axes2 .lights mv sch) goal)) (fun _
        => True) Bound.finite
      (Bound.atMost fun _ => 1) Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, -, hc, -, -, ⟨w, -, -⟩, hall⟩
  obtain rfl := team_two ht hadm
  have hcle : alg.c ≤ 1 :=
    (colours_eq (goal := goal) (mem := .lights) (mv := mv) (sch := sch) (by decide) ⟨2, alg, hadm⟩).symm.trans_le (hc w)
  exact lights_one_not_solves goal hg hsch (alg.at inst2.pattern) hcle (Parts.algoAdmissible_at _
      hadm _) inst2 (wf_inst2 goal hg ht) inst2_ne
    (hall ⟨⟨2, inst2⟩, wf_inst2 goal hg ht⟩ rfl trivial)

/-- **The smaller values exist**: a program of one colour (the idle program) is admitted on the
start with two distinct points, in every generated two-robot model with a light. -/
theorem small_admitted {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (hm : mem ≠ .oblivious) :
    ∃ (alg : (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).Algo) (w :
        (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).World),
      (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).admits alg w ∧
        (compose (axes2 mem mv sch) goal (partsOf (axes2 mem mv sch) goal)).colours alg = 1 ∧
            Function.Injective w.1.2.start :=
  ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo _ 2),
      (partsOf (axes2 mem mv sch) goal).admitsIdle (axes2 mem mv sch) goal (memoryOf_access _) 2
        (by rw [ht]; rfl)⟩,
    ⟨⟨2, inst2⟩, wf_inst2 goal hg ht⟩, rfl, (colours_eq hm _).trans rfl, inst2_injective⟩

/-! ## The rows of the tracker, fixed-team form

The statements of this section are over the fixed-team composed model `compose`; the generated
rows, over the uniform models (`composeT`, 6 Nov 2026), are discharged at the end of the
file from these. -/

theorem model_two_fcom_ssync_eq :
    (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync) = compose (axes2
        .fcom (.nonRigid 1) .ssync) goal_two_fcom_ssync (partsOf (axes2 .fcom (.nonRigid 1) .ssync)
        goal_two_fcom_ssync) := rfl

/-- **Row `obligation_lb_Otaka2026TwoState_two_fcom_ssync_0`, discharged**: no FCOM program
with at most two colours solves `(Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync)` (Theorem 1 of [Otaka2026TwoState]). -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_fixed :
    QuestionOn (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync) (fun
        _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite :=
  fcom_question goal_two_fcom_ssync rfl rfl (Or.inl rfl)

/-- **Row `obligation_lb_Okumura2023External_two_fcom_ssync_1`, discharged**: the same uniform
statement (the generated row quantifies over all programs, not only the colour-only class `L`
of [Okumura2023External], Theorem 8, so it is the stronger statement). -/
theorem obligation_lb_Okumura2023External_two_fcom_ssync_1_fixed :
    QuestionOn (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync) (fun
        _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite :=
  fcom_question goal_two_fcom_ssync rfl rfl (Or.inl rfl)

/-- **The lower bound is not vacuous**: the three-colour Algorithm 3 of [Flocchini2016Constant]
solves every admitted instance of `(Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync)`, and a program of one colour is
admitted on a start with two distinct points. -/
theorem two_fcom_ssync_nonvacuous :
    (∃ alg : (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).Algo,
        (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
        parts_two_fcom_ssync).colours alg = 3 ∧
      ∀ w, (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).admits
          alg w → (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
          parts_two_fcom_ssync).Solves alg w) ∧
    (∃ (alg : (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).Algo)
        (w : (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).World),
      (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).admits alg w ∧
          (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
          parts_two_fcom_ssync).colours alg = 1 ∧
        Function.Injective w.1.2.start) :=
  ⟨⟨TwoFcomSolves.algorithm, rfl, fun w hw => TwoFcomSolves.algorithm_solves w hw.symm⟩,
    small_admitted goal_two_fcom_ssync rfl rfl (by decide)⟩

/-- **Row `obligation_optimal_colours_two_fcom_ssync`, discharged**: the colour complexity of
`(Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync)` is exactly three
  (Algorithm 3 of [Flocchini2016Constant], and the lower
bound above). -/
theorem obligation_optimal_colours_two_fcom_ssync_fixed :
    ColourComplexityIs (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
        parts_two_fcom_ssync) 3 := by
  refine ⟨⟨TwoFcomSolves.algorithm, le_of_eq rfl,
    ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩,
    fun w hw => TwoFcomSolves.algorithm_solves w hw.symm⟩, ?_⟩
  intro alg hall
  by_contra hlt
  push Not at hlt
  apply obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_fixed
  obtain ⟨k, a, hadm⟩ := alg
  obtain rfl := team_two (goal := goal_two_fcom_ssync) rfl hadm
  have hwf := wf_inst2 (mem := .fcom) (mv := .nonRigid 1) (sch := .ssync) goal_two_fcom_ssync rfl rfl
  exact ⟨⟨2, a, hadm⟩, trivial, fun _ => Nat.lt_succ_iff.1 hlt, trivial, trivial,
    ⟨⟨⟨2, inst2⟩, hwf⟩, rfl, trivial⟩, fun w hw _ => hall w hw⟩

/-! ### The rows of `two-fcom`, `two-fcom-rigid`, `two-fsta`, `two-fsta-rigid`, `two-fsta-async`

**11 Nov 2026 (`proof/plane-unit-distance-fix.md`).**  The generated models of these five
variants now carry the **unit of distance** of their sources (`PlaneUnit`): `known` for
`two-fcom` and `two-fsta` (δ known, [Flocchini2016Constant] Theorems 18, 19), `fixed` for
`two-fcom-rigid`, `two-fsta-rigid` and `two-fsta-async` (each robot keeps its own unit,
[Flocchini2016Constant] §2, [Masuzawa2026Disorientation] VD+FUD).  The normalised frame `nf`
rescales at every *Look* (`scale := (rr p q)⁻¹`), so the adversaries of this file are **not**
admitted in those models, and the lower bounds proved here (`fcom_question`, `fsta_question`)
are statements about the variable-disorientation reading `axes2 … ` only.  The rows of the five
variants are no longer discharged by this file; their lower bound (Theorem 1 of
[Otaka2026TwoState], which assumes a common unit) needs Otaka et al.'s own adversary
(point-symmetric frames with a common unit), not the normalised one.

What remains here is the **diagnostic of the variable-disorientation reading**: under VD no
FSTA program solves (`fsta_vd_no_solver`, the analogue of [Masuzawa2026Disorientation]
Theorem 1(i)), and two FCOM colours do not suffice (`fcom_question`). -/

/-- Row `obligation_lb_Viglietta2013Rendezvous_two_lights_0` (ASYNC LUMI, one colour). -/
theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_vacuous_fixed :
    QuestionOn (Compose.compose axes_two_lights goal_two_lights parts_two_lights) (fun _ => True)
        Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite :=
  lights_one_question goal_two_lights rfl rfl (Or.inr rfl)

/-- **Diagnostic: under variable disorientation no FSTA program solves two-robot rendezvous**
(SSYNC or ASYNC, rigid or not; any number of colours), the analogue of
[Masuzawa2026Disorientation] Theorem 1(i) in the assembler's VD reading (`axes2`, unit
`variable`).  It is why the generated FSTA models route a unit of distance (11 Nov 2026). -/
theorem fsta_vd_no_solver (mv : PlaneMovement) (sch : PlaneScheduler)
    (hsch : sch = .ssync ∨ sch = .async) :
    ∀ alg : (compose (axes2 .fsta mv sch) goal_two_fsta (partsOf (axes2 .fsta mv sch)
        goal_two_fsta)).Algo,
      ¬ ∀ w, (compose (axes2 .fsta mv sch) goal_two_fsta (partsOf (axes2 .fsta mv sch)
          goal_two_fsta)).admits alg w →
        (compose (axes2 .fsta mv sch) goal_two_fsta (partsOf (axes2 .fsta mv sch)
            goal_two_fsta)).Solves alg w :=
  fsta_no_solver goal_two_fsta rfl rfl hsch

/-! ## The generated rows, over the uniform models

Every instance of a two-robot variant has the team two (`TeamClass.assembleT_teamAt_two`), so
the class of all admitted teams of the generated rows is the exact team two, on which the
fixed-team statements above transfer (`composeT_questionOnT_colours_of_questionOn`). -/

/-- **Row `obligation_lb_Otaka2026TwoState_two_fcom_ssync_0`, discharged** over the uniform
model: no uniform FCOM program with at most two colours solves every instance. -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged_program_lights :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 model_two_fcom_ssync_program_lights
      model_two_fcom_ssync_program_lights_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_fixed)

/-- **Row `obligation_lb_Okumura2023External_two_fcom_ssync_1`, discharged** for **every** class
of programs: since 6 Nov 2026 the row is stated over a class (`programs`, the colour-only class
`L` of [Okumura2023External], Theorem 8), and the uniform statement of the row above, over all
programs, restricts to every class (`QuestionOnT.onPrograms`). -/
theorem obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged_program_lights
    (programs : model_two_fcom_ssync_program_lights.Algo → Prop) :
    Claims.gathering.obligation_lb_Okumura2023External_two_fcom_ssync_1 model_two_fcom_ssync_program_lights
      model_two_fcom_ssync_program_lights_assumptions programs :=
  QuestionOnT.onPrograms obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged_program_lights programs

/-- **Row `obligation_optimal_colours_two_fcom_ssync`, discharged** over the uniform model:
Algorithm 3 (three colours, `TwoFcomSolves`) and the two-colour lower bound above. -/
theorem obligation_optimal_colours_two_fcom_ssync_discharged_program_lights :
    Claims.gathering.obligation_optimal_colours_two_fcom_ssync model_two_fcom_ssync_program_lights
      model_two_fcom_ssync_program_lights_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_program_lights
    obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged_program_lights

/-- **The lower bound of `two-fcom-ssync` is not vacuous in the uniform model**: a uniform
program with three colours meets the goal on every instance (row 36), and a uniform program
with one colour covers an instance of two distinct points. -/
theorem two_fcom_ssync_nonvacuousT_program_lights :
    ClaimT model_two_fcom_ssync_program_lights .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (u : model_two_fcom_ssync_program_lights.Algo) (w : model_two_fcom_ssync_program_lights.World),
      Covers model_two_fcom_ssync_program_lights .finite 0 u w ∧ model_two_fcom_ssync_program_lights.coloursAt u w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_program_lights, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ := two_fcom_ssync_nonvacuous.2
  obtain ⟨u, hu, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  exact ⟨u, w, hu, hcu.trans hc, hinj⟩

/-- Row `obligation_lb_Viglietta2013Rendezvous_two_lights_0` (ASYNC LUMI, one colour), over the
uniform model with the colours the program chooses (`model_two_lights_program_lights`); the
generated model, with arbitrary initial colours, is reached by
`PlaneArbitraryLights.questionOnT_of_old` (`HeribanTwoLights`).  Non-vacuity:
`HeribanTwoLights.nonvacuousT`. -/
theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_vacuous :
    Claims.gathering.obligation_lb_Viglietta2013Rendezvous_two_lights_0
      model_two_lights_program_lights model_two_lights_program_lights_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 1
      obligation_lb_Viglietta2013Rendezvous_two_lights_0_vacuous_fixed)

/-! ## The colour-only class `L` of [Okumura2023External] (6 Nov 2026)

Row 38 of the tracker (`obligation_lb_Okumura2023External_two_fcom_ssync_1`) is stated over a
class of programs, `programs` (`PROGRAM_CLASS` of `scripts/formalize.py`,
`proof/generator-preconditions-2026-11-06.md`).  This section defines the source's class `L`
on the generated model (`ClassL`), binds the row to it (`row38_classL_program_lights`), and checks its
non-vacuity in the class (`row38_classL_nonvacuous_program_lights`): Algorithm 3 of [Flocchini2016Constant],
the witness of row 37, is an `L`-algorithm (`fcomUniform_classL`). -/

section ClassL

open MobilityMatters.Survey.Gathering.TwoFcomNative
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (dest cA cB cC)

/-- **The colour-only class `L` of [Okumura2023External]** (§2.2: the robots "only compute a
destination point of the form `(1 − λ) · me.position + λ · other.position` for some `λ ∈ ℝ`,
obtained as a function having only the colors as input (i.e., color of the other robot in the
external-light)"), on the uniform programs of the variant `two-fcom-ssync`.

The view of an FCOM robot lists the other robots with their colours (`othersLights`), in the
robot's own frame; with two robots it is the singleton of the other robot
(`TwoFcomNative.actual_othersLights`).  A program is in `L` when one coefficient `lam`, a
function of the other robot's colour only, gives the destination on every such view:
`own + lam col • (p − own)`, which is the source's `(1 − λ) · own + λ · p`.  The class
constrains the destination only, as the source's definition does; the new colour is free. -/
def ClassLProgram (u : PlaneUniformProgram axes_two_fcom_ssync) : Prop :=
  ∃ lam : Fin u.c → ℝ, ∀ (F : Multiset P) (v : LightView Multiplicity.none (Fin u.c) 0)
    (p : P) (col : Fin u.c), v.othersLights = {(p, col)} →
      (u.compute F v).2.2 = v.own + lam col • (p - v.own)

/-- **The class `L` on the programs of the generated model** `model_two_fcom_ssync_program_lights`: the class
that the generated row `obligation_lb_Okumura2023External_two_fcom_ssync_1` (row 38) takes as
its parameter `programs` (`PROGRAM_CLASS` of `scripts/formalize.py`). -/
def ClassL (u : model_two_fcom_ssync_program_lights.Algo) : Prop := ClassLProgram u.1

/-- On a view that lists one robot, `otherSeen` reads that robot. -/
theorem otherSeen_of_singleton (v : FcomView) {p : P} {col : Fin 3}
    (h : v.othersLights = {(p, col)}) : otherSeen v = (p, col) := by
  have hne : v.othersLights.Nonempty := by rw [h]; exact Finset.singleton_nonempty _
  have hmem : Classical.choose hne ∈ ({(p, col)} : Finset (P × Fin 3)) := h ▸ Classical.choose_spec hne
  unfold otherSeen
  rw [dite_eq_left hne]
  exact Finset.mem_singleton.mp hmem

/-- The coefficient `λ` of Algorithm 3 of [Flocchini2016Constant]: the midpoint on `A`, stay on
`B`, the other robot's point on `C`. -/
noncomputable def fcomLambda (col : Fin 3) : ℝ :=
  if col = cA then 1 / 2 else if col = cB then 0 else 1

/-- The destination of Algorithm 3 is `own + λ(col) • (oth − own)`. -/
theorem dest_eq_lambda (own oth : P) (col : Fin 3) :
    dest own oth col = own + fcomLambda col • (oth - own) := by
  unfold dest fcomLambda
  split_ifs
  · simp only [Plane.midpoint]; module
  · simp
  · simp

/-- The uniform program of Algorithm 3: the witness of row 37
(`composeT_claim_exact_of_solver … TwoFcomSolves.algorithm`). -/
noncomputable def fcomUniform : model_two_fcom_ssync_program_lights.Algo :=
  ⟨PlaneUniformProgram.ofProgram TwoFcomSolves.algorithm.2.1,
    Parts.uniform_admissible parts_two_fcom_ssync axes_two_fcom_ssync goal_two_fcom_ssync rfl _⟩

/-- **Algorithm 3 of [Flocchini2016Constant] is an `L`-algorithm** (the check that the report of
6 Nov 2026 made by inspection only). -/
theorem fcomUniform_classL : ClassL fcomUniform := by
  refine ⟨fcomLambda, fun F v p col h => ?_⟩
  have key : ∀ v' : FcomView, v'.othersLights = {(p, col)} → v'.own = v.own →
      dest v'.own (otherSeen v').1 (otherSeen v').2 = v.own + fcomLambda col • (p - v.own) := by
    intro v' hv' ho
    rw [otherSeen_of_singleton v' hv', ho]
    exact dest_eq_lambda _ _ _
  exact key _ h rfl

/-- Algorithm 3 meets the goal on every instance of the uniform model. -/
theorem fcomUniform_solves_program_lights (w : model_two_fcom_ssync_program_lights.World) :
    model_two_fcom_ssync_program_lights.Solves fcomUniform w := by
  have hw : w.1.1 = 2 := TeamClass.assembleT_teamAt_two _ _ rfl fcomUniform w
  change (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).Solves
    (uniformRun axes_two_fcom_ssync goal_two_fcom_ssync
      (parts_two_fcom_ssync.readings axes_two_fcom_ssync goal_two_fcom_ssync)
      (parts_two_fcom_ssync.admitsIdle axes_two_fcom_ssync goal_two_fcom_ssync rfl)
      fcomUniform () w.1.1) w
  rw [hw]
  exact (congrArg (fun a => (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync).Solves a w) (Parts.uniformRun_ofProgram parts_two_fcom_ssync
      (axes := axes_two_fcom_ssync) (goal := goal_two_fcom_ssync) rfl TwoFcomSolves.algorithm)).mpr
    (TwoFcomSolves.algorithm_solves w hw)

/-- Algorithm 3 has three colours on every instance. -/
theorem fcomUniform_coloursAt_program_lights (w : model_two_fcom_ssync_program_lights.World) :
    model_two_fcom_ssync_program_lights.coloursAt fcomUniform w = 3 := by
  have hw : w.1.1 = 2 := TeamClass.assembleT_teamAt_two _ _ rfl fcomUniform w
  change (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).colours
    (uniformRun axes_two_fcom_ssync goal_two_fcom_ssync
      (parts_two_fcom_ssync.readings axes_two_fcom_ssync goal_two_fcom_ssync)
      (parts_two_fcom_ssync.admitsIdle axes_two_fcom_ssync goal_two_fcom_ssync rfl)
      fcomUniform () w.1.1) = 3
  rw [hw]
  exact (congrArg (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync).colours (Parts.uniformRun_ofProgram parts_two_fcom_ssync
      (axes := axes_two_fcom_ssync) (goal := goal_two_fcom_ssync) rfl
          TwoFcomSolves.algorithm)).trans
    rfl

/-- The uniform idle program (one colour): the robots stay where they are. -/
noncomputable def idleUniform : model_two_fcom_ssync_program_lights.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_two_fcom_ssync 2)),
    Parts.uniform_admissible parts_two_fcom_ssync axes_two_fcom_ssync goal_two_fcom_ssync rfl _⟩

/-- The idle program is an `L`-algorithm (`λ = 0`). -/
theorem idleUniform_classL : ClassL idleUniform :=
  ⟨fun _ => 0, fun _ v _ _ _ => by
    change v.own = v.own + (0 : ℝ) • _
    simp⟩

/-- The idle program has one colour on every instance. -/
theorem idleUniform_coloursAt_program_lights (w : model_two_fcom_ssync_program_lights.World) :
    model_two_fcom_ssync_program_lights.coloursAt idleUniform w = 1 := by
  have hw : w.1.1 = 2 := TeamClass.assembleT_teamAt_two _ _ rfl idleUniform w
  change (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).colours
    (uniformRun axes_two_fcom_ssync goal_two_fcom_ssync
      (parts_two_fcom_ssync.readings axes_two_fcom_ssync goal_two_fcom_ssync)
      (parts_two_fcom_ssync.admitsIdle axes_two_fcom_ssync goal_two_fcom_ssync rfl)
      idleUniform () w.1.1) = 1
  have hr := Parts.uniformRun_ofProgram parts_two_fcom_ssync (axes := axes_two_fcom_ssync)
    (goal := goal_two_fcom_ssync) rfl
    ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes_two_fcom_ssync 2),
      parts_two_fcom_ssync.admitsIdle axes_two_fcom_ssync goal_two_fcom_ssync rfl 2 rfl⟩
  rw [hw]
  exact (congrArg (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
      parts_two_fcom_ssync).colours hr).trans rfl

/-- **The class `L` has a solver** (`Model.ProgramsMet`): Algorithm 3. -/
theorem classL_met_program_lights : model_two_fcom_ssync_program_lights.ProgramsMet ClassL := by
  obtain ⟨_, w, -⟩ := two_fcom_ssync_nonvacuousT_program_lights.2
  exact ⟨fcomUniform, fcomUniform_classL,
    ⟨w, composeT_admits parts_two_fcom_ssync rfl fcomUniform w⟩,
    fun w _ => fcomUniform_solves_program_lights w⟩

/-- **Row 38 bound to its source's class**: no `L`-algorithm with at most two colours solves
`two-fcom-ssync` ([Okumura2023External], Theorem 8, read in the generated model). -/
theorem row38_classL_program_lights :
    Claims.gathering.obligation_lb_Okumura2023External_two_fcom_ssync_1 model_two_fcom_ssync_program_lights
      model_two_fcom_ssync_program_lights_assumptions ClassL :=
  obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged_program_lights ClassL

/-- **Row 38 is not vacuous in the class `L`**: the class has a solver (Algorithm 3, three
colours, so the bound is tight within the class), and a one-colour `L`-algorithm (the idle
program) covers an instance of two distinct points (the smaller values exist). -/
theorem row38_classL_nonvacuous_program_lights :
    model_two_fcom_ssync_program_lights.ProgramsMet ClassL ∧
      (∀ w, model_two_fcom_ssync_program_lights.coloursAt fcomUniform w = 3) ∧
      ∃ (u : model_two_fcom_ssync_program_lights.Algo) (w : model_two_fcom_ssync_program_lights.World), ClassL u ∧
        Covers model_two_fcom_ssync_program_lights .finite 0 u w ∧ model_two_fcom_ssync_program_lights.coloursAt u w = 1 ∧
          Function.Injective w.1.2.start := by
  obtain ⟨_, w, -, -, hinj⟩ := two_fcom_ssync_nonvacuousT_program_lights.2
  exact ⟨classL_met_program_lights, fcomUniform_coloursAt_program_lights, idleUniform, w, idleUniform_classL,
    ⟨composeT_admits parts_two_fcom_ssync rfl idleUniform w, trivial⟩,
    idleUniform_coloursAt_program_lights w, hinj⟩

end ClassL


/-! ## `two-fcom-ssync` over the generated model, with arbitrary initial colours (6 Nov 2026)

Theorem 16 of [Flocchini2016Constant] is self-stabilizing, so `model_two_fcom_ssync` is
the arbitrary-light composed model (fix queue item 9).  The rows above, over the model with the
colours the program chooses (`model_two_fcom_ssync_program_lights`), transfer: Algorithm 3
gathers from every configuration (`TwoFcomSolves.algorithmU_solves`), and an impossibility of
the model with the program's colours holds here
(`PlaneArbitraryLights.Compose.questionOnT_of_old`). -/

section ArbitraryColours

open MobilityMatters.Assemble.PlaneArbitraryLights.Compose (liftWorld covers_lift)

/-- A world of two robots of the generated model (the program's colours). -/
noncomputable def w₀FcomSsync : model_two_fcom_ssync.World :=
  liftWorld parts_two_fcom_ssync rfl TwoFcomSolves.algorithmU.1 ⟨⟨2, inst2⟩,
    wf_inst2 (mem := .fcom) (mv := .nonRigid 1) (sch := .ssync) goal_two_fcom_ssync rfl rfl⟩

/-- **Row `obligation_Flocchini2016Constant_two_fcom_ssync_0`, discharged** over the generated
model: Algorithm 3, three colours, from arbitrary initial colours. -/
theorem _root_.MobilityMatters.Survey.Gathering.TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_ssync_0 model_two_fcom_ssync
      model_two_fcom_ssync_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.claimT_of_solves _ _ _
    TwoFcomSolves.algorithmU 3 w₀FcomSsync (fun _ => le_of_eq rfl) TwoFcomSolves.algorithmU_solves

/-- **Row `obligation_lb_Otaka2026TwoState_two_fcom_ssync_0`, discharged** over the generated
model. -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_ssync_0 model_two_fcom_ssync
      model_two_fcom_ssync_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.questionOnT_of_old _ _ _ rfl 2
    obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged_program_lights

/-- **Row `obligation_lb_Okumura2023External_two_fcom_ssync_1`, discharged** for every class of
programs, over the generated model. -/
theorem obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged
    (programs : model_two_fcom_ssync.Algo → Prop) :
    Claims.gathering.obligation_lb_Okumura2023External_two_fcom_ssync_1 model_two_fcom_ssync
      model_two_fcom_ssync_assumptions programs :=
  QuestionOnT.onPrograms obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged programs

/-- **Row `obligation_optimal_colours_two_fcom_ssync`, discharged** over the generated model. -/
theorem obligation_optimal_colours_two_fcom_ssync_discharged :
    Claims.gathering.obligation_optimal_colours_two_fcom_ssync model_two_fcom_ssync
      model_two_fcom_ssync_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged
    obligation_lb_Otaka2026TwoState_two_fcom_ssync_0_discharged

/-- **Non-vacuity in the generated model**: a uniform three-colour program meets the goal on
every instance, and a uniform one-colour program covers an instance of two distinct points. -/
theorem two_fcom_ssync_nonvacuousT :
    ClaimT model_two_fcom_ssync .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (u : model_two_fcom_ssync.Algo) (w : model_two_fcom_ssync.World),
      Covers model_two_fcom_ssync .finite 0 u w ∧ model_two_fcom_ssync.coloursAt u w = 1 ∧
        Function.Injective w.1.base.2.start := by
  refine ⟨TwoFcomSolves.obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged, ?_⟩
  obtain ⟨-, u, w, -, hc, hinj⟩ := two_fcom_ssync_nonvacuousT_program_lights
  obtain ⟨hcov, hcol⟩ := covers_lift axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync
    rfl u w
  exact ⟨u, liftWorld parts_two_fcom_ssync rfl u.1 w, hcov, hcol.trans hc, hinj⟩

/-- Algorithm 3 meets the goal on every instance of the generated model. -/
theorem fcomUniform_solves (w : model_two_fcom_ssync.World) :
    model_two_fcom_ssync.Solves fcomUniform w :=
  TwoFcomSolves.algorithmU_solves w

/-- **The class `L` has a solver** in the generated model: Algorithm 3. -/
theorem classL_met : model_two_fcom_ssync.ProgramsMet ClassL :=
  ⟨fcomUniform, fcomUniform_classL, ⟨w₀FcomSsync, trivial⟩, fun w _ => fcomUniform_solves w⟩

/-- **Row 38 bound to its source's class**, over the generated model. -/
theorem row38_classL :
    Claims.gathering.obligation_lb_Okumura2023External_two_fcom_ssync_1 model_two_fcom_ssync
      model_two_fcom_ssync_assumptions ClassL :=
  obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged ClassL

/-- **Row 38 is not vacuous in the class `L`**, over the generated model. -/
theorem row38_classL_nonvacuous :
    model_two_fcom_ssync.ProgramsMet ClassL ∧
      (∀ w, model_two_fcom_ssync.coloursAt fcomUniform w = 3) ∧
      ∃ (u : model_two_fcom_ssync.Algo) (w : model_two_fcom_ssync.World), ClassL u ∧
        Covers model_two_fcom_ssync .finite 0 u w ∧ model_two_fcom_ssync.coloursAt u w = 1 ∧
          Function.Injective w.1.base.2.start := by
  obtain ⟨-, -, -, w, -, -, -, hinj⟩ := row38_classL_nonvacuous_program_lights
  exact ⟨classL_met, fun _ => rfl, idleUniform, liftWorld parts_two_fcom_ssync rfl idleUniform.1 w,
    idleUniform_classL,
    ⟨trivial, trivial⟩, rfl, hinj⟩

end ArbitraryColours

end MobilityMatters.Survey.Gathering.TwoRobotNormalised
