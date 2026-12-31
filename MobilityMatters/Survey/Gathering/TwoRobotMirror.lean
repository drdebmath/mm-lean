module

public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFstaRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcomRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFsta
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFstaAsync
public import MobilityMatters.Formalization.Claims.Gathering.TwoFcom

@[expose] public section

/-!
# Two robots under mirror frames of one unit: Theorem 1 of Otaka et al. in the repaired models

The generated models of `two-fcom`, `two-fcom-rigid`, `two-fsta`, `two-fsta-rigid` and
`two-fsta-async` carry a **unit of distance** (`PlaneUnit`, 11 Nov 2026): `known` or `fixed`.
The normalised adversary of `TwoRobotNormalised` rescales every frame at every *Look*, so it is
not admitted there.  This file ports the adversary of Theorem 1 of [Otaka2026TwoState] ("3
colours of FCOM and FSTA robots are necessary ... with rigid movement, consistent chirality, and
a shared unit"): every frame has **scale `1`** and is a rotation, and the two robots' frames are
**mirror images** of each other (`mf p q`, `mf q p`): each robot sees itself at the origin and
the other robot at `(r, 0)`, `r` the distance between them.  So both robots see the same picture,
and a robot's view is a function of `r` and the colours (`ViewIsM`).

The adversary (`proof/plane-unit-distance-fix.md`, Session 2):
* **a certificate** `d > 0` (`CertAt`): every colour, seen by both robots at distance `d`, sends a
  robot to stay or to the other robot's point.  From two points at distance `d`, both with the
  initial colour, the FSYNC run has the robots stay or swap for ever (`cert_run`);
* **no certificate**: round `t` activates both robots when they would not meet, and otherwise
  the robot `t mod 2` alone (`adaptive_run`); with at most two colours a round in which neither
  choice is safe would be a certificate (`singles_safe`).

Both runs use frames of scale `1` (`frameM_scale`), so they are admitted under every unit of
distance, and every move reaches its destination (`travel = 1`), so they are admitted under rigid
and non-rigid movement.
-/

namespace MobilityMatters.Survey.Gathering.TwoRobotMirror

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering memoryOf_access)

/-! ## The axes -/

/-- The axes of the two-robot variants with a unit of distance `u`. -/
def axesU (mem : PlaneMemory) (mv : PlaneMovement) (sch : PlaneScheduler) (u : PlaneUnit)
    (kl : Bool := false) (tm : Bool := false) : PlaneAxes where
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
  unit := u
  keepLight := kl
  terminate := tm

theorem axes_two_fcom_eqU : axes_two_fcom = axesU .fcom (.nonRigid 1) .async .known false true :=
    rfl
theorem axes_two_fcom_rigid_eqU : axes_two_fcom_rigid = axesU .fcom .rigid .async .fixed true :=
    rfl
theorem axes_two_fsta_eqU : axes_two_fsta = axesU .fsta (.nonRigid 1) .ssync .known := rfl
theorem axes_two_fsta_rigid_eqU : axes_two_fsta_rigid = axesU .fsta .rigid .ssync .fixed := rfl
theorem axes_two_fsta_async_eqU :
    axes_two_fsta_async = axesU .fsta (.nonRigid 1) .async .fixed := rfl

/-! ## The mirror frame -/

/-- The point `(r, 0)`. -/
noncomputable def rE (r : ℝ) : P := !₂[r, 0]

theorem rr_symm (p q : P) : rr q p = rr p q := by
  unfold rr
  congr 1
  ring

/-- **The mirror frame** of a robot at `p` that sees a robot at `q ≠ p`: the frame `nf p q` with
the global unit: the robot at the origin, the other robot at `(r, 0)`. -/
noncomputable def mf (p q : P) (h : p ≠ q) : Frame :=
  { nf p q h with scale := 1, scale_pos := one_pos }

theorem mf_toLocal_self (p q : P) (h : p ≠ q) : (mf p q h).toLocal p = 0 := by
  ext k
  fin_cases k <;> simp [Frame.toLocal, mf, nf]

theorem mf_toLocal_other (p q : P) (h : p ≠ q) : (mf p q h).toLocal q = rE (rr p q) := by
  have hr := rr_pos h
  have hs := rr_sq p q
  ext k
  fin_cases k <;> simp [Frame.toLocal, mf, nf, dotProduct, Fin.sum_univ_two, rE]
  · field_simp
    nlinarith [hs]
  · field_simp
    ring

theorem mf_toGlobal_eq_other (p q : P) (h : p ≠ q) (D : P) :
    (mf p q h).toGlobal D = q ↔ D = rE (rr p q) := by
  constructor
  · intro hD
    have := congrArg (mf p q h).toLocal hD
    rwa [Frame.toLocal_toGlobal, mf_toLocal_other] at this
  · rintro rfl
    rw [← mf_toLocal_other p q h, Frame.toGlobal_toLocal]

theorem mf_toGlobal_eq_self (p q : P) (h : p ≠ q) (D : P) :
    (mf p q h).toGlobal D = p ↔ D = 0 := by
  constructor
  · intro hD
    have := congrArg (mf p q h).toLocal hD
    rwa [Frame.toLocal_toGlobal, mf_toLocal_self] at this
  · rintro rfl
    rw [← mf_toLocal_self p q h, Frame.toGlobal_toLocal]

/-- **The two mirror frames are point reflections of each other** through the midpoint. -/
theorem mf_swap (p q : P) (h : p ≠ q) (D : P) :
    (mf q p (Ne.symm h)).toGlobal D = (mf p q h).toGlobal (rE (rr p q) - D) := by
  have hr := rr_pos h
  have hs := rr_sq p q
  have hsym := rr_symm p q
  ext k
  fin_cases k <;>
    simp [Frame.toGlobal, mf, nf, rE, hsym, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring

/-- **Two active robots meet** exactly when their local destinations add up to `(r, 0)`. -/
theorem mf_collide (p q : P) (h : p ≠ q) (D₀ D₁ : P) :
    (mf p q h).toGlobal D₀ = (mf q p (Ne.symm h)).toGlobal D₁ ↔ D₀ + D₁ = rE (rr p q) := by
  rw [mf_swap p q h D₁]
  constructor
  · intro hc
    have := toGlobal_injective _ hc
    rw [this]; abel
  · intro hc
    rw [← hc]; congr 1; abel

/-- The frame the adversary gives a robot at `p` that sees a robot at `q`. -/
noncomputable def frameM (p q : P) : Frame := if h : p = q then idFrame p else mf p q h

theorem frameM_of_ne {p q : P} (h : p ≠ q) : frameM p q = mf p q h := by
  unfold frameM; rw [dif_neg h]

theorem frameM_scale (p q : P) : (frameM p q).scale = 1 := by
  unfold frameM
  split_ifs <;> rfl

/-! ## The engine under mirror frames -/

section Engine

variable {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
  (alg : PlaneAlgo (axesU mem mv sch u kl tm) 2)

/-- The configurations of the engine for the algorithm. -/
abbrev CfU := Configuration (PlaneAlgo.system (axesU mem mv sch u kl tm) alg)
  (planeState (axesU mem mv sch u kl tm).memory)

/-- The colours of the algorithm. -/
abbrev LtU := (PlaneAlgo.system (axesU mem mv sch u kl tm) alg).Light

/-- The distance between the two robots. -/
noncomputable def dist2 (c : CfU alg) : ℝ := rr (c 0).1.1 (c 1).1.1

/-- **One round of the engine with the plane's light** (11 Nov 2026): `Common.step`, except
that a robot whose program keeps its light (FCOM `Keep`, in a variant with `keepLight`) leaves
the light it shows, as the event runs do (`MobilityMatters.Assemble.PlaneEvents.stepW`, `planePaths`). -/
noncomputable abbrev stepU (A : Set (Fin 2)) (adv : PlaneAdv 2) (c : CfU alg) : CfU alg :=
  MobilityMatters.Assemble.PlaneEvents.stepW (PlaneAlgo.algorithm (axesU mem mv sch u kl tm) alg)
    (MobilityMatters.Assemble.PlaneEvents.planePaths (axesU mem mv sch u kl tm) alg) A adv c

/-- **The mirror adversary**: each robot sees itself at the origin and the other robot at
`(r, 0)`, with the global unit; every move reaches its destination. -/
noncomputable def advM (c : CfU alg) : PlaneAdv 2 :=
  ⟨fun i => frameM (c i).1.1 (c (oth i)).1.1, fun _ => 1⟩

variable (cv : ℝ → LtU alg → LtU alg →
  planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access alg.c 2)

/-- The view hypothesis: under the mirror adversary, the view of a robot is `cv` of the
distance, its own colour and the other robot's colour. -/
def ViewIsM : Prop :=
  ∀ c : CfU alg, (c 0).1.1 ≠ (c 1).1.1 → ∀ i,
    planeSnapshot.view (d := (axesU mem mv sch u kl tm).multiplicity.level) (c := alg.c) (n := 2)
      (axesU mem mv sch u kl tm).memory.access
      ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c) (fun j => (c j).1) i)
      = cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2

/-- The local destination of a robot at distance `r` with colours `a` (own) and `b` (other). -/
noncomputable def Dst (r : ℝ) (a b : LtU alg) : P := (alg.compute (cv r a b)).2.2

/-- The colour a robot of colour `a` that sees colour `b` at distance `r` leaves: the computed
colour, or `a` itself when the program keeps its light in a variant with `Keep`. -/
noncomputable def ColU (r : ℝ) (a b : LtU alg) : LtU alg :=
  if kl && alg.keep (cv r a b) then a else (alg.compute (cv r a b)).2.1

theorem oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> decide

theorem pos_ne_oth (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    (c i).1.1 ≠ (c (oth i)).1.1 := by
  fin_cases i
  · exact hne
  · exact Ne.symm hne

theorem rr_oth (c : CfU alg) (i : Fin 2) : rr (c i).1.1 (c (oth i)).1.1 = dist2 alg c := by
  fin_cases i
  · rfl
  · exact rr_symm _ _

/-- One round of an active robot under the mirror adversary. -/
theorem stepM_active (hv : ViewIsM alg cv) (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    stepU alg
        A (advM alg c) c i =
      (((mf (c i).1.1 (c (oth i)).1.1 (pos_ne_oth alg c hne i)).toGlobal
          (alg.compute (cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2)).2.2,
        ColU alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2),
        (alg.compute (cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2)).1) := by
  have h := hv c hne i
  have hc : (PlaneAlgo.algorithm (axesU mem mv sch u kl tm) alg).compute (c i).2
      ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c) (fun j => (c j).1) i) =
      alg.compute (cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2) := by
    show alg.compute (planeSnapshot.view (d := (axesU mem mv sch u kl tm).multiplicity.level)
        (c := alg.c) (n := 2) (axesU mem mv sch u kl tm).memory.access
        ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c)
          (fun j => (c j).1) i)) = _
    rw [h]
  have hw : (MobilityMatters.Assemble.PlaneEvents.planePaths (axesU mem mv sch u kl tm) alg).write
      ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c) (fun j => (c j).1) i)
      (c i).1.2 ((PlaneAlgo.algorithm (axesU mem mv sch u kl tm) alg).compute (c i).2
        ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c)
          (fun j => (c j).1) i)).2.1 = ColU alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2 := by
    rw [hc]
    show (if kl && alg.keep (planeSnapshot.view (d := (axesU mem mv sch u kl tm).multiplicity.level)
        (c := alg.c) (n := 2) (axesU mem mv sch u kl tm).memory.access
        ((PlaneAlgo.system (axesU mem mv sch u kl tm) alg).look (advM alg c)
          (fun j => (c j).1) i)) then _ else _) = _
    rw [h]; rfl
  simp only [stepU, MobilityMatters.Assemble.PlaneEvents.stepW, if_pos hi, MobilityMatters.Assemble.PlaneEvents.outAt, MobilityMatters.Assemble.PlaneEvents.lightAt]
  rw [hw, hc]
  have hm := planeMove_travel_one (axesU mem mv sch u kl tm).movement (advM alg c)
    (fun j => (c j).1) i (alg.compute (cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2)).2.2 rfl
  have hF : (advM alg c).frames i = mf (c i).1.1 (c (oth i)).1.1 (pos_ne_oth alg c hne i) :=
    frameM_of_ne _
  rw [hF] at hm
  exact congrArg (fun x => ((x, _), _)) hm

theorem stepM_inactive (c : CfU alg) (A : Set (Fin 2)) (i : Fin 2) (hi : i ∉ A) :
    stepU alg
        A (advM alg c) c i = c i := by
  simp only [stepU, MobilityMatters.Assemble.PlaneEvents.stepW, if_neg hi]

/-- The new position of an active robot. -/
theorem stepM_pos (hv : ViewIsM alg cv) (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    (stepU alg A (advM alg c) c i).1.1 =
      (mf (c i).1.1 (c (oth i)).1.1 (pos_ne_oth alg c hne i)).toGlobal
        (Dst alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2) := by
  rw [stepM_active alg cv hv c hne A i hi]; rfl

/-- The new colour of an active robot. -/
theorem stepM_col (hv : ViewIsM alg cv) (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    (stepU alg A (advM alg c) c i).1.2 =
      ColU alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2 := by
  rw [stepM_active alg cv hv c hne A i hi]

/-- **Both robots active**: they stay apart unless their destinations add up to `(r, 0)`. -/
theorem stepM_both_apart (hv : ViewIsM alg cv) (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (hs : Dst alg cv (dist2 alg c) (c 0).1.2 (c 1).1.2 +
      Dst alg cv (dist2 alg c) (c 1).1.2 (c 0).1.2 ≠ rE (dist2 alg c)) :
    (stepU alg Set.univ (advM alg c) c 0).1.1 ≠
      (stepU alg Set.univ (advM alg c) c 1).1.1 := by
  rw [stepM_pos alg cv hv c hne _ 0 (Set.mem_univ _), stepM_pos alg cv hv c hne _ 1 (Set.mem_univ _)]
  intro h
  exact hs ((mf_collide (c 0).1.1 (c 1).1.1 hne _ _).1 h)

/-- **One robot active**: it stays apart unless its destination is `(r, 0)`. -/
theorem stepM_single_apart (hv : ViewIsM alg cv) (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (i : Fin 2) (hs : Dst alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2 ≠ rE (dist2 alg c)) :
    (stepU alg {i} (advM alg c) c 0).1.1 ≠
      (stepU alg {i} (advM alg c) c 1).1.1 := by
  have key : (stepU alg {i} (advM alg c) c i).1.1 ≠
      (c (oth i)).1.1 := by
    rw [stepM_pos alg cv hv c hne _ i (Set.mem_singleton i)]
    intro h
    have h' := (mf_toGlobal_eq_other _ _ _ _).1 h
    rw [rr_oth] at h'
    exact hs h'
  have hoth := stepM_inactive alg c {i} (oth i) (by simpa using oth_ne i)
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · intro h; apply key; rw [h]; exact congrArg (fun x => x.1.1) hoth
  · intro h; apply key; rw [← h]; exact congrArg (fun x => x.1.1) hoth

end Engine

/-! ## The views under the mirror adversary -/

theorem frameM_self_other {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    {u : PlaneUnit} {kl tm : Bool} {alg : PlaneAlgo (axesU mem mv sch u kl tm) 2} (c : CfU alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    (frameM (c i).1.1 (c (oth i)).1.1).toLocal (c i).1.1 = 0 ∧
      (frameM (c i).1.1 (c (oth i)).1.1).toLocal (c (oth i)).1.1 = rE (dist2 alg c) := by
  rw [frameM_of_ne (pos_ne_oth alg c hne i)]
  refine ⟨mf_toLocal_self _ _ _, ?_⟩
  exact (mf_toLocal_other _ _ _).trans (congrArg rE (rr_oth alg c i))

section Fcom

variable {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
  (alg : PlaneAlgo (axesU .fcom mv sch u kl tm) 2)

/-- The FCOM view under the mirror adversary: the robot at the origin, the other robot at
`(r, 0)` with its colour. -/
noncomputable def cvFcomM (r : ℝ) (_a b : LtU alg) :
    planeView (axesU .fcom mv sch u kl tm).multiplicity.level (axesU .fcom mv sch u kl tm).memory.access
      alg.c 2 :=
  (⟨0, Multiplicity.observe .none (0 ::ₘ {rE r}), none,
    Multiplicity.observe .none {(rE r, b)}⟩ : LightView .none (Fin alg.c) 2)

theorem view_fcomM : ViewIsM alg (cvFcomM alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameM_self_other c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advM alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited ((advM alg c).frames i)
        (fun j => (c j).1.1) i), none,
      Multiplicity.observe .none (visibleColoredRobots .unlimited ((advM alg c).frames i)
        (fun j => (c j).1.1) (fun j => (c j).1.2) i)⟩ : LightView .none (Fin alg.c) 2) = _
  simp only [visiblePositions, visibleColoredRobots, advM, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

end Fcom

section Fsta

variable {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
  (alg : PlaneAlgo (axesU .fsta mv sch u kl tm) 2)

/-- The FSTA view under the mirror adversary: the robot at the origin, the other robot at
`(r, 0)`, its own colour. -/
noncomputable def cvFstaM (r : ℝ) (a _b : LtU alg) :
    planeView (axesU .fsta mv sch u kl tm).multiplicity.level (axesU .fsta mv sch u kl tm).memory.access
      alg.c 2 :=
  (⟨0, Multiplicity.observe .none (0 ::ₘ {rE r}), some a,
    Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ : LightView .none (Fin alg.c) 2)

theorem view_fstaM : ViewIsM alg (cvFstaM alg) := by
  intro c hne i
  obtain ⟨h1, h2⟩ := frameM_self_other c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advM alg c).frames i).toLocal (c i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited ((advM alg c).frames i)
        (fun j => (c j).1.1) i), some (c i).1.2,
      Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ :
        LightView .none (Fin alg.c) 2) = _
  simp only [visiblePositions, advM, h1, hvr, Finset.singleton_val,
    Multiset.map_singleton, h2]
  rfl

end Fsta

/-! ## The two runs of the adversary -/

theorem rE_ne_zero {r : ℝ} (h : r ≠ 0) : rE r ≠ 0 := by
  intro h'
  have := congrArg (fun v : P => v 0) h'
  simp [rE] at this
  exact h this

theorem rr_zero_rE {d : ℝ} (hd : 0 < d) : rr 0 (rE d) = d := by
  simp [rr, rE, Real.sqrt_sq hd.le]

theorem rr_rE_zero {d : ℝ} (hd : 0 < d) : rr (rE d) 0 = d := by
  rw [rr_symm]; exact rr_zero_rE hd

section Runs

variable {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
  (alg : PlaneAlgo (axesU mem mv sch u kl tm) 2)
  (cv : ℝ → LtU alg → LtU alg →
    planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access alg.c 2)

/-- **A certificate** at the distance `r`: every colour, seen by both robots, sends a robot to
stay or to the other robot's point. -/
def CertAt (r : ℝ) : Prop := ∀ a : LtU alg, Dst alg cv r a a = 0 ∨ Dst alg cv r a a = rE r

/-- The destination depends on one colour only: the other's (FCOM) or the robot's own (FSTA). -/
def OneColour : Prop :=
  (∀ r a a' b, Dst alg cv r a b = Dst alg cv r a' b) ∨
    (∀ r a b b', Dst alg cv r a b = Dst alg cv r a b')

/-- At most two colours. -/
def TwoColours : Prop := ∀ x y z : LtU alg, x ≠ y → z = x ∨ z = y

/-- **A robot that hits while the other stays makes a certificate** (at most two colours). -/
theorem cert_of_unsafe (hdep : OneColour alg cv) (hcard : TwoColours alg) {r : ℝ} (hr : r ≠ 0)
    {x y : LtU alg} (hx : Dst alg cv r x y = rE r) (hy : Dst alg cv r y x = 0) :
    CertAt alg cv r := by
  have hE := rE_ne_zero hr
  have hxy : x ≠ y := by
    rintro rfl
    exact hE (hx.symm.trans hy)
  intro a
  rcases hcard x y a hxy with rfl | rfl
  · rcases hdep with h | h
    · left; rw [h r a y a]; exact hy
    · right; rw [h r a a y]; exact hx
  · rcases hdep with h | h
    · right; rw [h r a x a]; exact hx
    · left; rw [h r a a x]; exact hy

/-- **Without a certificate, a round in which both robots would meet is safe for each robot
alone.** -/
theorem singles_safe (hdep : OneColour alg cv) (hcard : TwoColours alg)
    (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (hnc : ¬ CertAt alg cv (dist2 alg c))
    (hb : Dst alg cv (dist2 alg c) (c 0).1.2 (c 1).1.2 +
      Dst alg cv (dist2 alg c) (c 1).1.2 (c 0).1.2 = rE (dist2 alg c)) (i : Fin 2) :
    Dst alg cv (dist2 alg c) (c i).1.2 (c (oth i)).1.2 ≠ rE (dist2 alg c) := by
  have hr : dist2 alg c ≠ 0 := (rr_pos hne).ne'
  intro hi
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi2 with rfl | rfl
  · have h1 : Dst alg cv (dist2 alg c) (c 1).1.2 (c 0).1.2 = 0 := by
      have hi' : Dst alg cv (dist2 alg c) (c 0).1.2 (c 1).1.2 = rE (dist2 alg c) := hi
      rw [hi'] at hb
      exact left_eq_add.mp hb.symm
    exact hnc (cert_of_unsafe alg cv hdep hcard hr hi h1)
  · have h0 : Dst alg cv (dist2 alg c) (c 0).1.2 (c 1).1.2 = 0 := by
      have hi' : Dst alg cv (dist2 alg c) (c 1).1.2 (c 0).1.2 = rE (dist2 alg c) := hi
      rw [hi'] at hb
      exact right_eq_add.mp hb.symm
    exact hnc (cert_of_unsafe alg cv hdep hcard hr hi h0)

/-- The robot of the single rounds at time `t`. -/
def par (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

theorem par_succ_ne (t : ℕ) : par (t + 1) ≠ par t := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [if_neg (by omega), if_pos h]; decide
  · rw [if_pos (by omega), if_neg (by omega)]; decide

/-- The robots of round `t` of the adaptive run: both, unless they would meet; then one. -/
noncomputable def actA (t : ℕ) (c : CfU alg) : Set (Fin 2) :=
  if Dst alg cv (dist2 alg c) (c 0).1.2 (c 1).1.2 +
      Dst alg cv (dist2 alg c) (c 1).1.2 (c 0).1.2 ≠ rE (dist2 alg c) then Set.univ
  else {par t}

/-- The configurations of the adaptive run. -/
noncomputable def confA (c0 : CfU alg) : ℕ → CfU alg
  | 0 => c0
  | t + 1 => stepU alg (actA alg cv t (confA c0 t))
      (advM alg (confA c0 t)) (confA c0 t)

/-- **Without a certificate the adaptive run keeps the robots apart.** -/
theorem confA_apart (hv : ViewIsM alg cv) (hdep : OneColour alg cv) (hcard : TwoColours alg)
    (hnc : ∀ r, 0 < r → ¬ CertAt alg cv r) (c0 : CfU alg) (h0 : (c0 0).1.1 ≠ (c0 1).1.1) :
    ∀ t, (confA alg cv c0 t 0).1.1 ≠ (confA alg cv c0 t 1).1.1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    set c := confA alg cv c0 t with hc
    show (stepU alg (actA alg cv t c) (advM alg c) c 0).1.1 ≠
      (stepU alg (actA alg cv t c) (advM alg c) c 1).1.1
    unfold actA
    split_ifs with hb
    · exact stepM_both_apart alg cv hv c ih hb
    · push Not at hb
      exact stepM_single_apart alg cv hv c ih (par t)
        (singles_safe alg cv hdep hcard c ih (hnc _ (rr_pos ih)) hb (par t))

/-- **The adaptive run is fair**: a robot not active at `t` is active at `t + 1`. -/
theorem actA_fair (c0 : CfU alg) (a : Fin 2) (t : ℕ) :
    a ∈ actA alg cv t (confA alg cv c0 t) ∨ a ∈ actA alg cv (t + 1) (confA alg cv c0 (t + 1)) := by
  by_cases h : a ∈ actA alg cv t (confA alg cv c0 t)
  · exact Or.inl h
  · right
    have hpt : a ≠ par t := by
      intro hpa
      apply h
      unfold actA
      split_ifs
      · trivial
      · exact hpa
    unfold actA
    split_ifs
    · trivial
    · show a = par (t + 1)
      have h1 := par_succ_ne t
      revert hpt h1
      generalize par t = x
      generalize par (t + 1) = y
      intro h1 h2
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all

theorem actA_nonempty (t : ℕ) (c : CfU alg) : (actA alg cv t c).Nonempty := by
  unfold actA
  split_ifs
  · exact ⟨0, trivial⟩
  · exact ⟨par t, rfl⟩

/-- The adaptive run as an execution. -/
noncomputable def exA (c0 : CfU alg) :
    MobilityMatters.Assemble.PlaneEvents.WExecution (PlaneAlgo.system (axesU mem mv sch u kl tm) alg)
      (PlaneAlgo.algorithm (axesU mem mv sch u kl tm) alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths (axesU mem mv sch u kl tm) alg) :=
  { conf := confA alg cv c0
    sched := fun t => actA alg cv t (confA alg cv c0 t)
    adv := fun t => advM alg (confA alg cv c0 t)
    step_eq := fun _ => rfl }

/-- The FSYNC run of the mirror adversary. -/
noncomputable def confC (c0 : CfU alg) : ℕ → CfU alg
  | 0 => c0
  | t + 1 => stepU alg Set.univ
      (advM alg (confC c0 t)) (confC c0 t)

/-- The invariant of the certificate run: the two points `0` and `(d, 0)`, equal colours. -/
def InvC (d : ℝ) (c : CfU alg) : Prop :=
  (((c 0).1.1 = (0 : P) ∧ (c 1).1.1 = rE d) ∨ ((c 0).1.1 = rE d ∧ (c 1).1.1 = (0 : P))) ∧
    (c 0).1.2 = (c 1).1.2

theorem InvC.ne {d : ℝ} (hd : 0 < d) {c : CfU alg} (h : InvC alg d c) :
    (c 0).1.1 ≠ (c 1).1.1 := by
  have hE := rE_ne_zero hd.ne'
  rcases h.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact hE.symm
  · rw [h0, h1]; exact hE

theorem InvC.dist {d : ℝ} (hd : 0 < d) {c : CfU alg} (h : InvC alg d c) : dist2 alg c = d := by
  unfold dist2
  rcases h.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact rr_zero_rE hd
  · rw [h0, h1]; exact rr_rE_zero hd

/-- **One FSYNC round keeps the certificate invariant**: both robots stay or both swap. -/
theorem invC_step (hv : ViewIsM alg cv) {d : ℝ} (hd : 0 < d) (hcert : CertAt alg cv d)
    (c : CfU alg) (h : InvC alg d c) :
    InvC alg d (stepU alg Set.univ (advM alg c) c) := by
  have hne := h.ne alg hd
  have hdist := h.dist alg hd
  have hcol : ∀ i, (c i).1.2 = (c 0).1.2 ∧ (c (oth i)).1.2 = (c 0).1.2 := by
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact ⟨rfl, h.2.symm⟩
    · exact ⟨h.2.symm, rfl⟩
  have hpos : ∀ i, (stepU alg Set.univ (advM alg c) c i).1.1 =
      (mf (c i).1.1 (c (oth i)).1.1 (pos_ne_oth alg c hne i)).toGlobal
        (Dst alg cv d (c 0).1.2 (c 0).1.2) := by
    intro i
    rw [stepM_pos alg cv hv c hne _ i (Set.mem_univ _), hdist, (hcol i).1, (hcol i).2]
  have hcl : ∀ i, (stepU alg Set.univ (advM alg c) c i).1.2 =
      ColU alg cv d (c 0).1.2 (c 0).1.2 := by
    intro i
    rw [stepM_col alg cv hv c hne _ i (Set.mem_univ _), hdist, (hcol i).1, (hcol i).2]
  refine ⟨?_, (hcl 0).trans (hcl 1).symm⟩
  rcases hcert (c 0).1.2 with h0 | h1
  · have hs : ∀ i, (stepU alg Set.univ (advM alg c) c i).1.1 =
        (c i).1.1 := fun i => by
      rw [hpos i, h0]; exact (mf_toGlobal_eq_self _ _ _ _).2 rfl
    rw [hs 0, hs 1]; exact h.1
  · have hs : ∀ i, (stepU alg Set.univ (advM alg c) c i).1.1 =
        (c (oth i)).1.1 := fun i => by
      rw [hpos i, h1]
      refine (mf_toGlobal_eq_other _ _ _ _).2 ?_
      rw [rr_oth, hdist]
    rw [hs 0, hs 1]
    rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨b, a⟩

/-- The certificate run as an execution. -/
noncomputable def exC (c0 : CfU alg) :
    MobilityMatters.Assemble.PlaneEvents.WExecution (PlaneAlgo.system (axesU mem mv sch u kl tm) alg)
      (PlaneAlgo.algorithm (axesU mem mv sch u kl tm) alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths (axesU mem mv sch u kl tm) alg) :=
  { conf := confC alg c0
    sched := fun _ => Set.univ
    adv := fun t => advM alg (confC alg c0 t)
    step_eq := fun _ => rfl }

theorem confC_inv (hv : ViewIsM alg cv) {d : ℝ} (hd : 0 < d) (hcert : CertAt alg cv d)
    (c0 : CfU alg) (h0 : InvC alg d c0) : ∀ t, InvC alg d (confC alg c0 t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact invC_step alg cv hv hd hcert _ ih

end Runs

/-! ## The algorithm is defeated -/

section Defeat

variable {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}

/-- **A never-gathering fair run with frames of the global unit defeats a program** (SSYNC
directly; ASYNC through the event run that a fair round run is).  The round runs write the
plane's light (`WExecution`: a colour the program keeps stays, 11 Nov 2026); the variant has no
termination (`tm = false`: the round runs would activate a terminated robot), and the SSYNC
model has no `Keep` (`kl = false`). -/
theorem not_solves_of_exec (goal : PlaneGoal) (hg : goal.family = .gathering)
    (hsch : sch = .ssync ∨ sch = .async) (hkl : sch = .ssync → kl = false) (htm : tm = false)
    (prog : PlaneProgram (axesU mem mv sch u kl tm) 2)
    (hadm : (partsOf (axesU mem mv sch u kl tm) goal).Admissible (axesU mem mv sch u kl tm) goal
        prog) (inst : PlaneInstance 2)
    (hwf : (partsOf (axesU mem mv sch u kl tm) goal).WellFormed (axesU mem mv sch u kl tm)
        goal ⟨2, inst⟩)
    (ex : MobilityMatters.Assemble.PlaneEvents.WExecution (PlaneAlgo.system (axesU mem mv sch u kl tm) (prog.at inst.pattern))
      (PlaneAlgo.algorithm (axesU mem mv sch u kl tm) (prog.at inst.pattern))
      (MobilityMatters.Assemble.PlaneEvents.planePaths (axesU mem mv sch u kl tm) (prog.at inst.pattern)))
    (h0 : ex.conf 0 = PlaneInstance.initialConf (axesU mem mv sch u kl tm) (prog.at inst.pattern) rfl inst)
    (hne : ∀ t, (ex.conf t 0).1.1 ≠ (ex.conf t 1).1.1)
    (hnon : ∀ t, (ex.sched t).Nonempty) (hfair : ex.sched.Fair)
    (hsc : ∀ t i, ((show PlaneAdv 2 from ex.adv t).frames i).scale = 1) :
    ¬ (compose (axesU mem mv sch u kl tm) goal (partsOf (axesU mem mv sch u kl tm) goal)).Solves
        ⟨2, prog, hadm⟩ ⟨⟨2, inst⟩, hwf⟩ := by
  intro hS
  have hres : gatheringHolds (fun t i => (ex.conf t i).1.1) := by
    rcases hsch with rfl | rfl
    · have hev : ¬ ((partsOf (axesU mem mv .ssync u kl tm) goal).readings
          (axesU mem mv .ssync u kl tm) goal).events := fun h => by cases h.1
      have hsol := ((solves_iff_runs _ hev _ _).1 hS).2
      let ex' := ex.toExec (MobilityMatters.Assemble.PlaneEvents.planePaths_plain
        (PlaneAlgo.noKeep_of_axes _ (show (axesU mem mv .ssync u kl tm).keepLight = false
          from hkl rfl)))
      have hsched : ((partsOf (axesU mem mv .ssync u kl tm) goal).readings
          (axesU mem mv .ssync u kl tm) goal).sched _ _ ex'.toRun := ⟨hnon, hfair⟩
      have := hsol rfl ex'.toRun ⟨h0, hsched,
        Parts.frames_of_one _ (fun t i => Subgroup.mem_top _) (fun t i => hsc t i),
        (Parts.none_holdsRun (partsOf (axesU mem mv .ssync u kl tm) goal) ex'.toRun rfl).2
          ex'.noFaults⟩
      exact (Parts.gathering_goalRun_none (partsOf (axesU mem mv .ssync u kl tm) goal) ex'.toRun _
        (goalOf_gathering hg) rfl).1 this
    · have hev : ((partsOf (axesU mem mv .async u kl tm) goal).readings
          (axesU mem mv .async u kl tm) goal).events := ⟨rfl, rfl⟩
      obtain ⟨-, hs⟩ := hS
      simp only [hev, ↓reduceIte] at hs
      exact Parts.events_solves_gathers_wround (partsOf (axesU mem mv .async u kl tm) goal)
        (by norm_num) rfl (goalOf_gathering hg)
        (PlaneAlgo.noHalt_of_axes _ (show (axesU mem mv .async u kl tm).terminate = false
          from htm)) hs rfl ex h0 hfair
        (PlaneUnit.withUnit_intro (fun t i => Subgroup.mem_top _)
          (PlaneUnit.holds_of_one _ (fun t i => hsc t i)))
  simp only [gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hres
  obtain ⟨T', p, hp⟩ := hres
  exact hne T' ((hp T' le_rfl 0).trans (hp T' le_rfl 1).symm)

theorem advM_scale {alg : PlaneAlgo (axesU mem mv sch u kl tm) 2} (c : CfU alg) (i : Fin 2) :
    ((advM alg c).frames i).scale = 1 := frameM_scale _ _

/-- The start the adversary chooses: the two points `0` and `(d, 0)`, `d` a certificate if
there is one, `d = 1` otherwise. -/
noncomputable def startM (alg : PlaneAlgo (axesU mem mv sch u kl tm) 2)
    (cv : ℝ → LtU alg → LtU alg →
      planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access
        alg.c 2) : Config 2 :=
  if h : ∃ d, 0 < d ∧ CertAt alg cv d then ![0, rE h.choose] else ![0, rE 1]

/-- The instance of the adversary (no pattern: gathering). -/
noncomputable def instM (alg : PlaneAlgo (axesU mem mv sch u kl tm) 2)
    (cv : ℝ → LtU alg → LtU alg →
      planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access
        alg.c 2) : PlaneInstance 2 := ⟨startM alg cv, 0⟩

theorem wf_instM (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (alg : PlaneAlgo (axesU mem mv sch u kl tm) 2)
    (cv : ℝ → LtU alg → LtU alg →
      planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access
        alg.c 2) :
    (partsOf (axesU mem mv sch u kl tm) goal).WellFormed (axesU mem mv sch u kl tm) goal ⟨2,
        instM alg cv⟩ :=
  ⟨by rw [ht]; rfl, trivial, by
    show (goalOf goal).start _ _ _
    rw [goalOf_gathering hg]
    simp [Assumptions.Family.Gathering.Goal.meaning, axesU]⟩

/-- **Theorem 1 of [Otaka2026TwoState], in the models with a unit of distance**: a program with
at most two colours whose destination reads one colour only (FCOM or FSTA) does not gather two
robots from the adversary's start, under SSYNC or ASYNC, rigid or non-rigid moves, any unit. -/
theorem mirror_not_solves (goal : PlaneGoal) (hg : goal.family = .gathering)
    (ht : goal.team = .two) (hsch : sch = .ssync ∨ sch = .async)
    (hkl : sch = .ssync → kl = false) (htm : tm = false)
    (prog : PlaneProgram (axesU mem mv sch u kl tm) 2) (hadm : (partsOf (axesU mem mv sch u kl tm)
        goal).Admissible (axesU mem mv sch u kl tm) goal prog)
    (cv : ℝ → LtU (prog.at 0) → LtU (prog.at 0) →
      planeView (axesU mem mv sch u kl tm).multiplicity.level (axesU mem mv sch u kl tm).memory.access
        (prog.at 0).c 2)
    (hv : ViewIsM (prog.at 0) cv) (hdep : OneColour (prog.at 0) cv)
    (hcard : TwoColours (prog.at 0)) :
    ¬ (compose (axesU mem mv sch u kl tm) goal (partsOf (axesU mem mv sch u kl tm) goal)).Solves
        ⟨2, prog, hadm⟩
      ⟨⟨2, instM (prog.at 0) cv⟩, wf_instM goal hg ht (prog.at 0) cv⟩ := by
  let c0 : CfU (prog.at 0) := PlaneInstance.initialConf (axesU mem mv sch u kl tm) (prog.at 0) rfl (instM (prog.at 0) cv)
  by_cases hc : ∃ d, 0 < d ∧ CertAt (prog.at 0) cv d
  · have hd := hc.choose_spec.1
    have hcert := hc.choose_spec.2
    have hst : startM (prog.at 0) cv = ![0, rE hc.choose] := dif_pos hc
    have hinv : InvC (prog.at 0) hc.choose c0 := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · show startM (prog.at 0) cv 0 = 0
        rw [hst]; rfl
      · show startM (prog.at 0) cv 1 = rE hc.choose
        rw [hst]; rfl
    have hinvT := confC_inv (prog.at 0) cv hv hd hcert c0 hinv
    exact not_solves_of_exec goal hg hsch hkl htm prog hadm (instM (prog.at 0) cv) _ (exC (prog.at 0) c0) rfl
      (fun t => (hinvT t).ne (prog.at 0) hd) (fun _ => ⟨0, trivial⟩) (fun _ t => ⟨t, le_rfl, trivial⟩)
      (fun t i => advM_scale _ i)
  · have hnc : ∀ r, 0 < r → ¬ CertAt (prog.at 0) cv r := fun r hr h => hc ⟨r, hr, h⟩
    have hst : startM (prog.at 0) cv = ![0, rE 1] := dif_neg hc
    have h0 : (c0 0).1.1 ≠ (c0 1).1.1 := by
      show startM (prog.at 0) cv 0 ≠ startM (prog.at 0) cv 1
      rw [hst]
      exact (rE_ne_zero one_ne_zero).symm
    refine not_solves_of_exec goal hg hsch hkl htm prog hadm (instM (prog.at 0) cv) _ (exA (prog.at 0) cv c0) rfl
      (confA_apart (prog.at 0) cv hv hdep hcard hnc c0 h0) (fun t => actA_nonempty (prog.at 0) cv t _) ?_
      (fun t i => advM_scale _ i)
    intro a t
    rcases actA_fair (prog.at 0) cv c0 a t with h | h
    · exact ⟨t, le_rfl, h⟩
    · exact ⟨t + 1, Nat.le_succ t, h⟩

end Defeat

/-! ## The lower bounds over the models with a unit -/

theorem two_colours_fin {c : ℕ} (hc : c ≤ 2) : ∀ x y z : Fin c, x ≠ y → z = x ∨ z = y := by
  intro x y z hxy
  have := x.isLt; have := y.isLt; have := z.isLt
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_ge z.val 1 with h | h
  · rcases Nat.lt_or_ge x.val 1 with h' | h'
    · left; exact Fin.ext (by omega)
    · right; exact Fin.ext (by omega)
  · rcases Nat.lt_or_ge x.val 1 with h' | h'
    · right; exact Fin.ext (by omega)
    · left; exact Fin.ext (by omega)

/-- **Two FCOM colours do not suffice**, in every two-robot FCOM model with a unit of distance
(Theorem 1 of [Otaka2026TwoState]); the uniform `QuestionOn` of the survey's lower bound. -/
theorem fcom_questionU {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
    (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (hsch : sch = .ssync ∨ sch = .async) (hkl : sch = .ssync → kl = false) (htm : tm = false) :
    QuestionOn (compose (axesU .fcom mv sch u kl tm) goal (partsOf (axesU .fcom mv sch u kl tm)
        goal)) (fun _ => True) Bound.finite
      (Bound.atMost fun _ => 2) Bound.finite Bound.finite := by
  rintro ⟨⟨k, prog, hadm⟩, -, hc, -, -, ⟨w, -, -⟩, hall⟩
  have hk : k = 2 := by have := hadm.2.2; rw [ht] at this; exact this
  subst hk
  have hcle : prog.c ≤ 2 := hc w
  exact mirror_not_solves goal hg ht hsch hkl htm prog hadm (cvFcomM (prog.at 0)) (view_fcomM _)
    (Or.inl fun _ _ _ _ => rfl) (two_colours_fin hcle)
    (hall ⟨⟨2, instM (prog.at 0) (cvFcomM (prog.at 0))⟩, wf_instM goal hg ht _ _⟩ rfl trivial)

/-- **Two FSTA colours do not suffice**, in every two-robot FSTA model with a unit of distance
(Theorem 1 of [Otaka2026TwoState]). -/
theorem fsta_questionU {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {kl tm : Bool}
    (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (hsch : sch = .ssync ∨ sch = .async) (hkl : sch = .ssync → kl = false) (htm : tm = false) :
    QuestionOn (compose (axesU .fsta mv sch u kl tm) goal (partsOf (axesU .fsta mv sch u kl tm)
        goal)) (fun _ => True) Bound.finite
      (Bound.atMost fun _ => 2) Bound.finite Bound.finite := by
  rintro ⟨⟨k, prog, hadm⟩, -, hc, -, -, ⟨w, -, -⟩, hall⟩
  have hk : k = 2 := by have := hadm.2.2; rw [ht] at this; exact this
  subst hk
  have hcle : prog.c ≤ 2 := hc w
  exact mirror_not_solves goal hg ht hsch hkl htm prog hadm (cvFstaM (prog.at 0)) (view_fstaM _)
    (Or.inr fun _ _ _ _ => rfl) (two_colours_fin hcle)
    (hall ⟨⟨2, instM (prog.at 0) (cvFstaM (prog.at 0))⟩, wf_instM goal hg ht _ _⟩ rfl trivial)

/-! ## The rows -/

/-- **Row `obligation_lb_Otaka2026TwoState_two_fcom_0`, in the model without termination**
(ASYNC, non-rigid, `δ` known; 11 Nov 2026).  The generated model of `two-fcom` routes
**termination** (`axes_two_fcom.terminate`, [Flocchini2016Constant] Algorithm 5), and this
proof does not cover programs that terminate: its adversary runs fair rounds, in which a
terminated robot would still be activated.  (An earlier note here claimed that a terminating
two-colour program gathers against every such adversary; that was wrong, and the row itself is
proved in `TwoFcomTerminate.lean`.)  So the
row is not discharged in its generated model; this is the statement for the same variant read
without termination (the model before 11 Nov 2026), [Otaka2026TwoState]'s own model. -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_0_noTerminate :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_0
      (composeT (axesU .fcom (.nonRigid 1) .async .known) goal_two_fcom (partsOf (axesU .fcom
          (.nonRigid 1) .async .known) goal_two_fcom) (memoryOf_access _)) (by decide) :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fcom_questionU (mv := .nonRigid 1) (sch := .async) (u := .known) goal_two_fcom rfl rfl
        (Or.inr rfl) (fun h => absurd h (by decide)) rfl))

/-- **Row `obligation_lb_Otaka2026TwoState_two_fcom_rigid_0`** (ASYNC, rigid, fixed unit; the
programs may **keep** their light, `axes_two_fcom_rigid.keepLight`, 11 Nov 2026: the adversary's
rounds write the plane's light, `stepU`). -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_rigid_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_rigid_0 model_two_fcom_rigid
      model_two_fcom_rigid_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fcom_questionU (mv := .rigid) (sch := .async) (u := .fixed) (kl := true) (tm := false)
        goal_two_fcom_rigid rfl rfl (Or.inr rfl) (fun h => absurd h (by decide)) rfl))

/-- **Row `obligation_lb_Otaka2026TwoState_two_fsta_0`** (SSYNC, non-rigid, `δ` known). -/
theorem obligation_lb_Otaka2026TwoState_two_fsta_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fsta_0 model_two_fsta
      model_two_fsta_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fsta_questionU (mv := .nonRigid 1) (sch := .ssync) (u := .known) goal_two_fsta rfl rfl
        (Or.inl rfl) (fun _ => rfl) rfl))

/-- **Row `obligation_lb_Otaka2026TwoState_two_fsta_rigid_0`** (SSYNC, rigid, fixed unit). -/
theorem obligation_lb_Otaka2026TwoState_two_fsta_rigid_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fsta_rigid_0 model_two_fsta_rigid
      model_two_fsta_rigid_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fsta_questionU (mv := .rigid) (sch := .ssync) (u := .fixed) goal_two_fsta_rigid rfl rfl
        (Or.inl rfl) (fun _ => rfl) rfl))

/-- **Row `obligation_lb_Otaka2026TwoState_two_fsta_async_0`** (ASYNC, non-rigid, fixed unit). -/
theorem obligation_lb_Otaka2026TwoState_two_fsta_async_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fsta_async_0 model_two_fsta_async
      model_two_fsta_async_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fsta_questionU (mv := .nonRigid 1) (sch := .async) (u := .fixed) goal_two_fsta_async rfl
        rfl (Or.inr rfl) (fun _ => rfl) rfl))

end MobilityMatters.Survey.Gathering.TwoRobotMirror
