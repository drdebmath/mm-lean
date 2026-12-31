module

public import MobilityMatters.Assemble.Plane.EventAbs
public import MobilityMatters.Formalization.Bound.PatternFormation.OneAxis
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.PatternFormation.Shared.DupObserveVisible
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Pattern formation with one common axis: the interface and the engine bridge

Hub task 929 (split, debasish).  [Flocchini2008Arbitrary] §5 (Thm 5.1, 5.2, Result 2 p.434).

A `OneAxisRule` is a destination rule written in a frame whose East agrees with the global
East (`dest F S p`: pattern `F`, observed set of positions `S`, own position `p`), equivariant
under translations and positive scalings (the robots agree on neither origin nor unit).  A robot
whose frame has the opposite East computes the mirror image (`globalDest … false`): the pattern
is read unchanged in local coordinates (`PlaneProgram`, Core.lean), so it is *not* mirrored.
`FormsAt R F`: every fair run of the global abstraction `EventAbs` (non-rigid stop `δ = 1`,
the frame's East bit chosen at each *Look*) from distinct idle starts stops on a configuration
similar to `F`.

`claim_of_forms` (proved, hub task 1713) is the engine bridge: the program reading the rule
in its frame (0 colours, oblivious) has its event runs abstracted by `EventAbs` (as
`Gathering.Nakai.abs_run`, `event_solves`), so a rule that forms every odd pattern gives the bound
row.  A one-axis frame is a translation and a positive scaling, composed with `flipEast` when its
East is the opposite one (`frame_toLocal_eq`), so the rule read in the frame is
`globalDest … (eastBit frame)` in global coordinates (`toGlobal_dest`, `move_compute`); the covered
instances are the odd teams (`Bound.atLeast (if even then k+1 else 0)`), witnessed by three robots
on a line with their own positions as the pattern.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering

/-- The reflection in the common North axis: `(x, y) ↦ (-x, y)`. -/
noncomputable def flipEast (x : P) : P :=
  WithLp.toLp 2 ((fun i : Fin 2 => if i = 0 then -(x 0) else x 1) : Fin 2 → ℝ)

/-- A destination rule in East-agreeing coordinates, equivariant under translations and
positive scalings. -/
structure OneAxisRule where
  dest : Multiset P → Finset P → P → P
  equivariant : ∀ (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ), 0 < s →
    dest F (S.image (fun x => s • x + a)) (s • p + a) = s • dest F S p + a

/-- The global destination of a robot whose frame's East is the global East (`true`) or its
opposite (`false`). -/
noncomputable def OneAxisRule.globalDest (R : OneAxisRule) (F : Multiset P) (S : Finset P)
    (p : P) : Bool → P
  | true => R.dest F S p
  | false => flipEast (R.dest F (S.image flipEast) (flipEast p))

/-- The rule as an `EventAbs` rule (no lights). -/
noncomputable def OneAxisRule.out {n : ℕ} (R : OneAxisRule) (F : Multiset P) :
    EventAbs.Snap n Unit → Fin n → Bool → Unit × P :=
  fun cf i b => ((), R.globalDest F (Finset.univ.image (fun j => (cf j).1)) (cf i).1 b)

/-- The rule forms `F`: every fair abstract run from distinct idle starts stops on a
configuration similar to `F`. -/
def OneAxisRule.FormsAt (R : OneAxisRule) (F : Multiset P) : Prop :=
  ∀ {n : ℕ} (start : Fin n → P), F.card = n → Function.Injective start →
    ∀ (g : ℕ → EventAbs.GS n Unit) (tr : ℕ → Fin n → ℝ) (bit : ℕ → Fin n → Bool)
      (ev : ℕ → Ev n P), EventAbs.IsRun (R.out F) g tr bit ev →
      g 0 = ⟨start, fun _ => (), fun _ => .idle⟩ →
      ∃ T, (∀ i, ∀ t ≥ T, (g t).pos i = (g T).pos i) ∧ Specs.SimilarTo (g T).pos F

/-- A pattern on one vertical line (the case `Υ+ ≡ Υm` of [Flocchini2008Arbitrary] §5.3). -/
def VerticalPattern (F : Multiset P) : Prop := ∀ x ∈ F, ∀ y ∈ F, x 0 = y 0

/-- The rule forms every pattern of distinct points with an odd number of points. -/
def OneAxisRule.Forms (R : OneAxisRule) : Prop :=
  ∀ F : Multiset P, F.Nodup → Odd F.card → R.FormsAt F

/-! ## The frames of the one-axis agreement -/

/-- The reflection in the North axis is an involution: `flipEast (flipEast x) = x`. -/
theorem flipEast_flipEast (x : P) : flipEast (flipEast x) = x := by
  ext j
  fin_cases j <;> simp [flipEast]

/-- The East bit of a frame: its East agrees with the global East. -/
noncomputable def eastBit (Fr : Frame) : Bool := decide (Fr.R 0 0 = 1)

/-- **A one-axis frame is a translation and a positive scaling, after the reflection in the
North axis when its East is the opposite one.** -/
theorem frame_toLocal_eq (Fr : Frame) (h01 : Fr.R 0 1 = 0) (h11 : Fr.R 1 1 = 1) :
    (Fr.R 0 0 = 1 ∧ ∀ x, Fr.toLocal x = Fr.scale • x + (-(Fr.scale • Fr.origin))) ∨
    (Fr.R 0 0 ≠ 1 ∧
      ∀ x, Fr.toLocal x = Fr.scale • flipEast x + (-(Fr.scale • flipEast Fr.origin))) := by
  have e00 := congrFun (congrFun Fr.orthogonal 0) 0
  have e01 := congrFun (congrFun Fr.orthogonal 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at e00 e01
  rw [h01, h11] at e01
  have h10 : Fr.R 1 0 = 0 := by linarith
  rw [h10] at e00
  have hsq : (Fr.R 0 0 - 1) * (Fr.R 0 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.1 hsq with h | h
  · have h1 : Fr.R 0 0 = 1 := by linarith
    refine Or.inl ⟨h1, fun x => ?_⟩
    ext j
    fin_cases j <;>
      simp [Frame.toLocal, h1, h10, h01, h11] <;>
      ring
  · have h1 : Fr.R 0 0 = -1 := by linarith
    refine Or.inr ⟨by rw [h1]; norm_num, fun x => ?_⟩
    ext j
    fin_cases j <;>
      simp [Frame.toLocal, flipEast, h1, h10, h01, h11] <;>
      ring

/-- **The frame cancels**: the rule read in a one-axis frame and brought back to global
coordinates is the global destination for the frame's East bit. -/
theorem toGlobal_dest (R : OneAxisRule) (F : Multiset P) (Fr : Frame) (h01 : Fr.R 0 1 = 0)
    (h11 : Fr.R 1 1 = 1) (S : Finset P) (p : P) :
    Fr.toGlobal (R.dest F (S.image Fr.toLocal) (Fr.toLocal p)) =
      R.globalDest F S p (eastBit Fr) := by
  rcases frame_toLocal_eq Fr h01 h11 with ⟨h1, hL⟩ | ⟨h1, hL⟩
  · have hb : eastBit Fr = true := by simp [eastBit, h1]
    rw [hb]
    have himg : S.image Fr.toLocal = S.image (fun x => Fr.scale • x + (-(Fr.scale • Fr.origin))) :=
      Finset.image_congr (fun x _ => hL x)
    show _ = R.dest F S p
    rw [himg, hL p, R.equivariant F S p _ _ Fr.scale_pos, ← hL, Fr.toGlobal_toLocal]
  · have hb : eastBit Fr = false := by simp [eastBit, h1]
    rw [hb]
    show _ = flipEast (R.dest F (S.image flipEast) (flipEast p))
    have himg : S.image Fr.toLocal = (S.image flipEast).image
        (fun x => Fr.scale • x + (-(Fr.scale • flipEast Fr.origin))) := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun x _ => hL x)
    rw [himg, hL p, R.equivariant _ _ _ _ _ Fr.scale_pos]
    rw [show Fr.scale • R.dest F (S.image flipEast) (flipEast p) + -(Fr.scale • flipEast Fr.origin)
        = Fr.toLocal (flipEast (R.dest F (S.image flipEast) (flipEast p))) by
      rw [hL, flipEast_flipEast], Fr.toGlobal_toLocal]

/-- With unlimited visibility and no multiplicity detection, a robot sees the set of all
positions, read in its frame.  Shared proof: `Shared.observe_visible` (hub task 7771). -/
theorem observe_visible {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions .unlimited Fr c i) =
      (Finset.univ.image c).image Fr.toLocal :=
  MobilityMatters.Survey.PatternFormation.Shared.observe_visible Fr c i

/-! ## The program -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The local view of a robot of the variant (team index forgotten, no lights). -/
abbrev LView : Type :=
  planeView axes_one_axis.multiplicity.level axes_one_axis.memory.access 1 0

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The program** (no colours, oblivious): the rule applied to the pattern, the observed set
and the own position, in the robot's frame. -/
noncomputable def axisProgram (R : OneAxisRule) : PlaneUniformProgram axes_one_axis where
  c := 1
  init := idleState axes_one_axis.memory
  initLight := idleLight axes_one_axis.memory
  compute := fun F v => (idleState axes_one_axis.memory, idleLight axes_one_axis.memory,
    R.dest F (show Finset P from (show LView from v).seen) (show LView from v).own)

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The program on a team of `k` robots and the pattern `F`. -/
noncomputable abbrev axisAlgo (k : ℕ) (R : OneAxisRule) (F : Multiset P) :
    PlaneAlgo axes_one_axis k :=
  ((axisProgram R).run k).at F

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The *Compute* and *Move* in a one-axis frame**: towards the global destination of the
frame's East bit, stopped non-rigidly. -/
theorem move_compute {k : ℕ} (R : OneAxisRule) (F : Multiset P) (a : PlaneAdv k) (i : Fin k)
    (h01 : (a.frames i).R 0 1 = 0) (h11 : (a.frames i).R 1 1 = 1) (cf : Fin k → P × Unit)
    (st : planeState axes_one_axis.memory) :
    (PlaneAlgo.system axes_one_axis (axisAlgo k R F)).move a cf i
      ((PlaneAlgo.algorithm axes_one_axis (axisAlgo k R F)).compute st
        ((PlaneAlgo.system axes_one_axis (axisAlgo k R F)).look a cf i)).2.2 =
      stopPoint (cf i).1 (R.globalDest F (Finset.univ.image fun j => (cf j).1) (cf i).1
        (eastBit (a.frames i))) (a.travel i) 1 := by
  show stopPoint (cf i).1 ((a.frames i).toGlobal (R.dest F
    (Common.Multiplicity.observe .none
      (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i))
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1 = _
  rw [observe_visible, toGlobal_dest R F _ h01 h11]

/-! ## The event model of the program, abstracted -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The system of the program. -/
noncomputable abbrev SysA (k : ℕ) (R : OneAxisRule) (F : Multiset P) :=
  PlaneAlgo.system axes_one_axis (axisAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The engine algorithm of the program `axisAlgo k R F` on `k` robots. -/
noncomputable abbrev EngA (k : ℕ) (R : OneAxisRule) (F : Multiset P) :=
  PlaneAlgo.algorithm axes_one_axis (axisAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The path system (`planePaths`) of the program `axisAlgo k R F`, along which a *Move* travels. -/
noncomputable abbrev PthA (k : ℕ) (R : OneAxisRule) (F : Multiset P) :=
  planePaths axes_one_axis (axisAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The states of the event model of the program: a configuration together with the phase of each robot. -/
abbrev StA (k : ℕ) (R : OneAxisRule) (F : Multiset P) :=
  EState (SysA k R F) (planeState axes_one_axis.memory)

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The global phase of a phase of the event model (the bit is the East bit of the frame of the
*Look*). -/
noncomputable def absPh (k : ℕ) (R : OneAxisRule) (F : Multiset P) (j : Fin k) :
    Phase (SysA k R F) → EventAbs.GPh k Unit
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).travel j)
      (eastBit ((show PlaneAdv k from a).frames j)) (fun l => ((cf l).1, ()))
  | .moving y => .moving y

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The global state of a state of the event model. -/
noncomputable def absS (k : ℕ) (R : OneAxisRule) (F : Multiset P)
    (s : StA k R F) : EventAbs.GS k Unit :=
  ⟨fun j => (s.conf j).1.1, fun _ => (), fun j => absPh k R F j (s.phase j)⟩

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The adversaries held by the robots' snapshots use one-axis frames. -/
def StOK (k : ℕ) (R : OneAxisRule) (F : Multiset P) (s : StA k R F) : Prop :=
  ∀ j a cf, s.phase j = .looked a cf → ∀ i,
    ((show PlaneAdv k from a).frames i).R 0 1 = 0 ∧ ((show PlaneAdv k from a).frames i).R 1 1 = 1

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- Extensionality for global states without lights: equal positions and equal phases give equal states (the light-time components are trivially equal). -/
theorem GS.ext' (k : ℕ) {a b : EventAbs.GS k Unit} (h1 : a.pos = b.pos)
    (h3 : a.ph = b.ph) : a = b := by
  have h2 : a.lt = b.lt := funext fun _ => rfl
  cases a; cases b; simp_all

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- Pointwise value of a configuration updated at robot `i` with `v`: it is `v` at `i` and the old entry elsewhere. -/
theorem conf_upd (k : ℕ) (R : OneAxisRule) (F : Multiset P)
    (c : Configuration (SysA k R F) (planeState axes_one_axis.memory)) (i j : Fin k)
    (v : ((SysA k R F).Pos × (SysA k R F).Light) × planeState axes_one_axis.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The event model is simulated by the global abstraction.** -/
theorem abs_run {k : ℕ} {R : OneAxisRule} {F : Multiset P} (s : StA k R F)
    (adv : (SysA k R F).Adv) (ev : Ev k P) (hok : StOK k R F s) :
    absS k R F (s.run (EngA k R F) (PthA k R F) adv ev) =
      EventAbs.gstep (R.out F) (absS k R F s) (show PlaneAdv k from adv).travel
        (fun j => eastBit ((show PlaneAdv k from adv).frames j)) ev := by
  have hph' : ∀ j, (absS k R F s).ph j = absPh k R F j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
      refine GS.ext' k rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h; simp only [absS, Function.update_self]; rfl
      · simp [absS, Function.update_of_ne h]
    | looked a cf => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
    | moving y => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | looked a cf =>
      simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
      have hc := move_compute R F a i (hok i a cf hph i).1 (hok i a cf hph i).2 cf (s.conf i).2
      refine GS.ext' k (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]
        rw [conf_upd]
        split_ifs with h
        · subst h; rfl
        · rfl
      · show absPh k R F j (Function.update s.phase i _ j) = Function.update (absS k R F s).ph i _ j
        by_cases h : j = i
        · subst h; rw [Function.update_self, Function.update_self]; simp only [absPh]; rw [hc]; rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl
    | idle => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
    | moving y => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
      split_ifs with h1 h2 h2
      · refine GS.ext' k (funext fun j => ?_) rfl
        simp only [absS]
        rw [conf_upd]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
    | looked a cf => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
      refine GS.ext' k (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]
        rw [conf_upd]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absS, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]
    | looked a cf => simp only [EState.run, EventAbs.gstep, hph, hph', absPh]

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The held adversaries stay one-axis frames along a run whose choices are. -/
theorem stok_run {k : ℕ} {R : OneAxisRule} {F : Multiset P} (s : StA k R F)
    (adv : (SysA k R F).Adv) (ev : Ev k P) (hok : StOK k R F s)
    (hadv : ∀ i, ((show PlaneAdv k from adv).frames i).R 0 1 = 0 ∧
      ((show PlaneAdv k from adv).frames i).R 1 1 = 1) :
    StOK k R F (s.run (EngA k R F) (PthA k R F) adv ev) := by
  intro j a cf h i
  rcases ev with _ | m | m | ⟨m, q⟩ | m
  · exact hok j a cf h i
  · cases hph : s.phase m with
    | idle =>
      simp only [EState.run, hph] at h
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self, Phase.looked.injEq] at h
        obtain ⟨rfl, -⟩ := h; exact hadv i
      · rw [Function.update_of_ne hjm] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i
    | moving y => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase m with
    | looked a' cf' =>
      simp only [EState.run, hph] at h
      by_cases hjm : j = m
      · subst hjm; simp at h
      · rw [Function.update_of_ne hjm] at h; exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | moving y => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase m with
    | moving y =>
      simp only [EState.run, hph] at h
      split_ifs at h <;> exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase m with
    | moving y =>
      simp only [EState.run, hph] at h
      by_cases hjm : j = m
      · subst hjm; simp at h
      · rw [Function.update_of_ne hjm] at h; exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i

/-! ## Every admitted event run of an odd team forms the pattern -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The rule's program forms the pattern in every admitted event run** of an odd team (distinct
start, a pattern of distinct points with as many points as robots). -/
theorem event_solves (R : OneAxisRule) (hR : R.Forms) (k : ℕ) (hodd : Odd k) (w : PlaneWorld)
    (hw : w.1 = k) (r : PlaneEventRun axes_one_axis (axisAlgo k R w.2.pattern))
    (d : PlaneEventCrash r) (hcard : w.2.pattern.card = k) (hinj : Function.Injective w.2.start)
    (hnd : w.2.pattern.Nodup)
    (hadm : parts_one_axis.eventAdmitted axes_one_axis
      (PlaneInstance.initialConf axes_one_axis (axisAlgo k R w.2.pattern) hw w.2) r d) :
    Survey.PatternFormation.GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfr' : ∀ m i, ((show PlaneAdv k from r.adv m).frames i).R 0 1 = 0 ∧
      ((show PlaneAdv k from r.adv m).frames i).R 1 1 = 1 := fun m i =>
    mem_oneAxisFrames_similarity.1 (PlaneUnit.withUnit.left hfr m i)
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  have hok : ∀ t, StOK k R w.2.pattern (r.state t) := by
    intro t
    induction t with
    | zero =>
      intro j a cf hj
      have : (r.state 0).phase j = .idle := rfl
      rw [this] at hj; cases hj
    | succ t ih => exact stok_run (r.state t) (r.adv t) (r.ev t) ih (hfr' t)
  let g : ℕ → EventAbs.GS k Unit := fun t => absS k R w.2.pattern (r.state t)
  have hIR : EventAbs.IsRun (R.out w.2.pattern) g (fun t => (show PlaneAdv k from r.adv t).travel)
      (fun t j => eastBit ((show PlaneAdv k from r.adv t).frames j)) r.ev := by
    refine ⟨fun t => abs_run (r.state t) (r.adv t) (r.ev t) (hok t), ?_⟩
    intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show absPh k R w.2.pattern i ((r.state t).phase i) = _
    rw [hy]; rfl
  let start : Fin k → P := fun j => w.2.start (Fin.cast hw.symm j)
  have hstart : Function.Injective start := fun a b hab => Fin.cast_injective _ (hinj hab)
  have hg0 : g 0 = ⟨start, fun _ => (), fun _ => .idle⟩ := by
    show absS k R w.2.pattern ⟨r.c₀, fun _ => .idle⟩ = _
    rw [h0]; rfl
  obtain ⟨T, hst, hsim⟩ :=
    hR w.2.pattern hnd (by rw [hcard]; exact hodd) start hcard hstart g _ _ _ hIR hg0
  exact ⟨T, fun i t ht => hst i t ht, hsim⟩

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The bound row from a rule that forms every odd pattern (the proof of `claim_of_forms`). -/
theorem claim_of_forms_aux (R : OneAxisRule) (hR : R.Forms) :
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_one_axis_0_at_model := by
  let u : Compose.UniformAlgo (parts_one_axis.readings axes_one_axis goal_one_axis) goal_one_axis :=
    ⟨axisProgram R, parts_one_axis.uniform_admissible axes_one_axis goal_one_axis rfl _⟩
  let w₀ : model_one_axis.World :=
    ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
        refine ⟨by simp [TeamOk, goal_one_axis, Problems.GatherAny], trivial, ?_⟩
        refine ⟨?_, Compose.spreadConfig_injective, fun _ => ?_⟩
        · simp [strongSnapshot]
        · exact Multiset.Nodup.map Compose.spreadConfig_injective Finset.univ.nodup⟩
  refine ⟨u, 0, ⟨w₀, @Compose.composeT_admits axes_one_axis goal_one_axis parts_one_axis rfl u w₀,
    by show (if 3 % 2 = 0 then 3 + 1 else 0) ≤ 3; decide⟩,
    fun _ _ => le_of_eq rfl, trivial, trivial, ?_⟩
  rintro w ⟨-, hcls⟩
  have hodd : Odd w.1.1 := by
    change (if w.1.1 % 2 = 0 then w.1.1 + 1 else 0) ≤ w.1.1 at hcls
    split_ifs at hcls with h
    · omega
    · exact Nat.odd_iff.2 (by omega)
  have hkT : TeamOk goal_one_axis.team w.1.1 := w.2.1
  have hrun : Compose.uniformRun axes_one_axis goal_one_axis
      (parts_one_axis.readings axes_one_axis goal_one_axis)
      (parts_one_axis.admitsIdle axes_one_axis goal_one_axis rfl) u () w.1.1 =
      ⟨w.1.1, u.1.run w.1.1, u.2 _ hkT⟩ := by
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  show (Compose.modelOf axes_one_axis goal_one_axis
    (parts_one_axis.readings axes_one_axis goal_one_axis)).Solves
    (Compose.uniformRun axes_one_axis goal_one_axis
      (parts_one_axis.readings axes_one_axis goal_one_axis)
      (parts_one_axis.admitsIdle axes_one_axis goal_one_axis rfl) u () w.1.1) w
  rw [hrun]
  show _ = _ ∧ (if (parts_one_axis.readings axes_one_axis goal_one_axis).events then _ else _)
  refine ⟨rfl, ?_⟩
  have hev : (parts_one_axis.readings axes_one_axis goal_one_axis).events :=
    (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧ axes_one_axis.atomicAsync = false)
  simp only [hev, ↓reduceIte]
  intro hw r d hadm
  obtain ⟨hcard, hinj, hset⟩ :
      w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
        (goal_one_axis.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
  exact event_solves R hR _ hodd w.1 hw r d hcard hinj (hset rfl) hadm

/-- **The engine bridge**: a rule that forms every odd pattern solves the bound row. -/
theorem claim_of_forms (R : OneAxisRule) (hR : R.Forms) :
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_one_axis_0_at_model := by
  exact claim_of_forms_aux R hR

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
