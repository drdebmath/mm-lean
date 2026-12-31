module

public import MobilityMatters.Assemble.Plane.EventAbs
public import MobilityMatters.Formalization.Bound.PatternFormation.Compass
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.PatternFormation.Shared.DupObserveVisible
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Pattern formation with a common compass, ASYNC, every team and every pattern

Hub task 7289.  [Flocchini2008Arbitrary] §4 (Theorem 4.1, p.421), variant `compass`: point robots,
ASYNC event runs, non-rigid moves (`δ = 1`), oblivious, no colours, no multiplicity detection,
common directions of both axes, no common origin or unit.

| source | Lean name | status |
|---|---|---|
| [Flocchini2008Arbitrary] Thm 4.1 (p.421), row `obligation_Flocchini2008Arbitrary_compass_0` | `flocchini2008Arbitrary_compass_0` | PROVED (every team, every pattern of distinct points; goal `GoalTerminating`; **our program**, not Algorithm Complete) |
| survey optimality, row `obligation_optimal_colours_compass` | `optimal_colours_compass` | PROVED (0 colours suffice; the lower half `0 ≤ colours` is trivial) |
| Thm 4.1, "while avoiding collisions" (p.421) | none | NOT STATED (the goal of the model has no collision clause) |
| engine bridge (as `OneAxisAPF/Bridge.lean`) | `claim_of_forms` | PROVED |
| batch certificate (as `OneAxisAPF/Cert.lean`) | `formsAt_of_cert` | PROVED |

**The program is ours.**  The pattern is first turned (by a rotation and scaling that depend on the
pattern only) so that its points have pairwise distinct `x`-coordinates (`exists_turned`), and its
points are listed by `x`.  A robot sorts the points it sees lexicographically (`key`: first `x`,
then `y`): `e 0 < … < e (n-1)`.  For `n ≤ 2` it stays.  For `n ≥ 3`:

* **break** (`Brk`): if `e 0, …, e (n-2)` are on one vertical line and the last robot is less than
  `D = y (e (n-2)) - y (e 0)` to the right of it, the last robot moves horizontally to distance `D`;
* **otherwise** the target of rank `i` is `aim i = e 0 + s • (φ i - φ 0)`, where `s` is the quotient
  of the widths of the configuration and the pattern.  Only one robot moves (`Mov`): the largest
  rank whose target is lexicographically larger than its place, or, if there is none, the smallest
  rank whose target is smaller.

The first robot never moves and the last one keeps its `x`-coordinate, so the targets never change;
the moving robot stays between its two neighbours in the order, so ranks never change and
no two robots meet; and the moving robot stays the one that moves.  So a stale snapshot is harmless.
The program was tested on 420 random exact runs (1 to 7 robots) before the proof.
-/

namespace MobilityMatters.Survey.PatternFormation.CompassAPF

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering

/-- A destination rule in compass coordinates (pattern, observed set, own position), equivariant
under translations and positive scalings: the robots agree on neither origin nor unit. -/
structure CompassRule where
  dest : Multiset P → Finset P → P → P
  equivariant : ∀ (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ), 0 < s →
    dest F (S.image (fun x => s • x + a)) (s • p + a) = s • dest F S p + a

/-- The rule as an `EventAbs` rule (no lights; the frame-dependent bit is ignored). -/
noncomputable def CompassRule.out {n : ℕ} (R : CompassRule) (F : Multiset P) :
    EventAbs.Snap n Unit → Fin n → Bool → Unit × P :=
  fun cf i _ => ((), R.dest F (Finset.univ.image (fun j => (cf j).1)) (cf i).1)

/-- The rule forms `F`: every fair abstract run from distinct idle starts stops on a
configuration similar to `F`. -/
def CompassRule.FormsAt (R : CompassRule) (F : Multiset P) : Prop :=
  ∀ {n : ℕ} (start : Fin n → P), F.card = n → Function.Injective start →
    ∀ (g : ℕ → EventAbs.GS n Unit) (tr : ℕ → Fin n → ℝ) (bit : ℕ → Fin n → Bool)
      (ev : ℕ → Ev n P), EventAbs.IsRun (R.out F) g tr bit ev →
      g 0 = ⟨start, fun _ => (), fun _ => .idle⟩ →
      ∃ T, (∀ i, ∀ t ≥ T, (g t).pos i = (g T).pos i) ∧ Specs.SimilarTo (g T).pos F

/-- The rule forms every pattern of distinct points. -/
def CompassRule.Forms (R : CompassRule) : Prop := ∀ F : Multiset P, F.Nodup → R.FormsAt F

/-! ## The frames of the compass -/

/-- A compass frame is a translation and a positive scaling. -/
private theorem frame_toLocal_eq (Fr : Frame) (hR : Fr.R = 1) (x : P) :
    Fr.toLocal x = Fr.scale • x + (-(Fr.scale • Fr.origin)) := by
  ext j
  fin_cases j <;> simp [Frame.toLocal, hR] <;> ring

/-- **The frame cancels**: the rule read in a compass frame and brought back to global coordinates
is the rule in global coordinates. -/
private theorem toGlobal_dest (R : CompassRule) (F : Multiset P) (Fr : Frame) (hR : Fr.R = 1)
    (S : Finset P) (p : P) :
    Fr.toGlobal (R.dest F (S.image Fr.toLocal) (Fr.toLocal p)) = R.dest F S p := by
  have himg : S.image Fr.toLocal = S.image (fun x => Fr.scale • x + (-(Fr.scale • Fr.origin))) :=
    Finset.image_congr (fun x _ => frame_toLocal_eq Fr hR x)
  rw [himg, frame_toLocal_eq Fr hR p, R.equivariant F S p _ _ Fr.scale_pos,
    ← frame_toLocal_eq Fr hR, Fr.toGlobal_toLocal]

/-! ## The program -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The local view of a robot of the variant (team index forgotten, no lights). -/
abbrev LView : Type :=
  planeView axes_compass.multiplicity.level axes_compass.memory.access 1 0

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The program** (no colours, oblivious): the rule applied to the pattern, the observed set
and the own position, in the robot's frame. -/
noncomputable def compassProgram (R : CompassRule) : PlaneUniformProgram axes_compass where
  c := 1
  init := idleState axes_compass.memory
  initLight := idleLight axes_compass.memory
  compute := fun F v => (idleState axes_compass.memory, idleLight axes_compass.memory,
    R.dest F (show Finset P from (show LView from v).seen) (show LView from v).own)

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The program on a team of `k` robots and the pattern `F`. -/
noncomputable abbrev compassAlgo (k : ℕ) (R : CompassRule) (F : Multiset P) :
    PlaneAlgo axes_compass k :=
  ((compassProgram R).run k).at F

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The *Compute* and *Move* in a compass frame**: towards the global destination, stopped
non-rigidly. -/
private theorem move_compute {k : ℕ} (R : CompassRule) (F : Multiset P) (a : PlaneAdv k) (i : Fin k)
    (hR : (a.frames i).R = 1) (cf : Fin k → P × Unit)
    (st : planeState axes_compass.memory) :
    (PlaneAlgo.system axes_compass (compassAlgo k R F)).move a cf i
      ((PlaneAlgo.algorithm axes_compass (compassAlgo k R F)).compute st
        ((PlaneAlgo.system axes_compass (compassAlgo k R F)).look a cf i)).2.2 =
      stopPoint (cf i).1 (R.dest F (Finset.univ.image fun j => (cf j).1) (cf i).1) (a.travel i) 1 := by
  show stopPoint (cf i).1 ((a.frames i).toGlobal (R.dest F
    (Common.Multiplicity.observe .none
      (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i))
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1 = _
  rw [MobilityMatters.Survey.PatternFormation.Shared.observe_visible, toGlobal_dest R F _ hR]

/-! ## The event model of the program, abstracted -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The system of the program. -/
noncomputable abbrev SysA (k : ℕ) (R : CompassRule) (F : Multiset P) :=
  PlaneAlgo.system axes_compass (compassAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The engine algorithm of the program `compassAlgo k R F` on `k` robots. -/
noncomputable abbrev EngA (k : ℕ) (R : CompassRule) (F : Multiset P) :=
  PlaneAlgo.algorithm axes_compass (compassAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The path system (`planePaths`) of the program `compassAlgo k R F`, along which a *Move* travels. -/
noncomputable abbrev PthA (k : ℕ) (R : CompassRule) (F : Multiset P) :=
  planePaths axes_compass (compassAlgo k R F)
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The states of the event model of the program: a configuration together with the phase of each robot. -/
abbrev StA (k : ℕ) (R : CompassRule) (F : Multiset P) :=
  EState (SysA k R F) (planeState axes_compass.memory)

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The global phase of a phase of the event model (the bit of the abstraction is not used). -/
noncomputable def absPh (k : ℕ) (R : CompassRule) (F : Multiset P) (j : Fin k) :
    Phase (SysA k R F) → EventAbs.GPh k Unit
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).travel j) true (fun l => ((cf l).1, ()))
  | .moving y => .moving y

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The global state of a state of the event model. -/
noncomputable def absS (k : ℕ) (R : CompassRule) (F : Multiset P)
    (s : StA k R F) : EventAbs.GS k Unit :=
  ⟨fun j => (s.conf j).1.1, fun _ => (), fun j => absPh k R F j (s.phase j)⟩

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The adversaries held by the robots' snapshots use compass frames. -/
def StOK (k : ℕ) (R : CompassRule) (F : Multiset P) (s : StA k R F) : Prop :=
  ∀ j a cf, s.phase j = .looked a cf → ∀ i,
    ((show PlaneAdv k from a).frames i).R = 1

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- Extensionality for global states without lights: equal positions and equal phases give equal states (the light-time components are trivially equal). -/
private theorem GS.ext' (k : ℕ) {a b : EventAbs.GS k Unit} (h1 : a.pos = b.pos)
    (h3 : a.ph = b.ph) : a = b := by
  have h2 : a.lt = b.lt := funext fun _ => rfl
  cases a; cases b; simp_all

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- Pointwise value of a configuration updated at robot `i` with `v`: it is `v` at `i` and the old entry elsewhere. -/
private theorem conf_upd (k : ℕ) (R : CompassRule) (F : Multiset P)
    (c : Configuration (SysA k R F) (planeState axes_compass.memory)) (i j : Fin k)
    (v : ((SysA k R F).Pos × (SysA k R F).Light) × planeState axes_compass.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The event model is simulated by the global abstraction.** -/
private theorem abs_run {k : ℕ} {R : CompassRule} {F : Multiset P} (s : StA k R F)
    (adv : (SysA k R F).Adv) (ev : Ev k P) (hok : StOK k R F s) :
    absS k R F (s.run (EngA k R F) (PthA k R F) adv ev) =
      EventAbs.gstep (R.out F) (absS k R F s) (show PlaneAdv k from adv).travel
        (fun _ => true) ev := by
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
      have hc := move_compute R F a i (hok i a cf hph i) cf (s.conf i).2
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
/-- The held adversaries stay compass frames along a run whose choices are. -/
private theorem stok_run {k : ℕ} {R : CompassRule} {F : Multiset P} (s : StA k R F)
    (adv : (SysA k R F).Adv) (ev : Ev k P) (hok : StOK k R F s)
    (hadv : ∀ i, ((show PlaneAdv k from adv).frames i).R = 1) :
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

/-! ## Every admitted event run of a team forms the pattern -/

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- **The rule's program forms the pattern in every admitted event run** of a team (distinct
start, a pattern of distinct points with as many points as robots). -/
private theorem event_solves (R : CompassRule) (hR : R.Forms) (k : ℕ) (w : PlaneWorld)
    (hw : w.1 = k) (r : PlaneEventRun axes_compass (compassAlgo k R w.2.pattern))
    (d : PlaneEventCrash r) (hcard : w.2.pattern.card = k) (hinj : Function.Injective w.2.start)
    (hnd : w.2.pattern.Nodup)
    (hadm : parts_compass.eventAdmitted axes_compass
      (PlaneInstance.initialConf axes_compass (compassAlgo k R w.2.pattern) hw w.2) r d) :
    Survey.PatternFormation.GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfr' : ∀ m i, ((show PlaneAdv k from r.adv m).frames i).R = 1 := fun m i =>
    mem_compassFrames_similarity.1 (PlaneUnit.withUnit.left hfr m i)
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
      (fun _ _ => true) r.ev := by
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
    hR w.2.pattern hnd start hcard hstart g _ _ _ hIR hg0
  exact ⟨T, fun i t ht => hst i t ht, hsim⟩

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.PatternFormation.Models in
/-- The bound row from a rule that forms every pattern . -/
theorem claim_of_forms (R : CompassRule) (hR : R.Forms) :
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_compass_0_at_model := by
  let u : Compose.UniformAlgo (parts_compass.readings axes_compass goal_compass) goal_compass :=
    ⟨compassProgram R, parts_compass.uniform_admissible axes_compass goal_compass rfl _⟩
  let w₀ : model_compass.World :=
    ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
        refine ⟨by simp [TeamOk, goal_compass, Problems.GatherAny], trivial, ?_⟩
        refine ⟨?_, Compose.spreadConfig_injective, fun _ => ?_⟩
        · simp [strongSnapshot]
        · exact Multiset.Nodup.map Compose.spreadConfig_injective Finset.univ.nodup⟩
  refine ⟨u, 0, ⟨w₀, @Compose.composeT_admits axes_compass goal_compass parts_compass rfl u w₀,
    trivial⟩,
    fun _ _ => le_of_eq rfl, trivial, trivial, ?_⟩
  rintro w -
  have hkT : TeamOk goal_compass.team w.1.1 := w.2.1
  have hrun : Compose.uniformRun axes_compass goal_compass
      (parts_compass.readings axes_compass goal_compass)
      (parts_compass.admitsIdle axes_compass goal_compass rfl) u () w.1.1 =
      ⟨w.1.1, u.1.run w.1.1, u.2 _ hkT⟩ := by
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  show (Compose.modelOf axes_compass goal_compass
    (parts_compass.readings axes_compass goal_compass)).Solves
    (Compose.uniformRun axes_compass goal_compass
      (parts_compass.readings axes_compass goal_compass)
      (parts_compass.admitsIdle axes_compass goal_compass rfl) u () w.1.1) w
  rw [hrun]
  show _ = _ ∧ (if (parts_compass.readings axes_compass goal_compass).events then _ else _)
  refine ⟨rfl, ?_⟩
  have hev : (parts_compass.readings axes_compass goal_compass).events :=
    (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧ axes_compass.atomicAsync = false)
  simp only [hev, ↓reduceIte]
  intro hw r d hadm
  obtain ⟨hcard, hinj, hset⟩ :
      w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
        (goal_compass.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
  exact event_solves R hR _ w.1 hw r d hcard hinj (hset rfl) hadm

/-! ## A batch certificate forms the pattern -/

/-- The target of robot `i` in the configuration `c`. -/
noncomputable def tgt {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P) (i : Fin n) : P :=
  R.dest F (Finset.univ.image c) (c i)

/-- `c'` is an unfinished intermediate configuration of the batch from `c`: every robot stands on
the segment from its position in `c` to its target, and some robot has not reached it. -/
def BatchInter {n : ℕ} (R : CompassRule) (F : Multiset P) (c c' : Fin n → P) : Prop :=
  (∀ i, c' i ∈ segment ℝ (c i) (tgt R F c i)) ∧ ∃ i, c' i ≠ tgt R F c i

/-- A batch certificate for the rule `R`, the pattern `F` and `n` robots; `Good c m` says that `c`
is a good configuration of measure `m`. -/
structure Cert (R : CompassRule) (F : Multiset P) (n : ℕ) where
  Good : (Fin n → P) → ℕ → Prop
  final : ∀ c m, Good c m → (∀ i, tgt R F c i = c i) → Specs.SimilarTo c F
  keep : ∀ c m, Good c m → ∀ c', BatchInter R F c c' → ∀ i, tgt R F c' i = tgt R F c i
  next : ∀ c m, Good c m → (∃ i, tgt R F c i ≠ c i) →
    ∃ m' < m, Good (fun i => tgt R F c i) m'
  start : ∀ c : Fin n → P, Function.Injective c → ∃ m, Good c m

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- One robot across one event of the global abstraction: unchanged, progressing along its
move, arriving, looking, or computing. -/
private theorem cert_gstep_cases {n : ℕ} (out : EventAbs.Snap n Unit → Fin n → Bool → Unit × P)
    (g : EventAbs.GS n Unit) (tr : Fin n → ℝ) (bit : Fin n → Bool) (e : Ev n P) (j : Fin n) :
    ((EventAbs.gstep out g tr bit e).pos j = g.pos j ∧
        (EventAbs.gstep out g tr bit e).ph j = g.ph j) ∨
    (∃ y, g.ph j = .moving y ∧ (EventAbs.gstep out g tr bit e).ph j = .moving y ∧
        (EventAbs.gstep out g tr bit e).pos j ∈ segment ℝ (g.pos j) y) ∨
    (∃ y, g.ph j = .moving y ∧ (EventAbs.gstep out g tr bit e).ph j = .idle ∧
        (EventAbs.gstep out g tr bit e).pos j = y) ∨
    (g.ph j = .idle ∧
        (EventAbs.gstep out g tr bit e).ph j = .looked (tr j) (bit j) (EventAbs.cur g) ∧
        (EventAbs.gstep out g tr bit e).pos j = g.pos j) ∨
    (∃ τ b cf, g.ph j = .looked τ b cf ∧
        (EventAbs.gstep out g tr bit e).ph j = .moving (stopPoint (cf j).1 (out cf j b).2 τ 1) ∧
        (EventAbs.gstep out g tr bit e).pos j = g.pos j) := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [EventAbs.gstep, hp],
          by simp [EventAbs.gstep, hp]⟩)))
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | compute i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ, b, cf, rfl,
          by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩)))
      | moving y => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | progress i q =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · exact Or.inr (Or.inl ⟨y, rfl, by simp [EventAbs.gstep, hp, hq],
            by simp [EventAbs.gstep, hp, hq]⟩)
        · exact Or.inl ⟨by simp [EventAbs.gstep, hp, hq], by simp [EventAbs.gstep, hp, hq]⟩
    · left
      cases hp : g.ph i with
      | idle => simp [EventAbs.gstep, hp]
      | looked τ b cf => simp [EventAbs.gstep, hp]
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · simp [EventAbs.gstep, hp, hq, Function.update_of_ne (Ne.symm hij)]
        · simp [EventAbs.gstep, hp, hq]
  | arrive i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y => exact Or.inr (Or.inr (Or.inl ⟨y, rfl, by simp [EventAbs.gstep, hp],
          by simp [EventAbs.gstep, hp]⟩))
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]

open MobilityMatters.Survey.Gathering in
/-- The **per-robot invariant of the batch from `c`** in the global state `s`: robot `j` stands
between its position in `c` and its target; a held snapshot was taken where it stands and leads
to a point between its position and its target in `c`; a pending move goes to such a point. -/
def CInv {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P) (s : EventAbs.GS n Unit)
    (j : Fin n) : Prop :=
  Wbtw ℝ (c j) (s.pos j) (tgt R F c j) ∧
  (∀ τ b cf, s.ph j = .looked τ b cf → (cf j).1 = s.pos j ∧
      Wbtw ℝ (c j) (s.pos j) (R.out F cf j b).2 ∧
      Wbtw ℝ (c j) (R.out F cf j b).2 (tgt R F c j)) ∧
  (∀ y, s.ph j = .moving y → Wbtw ℝ (c j) (s.pos j) y ∧ Wbtw ℝ (c j) y (tgt R F c j))

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- **One event keeps the invariant of an unfinished batch**, and no robot moves away from its
target. -/
private theorem cinv_step {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P)
    (hkeep : ∀ c', BatchInter R F c c' → ∀ i, tgt R F c' i = tgt R F c i)
    (s : EventAbs.GS n Unit) (tr : Fin n → ℝ) (bit : Fin n → Bool) (e : Ev n P)
    (hI : ∀ j, CInv R F c s j) (hun : ∃ i, s.pos i ≠ tgt R F c i) (j : Fin n) :
    CInv R F c (EventAbs.gstep (R.out F) s tr bit e) j ∧
      dist ((EventAbs.gstep (R.out F) s tr bit e).pos j) (tgt R F c j) ≤
        dist (s.pos j) (tgt R F c j) := by
  have hcase := cert_gstep_cases (R.out F) s tr bit e j
  generalize EventAbs.gstep (R.out F) s tr bit e = s' at hcase ⊢
  obtain ⟨ha, hb, hc⟩ := hI j
  rcases hcase with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨τ, b, cf, h1, h2, h3⟩
  · unfold CInv; rw [h1, h2]; exact ⟨⟨ha, hb, hc⟩, le_rfl⟩
  · obtain ⟨hc1, hc2⟩ := hc y h1
    have hw := mem_segment_iff_wbtw.1 h3
    have hpqg := (hc2.trans_left_right hc1).trans_left hw
    have hcqy := hc1.trans_right hw
    unfold CInv; rw [h2]
    refine ⟨⟨hc2.trans_left hcqy, fun τ b cf h => (by cases h), fun y' h => ?_⟩, ?_⟩
    · cases h; exact ⟨hcqy, hc2⟩
    · have := hpqg.dist_add_dist
      linarith [dist_nonneg (x := s.pos j) (y := s'.pos j)]
  · obtain ⟨hc1, hc2⟩ := hc y h1
    unfold CInv; rw [h2, h3]
    refine ⟨⟨hc2, fun τ b cf h => (by cases h), fun y' h => by cases h⟩, ?_⟩
    have := (hc2.trans_left_right hc1).dist_add_dist
    linarith [dist_nonneg (x := s.pos j) (y := y)]
  · have hx : tgt R F s.pos j = tgt R F c j :=
      hkeep s.pos ⟨fun i => mem_segment_iff_wbtw.2 (hI i).1, hun⟩ j
    unfold CInv; rw [h2, h3]
    refine ⟨⟨ha, fun τ b cf h => ?_, fun y' h => by cases h⟩, le_rfl⟩
    cases h
    refine ⟨rfl, ?_, ?_⟩
    · show Wbtw ℝ (c j) (s.pos j) (tgt R F s.pos j)
      rw [hx]; exact ha
    · show Wbtw ℝ (c j) (tgt R F s.pos j) (tgt R F c j)
      rw [hx]; exact wbtw_self_right ℝ _ _
  · obtain ⟨hcf1, hb1, hb2⟩ := hb τ b cf h1
    unfold CInv; rw [h2, h3]
    refine ⟨⟨ha, fun τ' b' cf' h => (by cases h), fun y' h => ?_⟩, le_rfl⟩
    cases h
    have hw : Wbtw ℝ (s.pos j) (stopPoint (cf j).1 (R.out F cf j b).2 τ 1)
        (R.out F cf j b).2 := by
      rw [← hcf1]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
    exact ⟨hb1.trans_right_left hw, hb2.trans_left (hb1.trans_right hw)⟩

open MobilityMatters.Survey.Gathering in
/-- **When every robot has reached its target, the invariant holds for the next batch**: a stale
snapshot or pending move of the finished batch leads to the robot's own position. -/
private theorem cinv_rebase {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P)
    (s : EventAbs.GS n Unit) (hI : ∀ j, CInv R F c s j)
    (hdone : ∀ j, s.pos j = tgt R F c j) (j : Fin n) :
    CInv R F (fun i => tgt R F c i) s j := by
  obtain ⟨-, hb, hc⟩ := hI j
  refine ⟨?_, ?_, ?_⟩
  · show Wbtw ℝ (tgt R F c j) (s.pos j) _
    rw [hdone j]; exact wbtw_self_left ℝ _ _
  · intro τ b cf hph
    obtain ⟨h0, h1, h2⟩ := hb τ b cf hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    show _ ∧ Wbtw ℝ (tgt R F c j) _ _ ∧ Wbtw ℝ (tgt R F c j) _ _
    rw [hdone j, ← hx]
    exact ⟨h0.trans (hdone j), wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩
  · intro y hph
    obtain ⟨h1, h2⟩ := hc y hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    show Wbtw ℝ (tgt R F c j) _ _ ∧ Wbtw ℝ (tgt R F c j) _ _
    rw [hdone j, ← hx]
    exact ⟨wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩

open MobilityMatters.Survey.Gathering in
/-- **A pending move is completed**: a robot moving to `y` stands at `y` at some later time. -/
private theorem cert_arrives {n : ℕ} {out : EventAbs.Snap n Unit → Fin n → Bool → Unit × P}
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun out g tr bit ev) (j : Fin n)
    (a : ℕ) (y : P) (h : (g a).ph j = .moving y) : ∃ t ≥ a, (g (t + 1)).pos j = y := by
  have key : ∀ m, (g (a + m)).ph j = .moving y ∨ ∃ t ≥ a, (g (t + 1)).pos j = y := by
    intro m
    induction m with
    | zero => exact Or.inl h
    | succ m ih =>
      rcases ih with ih | ih
      · have hs : g (a + (m + 1)) = EventAbs.gstep out (g (a + m)) (tr (a + m)) (bit (a + m))
            (ev (a + m)) := hR.step (a + m)
        rcases cert_gstep_cases out (g (a + m)) (tr (a + m)) (bit (a + m)) (ev (a + m)) j with
          ⟨-, h2⟩ | ⟨y', h1, h2, -⟩ | ⟨y', h1, -, h3⟩ | ⟨h1, -⟩ | ⟨τ, b, cf, h1, -⟩
        · left; rw [hs, h2, ih]
        · left; rw [ih] at h1; cases h1; rw [hs, h2]
        · right; rw [ih] at h1; cases h1
          exact ⟨a + m, by omega, by rw [hR.step]; exact h3⟩
        · rw [ih] at h1; cases h1
        · rw [ih] at h1; cases h1
      · exact Or.inr ih
  obtain ⟨t, ht, hev, y', hy'⟩ := hR.fair j a
  rcases key (t - a) with h' | h'
  · rw [show a + (t - a) = t by omega] at h'
    refine ⟨t, ht, ?_⟩
    rw [hR.step, hev]
    simp [EventAbs.gstep, h']
  · exact h'

open MobilityMatters.Survey.Gathering in
/-- **Every batch ends**: from an invariant time of the batch from `c`, some later time has every
robot at its target, with the invariant still holding. -/
private theorem cert_batch_ends {n : ℕ} {R : CompassRule} {F : Multiset P}
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun (R.out F) g tr bit ev)
    (c : Fin n → P)
    (hkeep : ∀ c', BatchInter R F c c' → ∀ i, tgt R F c' i = tgt R F c i)
    (t0 : ℕ) (hI : ∀ j, CInv R F c (g t0) j) :
    ∃ T ≥ t0, (∀ j, (g T).pos j = tgt R F c j) ∧ ∀ j, CInv R F c (g T) j := by
  by_contra hne
  push Not at hne
  have hall : ∀ m, (∀ j, CInv R F c (g (t0 + m)) j) ∧
      ∃ i, (g (t0 + m)).pos i ≠ tgt R F c i := by
    intro m
    induction m with
    | zero =>
      refine ⟨hI, ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne t0 le_rfl h
      exact hi (hI i)
    | succ m ih =>
      have hI' : ∀ j, CInv R F c (g (t0 + m + 1)) j := fun j => by
        rw [hR.step]; exact (cinv_step R F c hkeep _ _ _ _ ih.1 ih.2 j).1
      refine ⟨hI', ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne (t0 + m + 1) (by omega) h
      exact hi (hI' i)
  have hinv : ∀ t ≥ t0, (∀ j, CInv R F c (g t) j) ∧ ∃ i, (g t).pos i ≠ tgt R F c i := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hall m
  have hmono : ∀ j, ∀ a, t0 ≤ a → ∀ m, dist ((g (a + m)).pos j) (tgt R F c j) ≤
      dist ((g a).pos j) (tgt R F c j) := by
    intro j a ha m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := hinv (a + m) (by omega)
      have h2 := (cinv_step R F c hkeep _ (tr (a + m)) (bit (a + m)) (ev (a + m)) h.1 h.2 j).2
      rw [← hR.step] at h2
      exact h2.trans ih
  have hmono' : ∀ j a b, t0 ≤ a → a ≤ b → dist ((g b).pos j) (tgt R F c j) ≤
      dist ((g a).pos j) (tgt R F c j) := by
    intro j a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hmono j a ha m
  obtain ⟨j, hj⟩ : ∃ j, ∀ t ≥ t0, (g t).pos j ≠ tgt R F c j := by
    by_contra h
    push Not at h
    choose tj htj using h
    obtain ⟨i, hi⟩ := (hinv (t0 + Finset.univ.sup tj) (by omega)).2
    apply hi
    have hle : tj i ≤ t0 + Finset.univ.sup tj :=
      le_trans (Finset.le_sup (Finset.mem_univ i)) (by omega)
    have := hmono' i (tj i) _ (htj i).1 hle
    rw [(htj i).2, dist_self] at this
    exact dist_le_zero.1 this
  have hstep : ∀ T ≥ t0, ∃ T' ≥ t0, dist ((g T').pos j) (tgt R F c j) ≤
      dist ((g T).pos j) (tgt R F c j) - 1 := by
    intro T hT
    obtain ⟨l, k, hl, hlk, hph, hev⟩ := EventAbs.activity hR j T
    have hk1 := EventAbs.target_after hR hph hev
    have hlI := hinv l (by omega)
    have hx : tgt R F (g l).pos j = tgt R F c j :=
      hkeep (g l).pos ⟨fun i => mem_segment_iff_wbtw.2 (hlI.1 i).1, hlI.2⟩ j
    have hkI := hinv k (by omega)
    have hpk : (g l).pos j = (g k).pos j := ((hkI.1 j).2.1 _ _ _ hph).1
    obtain ⟨y, hy⟩ : ∃ y, y = stopPoint ((g k).pos j) (tgt R F c j) (tr l j) 1 := ⟨_, rfl⟩
    have hk1' : (g (k + 1)).ph j = .moving y := by
      rw [hk1, hy]
      show EventAbs.GPh.moving
        (stopPoint ((g l).pos j) (tgt R F (g l).pos j) (tr l j) 1) = _
      rw [hx, hpk]
    obtain ⟨t, ht, hpos⟩ := cert_arrives hR j (k + 1) y hk1'
    refine ⟨t + 1, by omega, ?_⟩
    rw [hpos]
    rcases stopPoint_reaches_or_far ((g k).pos j) (tgt R F c j) (tr l j) 1 with h | h
    · exact absurd (hpos.trans (hy.trans h)) (hj (t + 1) (by omega))
    · rw [← hy] at h
      have hw : Wbtw ℝ ((g k).pos j) y (tgt R F c j) := by
        rw [hy]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      have := hw.dist_add_dist
      have := hmono' j T k hT (by omega)
      linarith
  have hiter : ∀ m : ℕ, ∃ T ≥ t0, dist ((g T).pos j) (tgt R F c j) ≤
      dist ((g t0).pos j) (tgt R F c j) - m := by
    intro m
    induction m with
    | zero => exact ⟨t0, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hd⟩ := ih
      obtain ⟨T', hT', hd'⟩ := hstep T hT
      exact ⟨T', hT', by push_cast; linarith⟩
  obtain ⟨T, -, hd⟩ := hiter (⌊dist ((g t0).pos j) (tgt R F c j)⌋₊ + 1)
  have := Nat.lt_floor_add_one (dist ((g t0).pos j) (tgt R F c j))
  push_cast at hd
  linarith [dist_nonneg (x := (g T).pos j) (y := tgt R F c j)]

open MobilityMatters.Survey.Gathering in
/-- A **fixed** global state for `c`: every robot stands at its place in `c`, and every held
snapshot and pending move leads there. -/
def CFix {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P) (s : EventAbs.GS n Unit) :
    Prop :=
  ∀ j, s.pos j = c j ∧ (∀ τ b cf, s.ph j = .looked τ b cf → (cf j).1 = c j ∧
      (R.out F cf j b).2 = c j) ∧ ∀ y, s.ph j = .moving y → y = c j

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- A configuration on which the rule moves nobody stays fixed. -/
private theorem cfix_step {n : ℕ} (R : CompassRule) (F : Multiset P) (c : Fin n → P)
    (hagree : ∀ j, tgt R F c j = c j) (s : EventAbs.GS n Unit) (tr : Fin n → ℝ)
    (bit : Fin n → Bool) (e : Ev n P) (hF : CFix R F c s) :
    CFix R F c (EventAbs.gstep (R.out F) s tr bit e) := by
  have hpos : s.pos = c := funext fun i => (hF i).1
  intro j
  have hcase := cert_gstep_cases (R.out F) s tr bit e j
  generalize EventAbs.gstep (R.out F) s tr bit e = s' at hcase ⊢
  obtain ⟨ha, hb, hc⟩ := hF j
  rcases hcase with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨τ, b, cf, h1, h2, h3⟩
  · rw [h1, h2]; exact ⟨ha, hb, hc⟩
  · have hy := hc y h1
    rw [ha, hy, segment_same] at h3
    rw [h2]
    exact ⟨h3, fun _ _ _ h => (by cases h), fun y' h => by cases h; exact hy⟩
  · rw [h2, h3]
    exact ⟨hc y h1, fun _ _ _ h => (by cases h), fun y' h => by cases h⟩
  · rw [h2, h3]
    refine ⟨ha, fun τ b cf h => ?_, fun y h => by cases h⟩
    cases h
    refine ⟨ha, ?_⟩
    show tgt R F s.pos j = c j
    rw [hpos]; exact hagree j
  · obtain ⟨hcf, ho⟩ := hb τ b cf h1
    rw [h2, h3]
    refine ⟨ha, fun _ _ _ h => (by cases h), fun y h => ?_⟩
    cases h
    rw [hcf, ho]
    have := stopPoint_mem_segment (c j) (c j) τ 1
    rw [segment_same] at this
    exact this

open MobilityMatters.Survey.Gathering in
/-- **The batches of a certificate end in the pattern**: from an invariant time of the batch from
a good configuration, the positions become constant on a configuration similar to `F`. -/
private theorem cert_goal {n : ℕ} {R : CompassRule} {F : Multiset P} (cert : Cert R F n)
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun (R.out F) g tr bit ev) :
    ∀ m, ∀ c t, cert.Good c m → (∀ j, CInv R F c (g t) j) →
      ∃ T, (∀ i, ∀ t ≥ T, (g t).pos i = (g T).pos i) ∧ Specs.SimilarTo (g T).pos F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c t hG hI
  by_cases hfix : ∀ j, tgt R F c j = c j
  · have hagree : ∀ j, tgt R F c j = c j := hfix
    have hF0 : CFix R F c (g t) := by
      intro j
      obtain ⟨ha, hb, hc⟩ := hI j
      rw [hfix j] at ha
      have hp := (wbtw_self_iff ℝ).1 ha
      refine ⟨hp, fun τ b cf h => ?_, fun y h => ?_⟩
      · obtain ⟨h0, -, h2⟩ := hb τ b cf h
        rw [hfix j] at h2
        exact ⟨h0.trans hp, (wbtw_self_iff ℝ).1 h2⟩
      · obtain ⟨-, h2⟩ := hc y h
        rw [hfix j] at h2
        exact (wbtw_self_iff ℝ).1 h2
    have hS : ∀ u, CFix R F c (g (t + u)) := by
      intro u
      induction u with
      | zero => exact hF0
      | succ u ihu =>
        rw [show t + (u + 1) = t + u + 1 by omega, hR.step]
        exact cfix_step R F c hagree _ _ _ _ ihu
    refine ⟨t, fun i t' ht' => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht'
      rw [(hS u i).1, (hF0 i).1]
    · have : (g t).pos = c := funext fun i => (hF0 i).1
      rw [this]; exact cert.final c m hG hfix
  · push Not at hfix
    obtain ⟨m', hlt, hG'⟩ := cert.next c m hG hfix
    obtain ⟨T, -, hdone, hIT⟩ := cert_batch_ends hR c (cert.keep c m hG) t hI
    exact ih m' hlt _ T hG' (cinv_rebase R F c (g T) hIT hdone)

/-- **A certificate forms the pattern**: every fair `EventAbs` run from distinct idle starts
stops on a configuration similar to `F`. -/
theorem formsAt_of_cert (R : CompassRule) (F : Multiset P)
    (h : ∀ n, F.card = n → Nonempty (Cert R F n)) : R.FormsAt F := by
  intro n start hcard hinj g tr bit ev hR h0
  obtain ⟨cert⟩ := h n hcard
  have hpos0 : (g 0).pos = start := by rw [h0]
  have hph0 : ∀ j, (g 0).ph j = .idle := by intro j; rw [h0]
  obtain ⟨m, hG⟩ := cert.start start hinj
  exact cert_goal cert hR m start 0 hG fun j =>
    ⟨by rw [hpos0]; exact wbtw_self_left ℝ _ _,
      fun τ b cf h => (by rw [hph0] at h; cases h), fun y h => by rw [hph0] at h; cases h⟩

/-! ## The lexicographic order of the compass -/

/-- The lexicographic key of a point: first `x` (East), then `y` (North). -/
def key (p : P) : ℝ ×ₗ ℝ := toLex (p 0, p 1)

private theorem key_lt {p q : P} : key p < key q ↔ p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1 :=
  Prod.Lex.toLex_lt_toLex

private theorem key_le {p q : P} : key p ≤ key q ↔ p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 ≤ q 1 :=
  Prod.Lex.toLex_le_toLex

private theorem ext_coord {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

private theorem key_inj {p q : P} (h : key p = key q) : p = q := by
  have h' : (p 0, p 1) = (q 0, q 1) := toLex.injective h
  exact ext_coord (congrArg Prod.fst h') (congrArg Prod.snd h')

private theorem key_x {p q : P} (h : key p ≤ key q) : p 0 ≤ q 0 := by
  rcases key_le.1 h with h | h
  · exact h.le
  · exact h.1.le

private theorem aff_apply (s : ℝ) (p a : P) (j : Fin 2) : (s • p + a) j = s * p j + a j := by
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem aff_lt {s : ℝ} (hs : 0 < s) {x y a : ℝ} : s * x + a < s * y + a ↔ x < y := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith) hs.le
  · intro h
    have := mul_lt_mul_of_pos_left h hs
    linarith

private theorem aff_eq {s : ℝ} (hs : 0 < s) {x y a : ℝ} : s * x + a = s * y + a ↔ x = y := by
  constructor
  · intro h
    exact mul_left_cancel₀ hs.ne' (by linarith)
  · rintro rfl
    rfl

private theorem key_aff_lt {s : ℝ} (hs : 0 < s) (a p q : P) :
    key (s • p + a) < key (s • q + a) ↔ key p < key q := by
  simp only [key_lt, aff_apply, aff_lt hs, aff_eq hs]

private theorem key_aff_le {s : ℝ} (hs : 0 < s) (a p q : P) :
    key (s • p + a) ≤ key (s • q + a) ↔ key p ≤ key q := by
  rw [← not_lt, ← not_lt, key_aff_lt hs]

/-- A point of a segment lies between its ends in the lexicographic order. -/
private theorem key_seg {p t r : P} (h : key p ≤ key t) (hr : r ∈ segment ℝ p t) :
    key p ≤ key r ∧ key r ≤ key t := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hr
  have ea : a = 1 - b := by linarith
  subst ea
  have h0 : ∀ j : Fin 2, ((1 - b) • p + b • t) j = (1 - b) * p j + b * t j := fun j => by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases key_le.1 h with hx | ⟨hx, hy⟩
  · constructor
    · rcases hb.eq_or_lt with hb0 | hb0
      · subst hb0; simp
      · refine key_le.2 (Or.inl ?_)
        rw [h0]; nlinarith
    · rcases ha.eq_or_lt with ha0 | ha0
      · have : b = 1 := by linarith
        subst this; simp
      · refine key_le.2 (Or.inl ?_)
        rw [h0]; nlinarith
  · constructor
    · refine key_le.2 (Or.inr ⟨?_, ?_⟩)
      · rw [h0, ← hx]; ring
      · rw [h0]; nlinarith
    · refine key_le.2 (Or.inr ⟨?_, ?_⟩)
      · rw [h0, ← hx]; ring
      · rw [h0]; nlinarith

private theorem key_seg' {p t r : P} (h : key t ≤ key p) (hr : r ∈ segment ℝ p t) :
    key t ≤ key r ∧ key r ≤ key p :=
  key_seg h (by rw [segment_symm]; exact hr)

/-! ## The rule on a sorted configuration -/

section Seq

variable {n : ℕ} (h : 3 ≤ n) (φ e : Fin n → P)

/-- The first rank. -/
def a0 : Fin n := ⟨0, by omega⟩
/-- The last rank but one. -/
def aM : Fin n := ⟨n - 2, by omega⟩
/-- The last rank. -/
def aL : Fin n := ⟨n - 1, by omega⟩

/-- The scale: the width of the configuration over the width of the pattern. -/
noncomputable def scl : ℝ := (e (aL h) 0 - e (a0 h) 0) / (φ (aL h) 0 - φ (a0 h) 0)

/-- The target of the rank `i`. -/
noncomputable def aim (i : Fin n) : P := e (a0 h) + scl h φ e • (φ i - φ (a0 h))

/-- The break case: all robots but the last on one vertical line, the last one too close to it. -/
def Brk : Prop := e (aM h) 0 = e (a0 h) 0 ∧ e (aL h) 0 - e (a0 h) 0 < e (aM h) 1 - e (a0 h) 1

/-- The target of the last robot in the break case. -/
noncomputable def brkPt : P := !₂[e (a0 h) 0 + (e (aM h) 1 - e (a0 h) 1), e (aL h) 1]

/-- The rank `i` is the one that moves, for the targets `t`. -/
def Mov (e t : Fin n → P) (i : Fin n) : Prop :=
  (key (e i) < key (t i) ∧ ∀ j, i < j → key (t j) ≤ key (e j)) ∨
  (key (t i) < key (e i) ∧ (∀ j, key (t j) ≤ key (e j)) ∧ ∀ j, j < i → key (e j) ≤ key (t j))

/-- The destination of the rank `i`, three robots or more. -/
noncomputable def nx (i : Fin n) : P :=
  if Brk h e then (if i = aL h then brkPt h e else e i)
  else if Mov e (aim h φ e) i then aim h φ e i else e i

/-- The measure: `n + 1` in the break case, else the number of robots not on their targets. -/
noncomputable def mu : ℕ :=
  if Brk h e then n + 1 else (Finset.univ.filter (fun i => e i ≠ aim h φ e i)).card

variable {φ e}

private theorem aim_apply (i : Fin n) (j : Fin 2) :
    aim h φ e i j = e (a0 h) j + scl h φ e * (φ i j - φ (a0 h) j) := by
  simp [aim, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private theorem brkPt_x : brkPt h e 0 = e (a0 h) 0 + (e (aM h) 1 - e (a0 h) 1) := by
  simp [brkPt]

private theorem brkPt_y : brkPt h e 1 = e (aL h) 1 := by simp [brkPt]

private theorem a0_lt_aM : a0 h < aM h := Fin.mk_lt_mk.2 (by omega)
private theorem aM_lt_aL : aM h < aL h := Fin.mk_lt_mk.2 (by omega)
private theorem le_aL (i : Fin n) : i ≤ aL h := Fin.le_def.2 (by have := i.2; simp only [aL]; omega)
private theorem a0_le (i : Fin n) : a0 h ≤ i := Fin.le_def.2 (Nat.zero_le _)

private theorem width_pos (hφ : StrictMono fun i => φ i 0) : 0 < φ (aL h) 0 - φ (a0 h) 0 :=
  sub_pos.2 (hφ ((a0_lt_aM h).trans (aM_lt_aL h)))

private theorem scl_pos (hφ : StrictMono fun i => φ i 0) (he : StrictMono fun i => key (e i))
    (hB : ¬ Brk h e) : 0 < scl h φ e := by
  refine div_pos ?_ (width_pos h hφ)
  by_contra hw
  have h1 := key_lt.1 (he (a0_lt_aM h))
  have h2 := key_x (he (aM_lt_aL h)).le
  rcases h1 with h1 | ⟨h1, h1'⟩
  · linarith
  · exact hB ⟨h1.symm, by linarith⟩

private theorem aim_a0 : aim h φ e (a0 h) = e (a0 h) := by simp [aim]

private theorem aim_aL (hφ : StrictMono fun i => φ i 0) : aim h φ e (aL h) 0 = e (aL h) 0 := by
  rw [aim_apply, scl, div_mul_cancel₀ _ (width_pos h hφ).ne']; ring

private theorem aim_x_mono (hφ : StrictMono fun i => φ i 0) (hs : 0 < scl h φ e) {i j : Fin n}
    (hij : i < j) : aim h φ e i 0 < aim h φ e j 0 := by
  rw [aim_apply, aim_apply]
  have := mul_lt_mul_of_pos_left (hφ hij) hs
  simp only at this
  linarith

private theorem aim_mono (hφ : StrictMono fun i => φ i 0) (hs : 0 < scl h φ e) :
    StrictMono fun i => key (aim h φ e i) :=
  fun _ _ hij => key_lt.2 (Or.inl (aim_x_mono h hφ hs hij))

private theorem mov_unique {t : Fin n → P} {i j : Fin n} (hi : Mov e t i) (hj : Mov e t j) :
    i = j := by
  rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2, hi3⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2, hj3⟩
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd hj1 (not_lt.2 (hi2 j hij))
    · exact hij
    · exact absurd hi1 (not_lt.2 (hj2 i hij))
  · exact absurd hi1 (not_lt.2 (hj2 i))
  · exact absurd hj1 (not_lt.2 (hi2 j))
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd hi1 (not_lt.2 (hj3 i hij))
    · exact hij
    · exact absurd hj1 (not_lt.2 (hi3 j hij))

private theorem mov_ne {t : Fin n → P} {i : Fin n} (hi : Mov e t i) : t i ≠ e i := by
  intro heq
  rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rw [heq] at hi <;> exact lt_irrefl _ hi

private theorem exists_largest (p : Fin n → Prop) (hp : ∃ i, p i) :
    ∃ m, p m ∧ ∀ j, m < j → ¬ p j := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter p).exists_max_image id
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun j hj hpj =>
    absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpj⟩)) (not_le.2 hj)⟩

private theorem exists_smallest (p : Fin n → Prop) (hp : ∃ i, p i) :
    ∃ m, p m ∧ ∀ j, j < m → ¬ p j := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter p).exists_min_image id
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun j hj hpj =>
    absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpj⟩)) (not_le.2 hj)⟩

private theorem mov_exists {t : Fin n → P} (hne : ∃ i, t i ≠ e i) : ∃ i, Mov e t i := by
  by_cases hU : ∃ i, key (e i) < key (t i)
  · obtain ⟨m, hm, hmax⟩ := exists_largest (fun i => key (e i) < key (t i)) hU
    exact ⟨m, Or.inl ⟨hm, fun j hj => not_lt.1 (hmax j hj)⟩⟩
  · have hall : ∀ j, key (t j) ≤ key (e j) := fun j => not_lt.1 fun hc => hU ⟨j, hc⟩
    obtain ⟨i, hi⟩ := hne
    obtain ⟨m, hm, hmin⟩ := exists_smallest (fun i => key (t i) < key (e i))
      ⟨i, lt_of_le_of_ne (hall i) (fun hk => hi (key_inj hk))⟩
    exact ⟨m, Or.inr ⟨hm, hall, fun j hj => not_lt.1 (hmin j hj)⟩⟩

/-- **One robot on its way changes nothing**: the order, the targets and the case are kept. -/
private theorem core (hφ : StrictMono fun i => φ i 0) (he : StrictMono fun i => key (e i))
    (hB : ¬ Brk h e) {m : Fin n} (hm : Mov e (aim h φ e) m) {e' : Fin n → P}
    (hem : e' m ∈ segment ℝ (e m) (aim h φ e m)) (hoth : ∀ i, i ≠ m → e' i = e i) :
    (StrictMono fun i => key (e' i)) ∧ aim h φ e' = aim h φ e ∧ ¬ Brk h e' := by
  have hs := scl_pos h hφ he hB
  have ht := aim_mono h hφ hs
  have hm0 : a0 h ≠ m := by
    rintro rfl
    exact mov_ne hm (aim_a0 h)
  have h0 : e' (a0 h) = e (a0 h) := hoth _ hm0
  have hL : e' (aL h) 0 = e (aL h) 0 := by
    by_cases hLm : aL h = m
    · subst hLm
      obtain ⟨a, b, -, -, hab, hr⟩ := hem
      rw [← hr]
      have := aim_aL (e := e) h hφ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, this]
      rw [← add_mul, hab, one_mul]
    · rw [hoth _ hLm]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    show key (e' i) < key (e' j)
    by_cases hi : i = m
    · subst hi
      rw [hoth j hij.ne']
      rcases hm with ⟨h1, h2⟩ | ⟨h1, -, -⟩
      · exact ((key_seg h1.le hem).2.trans_lt (ht hij)).trans_le (h2 j hij)
      · exact (key_seg' h1.le hem).2.trans_lt (he hij)
    · rw [hoth i hi]
      by_cases hj : j = m
      · subst hj
        rcases hm with ⟨h1, -⟩ | ⟨h1, -, h3⟩
        · exact (he hij).trans_le (key_seg h1.le hem).1
        · exact ((h3 i hij).trans_lt (ht hij)).trans_le (key_seg' h1.le hem).1
      · rw [hoth j hj]; exact he hij
  · funext i
    simp only [aim, scl, h0, hL]
  · rintro ⟨hb1, hb2⟩
    apply hB
    by_cases hM : aM h = m
    · have hx : e (a0 h) 0 ≤ e (aM h) 0 := key_x (he (a0_lt_aM h)).le
      have hx' : e (a0 h) 0 < aim h φ e (aM h) 0 := by
        have := aim_x_mono h hφ hs (a0_lt_aM h)
        rwa [aim_a0] at this
      subst hM
      obtain ⟨a, b, ha, hb, hab, hr⟩ := hem
      have hc : ∀ j : Fin 2, e' (aM h) j = a * e (aM h) j + b * aim h φ e (aM h) j := fun j => by
        rw [← hr]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h0, hc] at hb1
      have hb0 : b = 0 := by
        rcases hb.eq_or_lt with hb0 | hb0
        · exact hb0.symm
        · have h1 : (a + b) * e (a0 h) 0 = e (a0 h) 0 := by rw [hab, one_mul]
          have h2 := mul_nonneg ha (sub_nonneg.2 hx)
          have h3 := mul_pos hb0 (sub_pos.2 hx')
          nlinarith
      subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      rw [hL, h0, hc] at hb2
      exact ⟨by linarith, by linarith⟩
    · rw [hoth _ hM, h0] at hb1
      rw [hL, h0, hoth _ hM] at hb2
      exact ⟨hb1, hb2⟩

private theorem core_mov {t e' : Fin n → P} {m : Fin n} (hm : Mov e t m)
    (hem : e' m ∈ segment ℝ (e m) (t m)) (hne : e' m ≠ t m) (hoth : ∀ i, i ≠ m → e' i = e i) :
    Mov e' t m := by
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨lt_of_le_of_ne (key_seg h1.le hem).2 fun hk => hne (key_inj hk),
      fun j hj => by rw [hoth j hj.ne']; exact h2 j hj⟩
  · refine Or.inr ⟨lt_of_le_of_ne (key_seg' h1.le hem).1 fun hk => hne (key_inj hk).symm,
      fun j => ?_, fun j hj => by rw [hoth j hj.ne]; exact h3 j hj⟩
    by_cases hj : j = m
    · subst hj; exact (key_seg' h1.le hem).1
    · rw [hoth j hj]; exact h2 j

/-- The break case: the last robot goes right, the order is kept. -/
private theorem brk_mono (he : StrictMono fun i => key (e i)) (hB : Brk h e) {e' : Fin n → P}
    (hem : e' (aL h) ∈ segment ℝ (e (aL h)) (brkPt h e)) (hoth : ∀ i, i ≠ aL h → e' i = e i) :
    StrictMono fun i => key (e' i) := by
  have hlt : key (e (aL h)) ≤ key (brkPt h e) := by
    refine key_le.2 (Or.inl ?_)
    rw [brkPt_x]; linarith [hB.2]
  intro i j hij
  show key (e' i) < key (e' j)
  have hi : i ≠ aL h := fun hi => absurd (le_aL h j) (not_le.2 (hi ▸ hij))
  rw [hoth i hi]
  by_cases hj : j = aL h
  · subst hj
    exact (he hij).trans_le (key_seg hlt hem).1
  · rw [hoth j hj]; exact he hij

private theorem nx_brk (hB : Brk h e) (i : Fin n) :
    nx h φ e i = if i = aL h then brkPt h e else e i := by rw [nx, ite_eq_left hB]

private theorem nx_mov (hB : ¬ Brk h e) {m : Fin n} (hm : Mov e (aim h φ e) m) (i : Fin n) :
    nx h φ e i = if i = m then aim h φ e i else e i := by
  rw [nx, ite_eq_right hB]
  by_cases hi : i = m
  · subst hi; rw [ite_eq_left hm, ite_eq_left rfl]
  · rw [ite_eq_right hi, ite_eq_right fun hi' => hi (mov_unique hi' hm)]

private theorem nx_keep (hφ : StrictMono fun i => φ i 0) (he : StrictMono fun i => key (e i))
    {e' : Fin n → P} (hseg : ∀ i, e' i ∈ segment ℝ (e i) (nx h φ e i))
    (hun : ∃ i, e' i ≠ nx h φ e i) :
    (StrictMono fun i => key (e' i)) ∧ ∀ i, nx h φ e' i = nx h φ e i := by
  by_cases hB : Brk h e
  · have hoth : ∀ i, i ≠ aL h → e' i = e i := by
      intro i hi
      have := hseg i
      rw [nx_brk h hB, ite_eq_right hi, segment_same] at this
      exact this
    have hem := hseg (aL h)
    rw [nx_brk h hB, ite_eq_left rfl] at hem
    have hmono := brk_mono h he hB hem hoth
    have h0 : e' (a0 h) = e (a0 h) := hoth _ ((a0_lt_aM h).trans (aM_lt_aL h)).ne
    have hM : e' (aM h) = e (aM h) := hoth _ (aM_lt_aL h).ne
    have hne : e' (aL h) ≠ brkPt h e := by
      obtain ⟨i, hi⟩ := hun
      rw [nx_brk h hB] at hi
      by_cases hiL : i = aL h
      · subst hiL; rwa [ite_eq_left rfl] at hi
      · rw [ite_eq_right hiL] at hi; exact absurd (hoth i hiL) hi
    obtain ⟨a, b, ha, hb, hab, hr⟩ := hem
    have hc : ∀ j : Fin 2, e' (aL h) j = a * e (aL h) j + b * brkPt h e j := fun j => by
      rw [← hr]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hy : e' (aL h) 1 = e (aL h) 1 := by
      rw [hc, brkPt_y, ← add_mul, hab, one_mul]
    have ha0 : 0 < a := by
      rcases ha.eq_or_lt with ha0 | ha0
      · exfalso
        have hb1 : b = 1 := by linarith
        apply hne
        rw [← hr, ← ha0, hb1]; simp
      · exact ha0
    have hB' : Brk h e' := by
      refine ⟨by rw [hM, h0]; exact hB.1, ?_⟩
      have h2 := hB.2
      rw [h0, hM, hc, brkPt_x]
      have hb1 : b = 1 - a := by linarith
      subst hb1
      nlinarith
    refine ⟨hmono, fun i => ?_⟩
    rw [nx_brk h hB', nx_brk h hB]
    by_cases hi : i = aL h
    · rw [ite_eq_left hi, ite_eq_left hi]; simp only [brkPt, h0, hM, hy]
    · rw [ite_eq_right hi, ite_eq_right hi]; exact hoth i hi
  · have hmv : ∃ m, Mov e (aim h φ e) m := by
      by_contra hno
      obtain ⟨i, hi⟩ := hun
      have hnx : nx h φ e i = e i := by
        rw [nx, ite_eq_right hB, ite_eq_right fun hm => hno ⟨i, hm⟩]
      have := hseg i
      rw [hnx, segment_same] at this
      rw [hnx] at hi
      exact hi this
    obtain ⟨m, hm⟩ := hmv
    have hoth : ∀ i, i ≠ m → e' i = e i := by
      intro i hi
      have := hseg i
      rw [nx_mov h hB hm, ite_eq_right hi, segment_same] at this
      exact this
    have hem := hseg m
    rw [nx_mov h hB hm, ite_eq_left rfl] at hem
    have hne : e' m ≠ aim h φ e m := by
      obtain ⟨i, hi⟩ := hun
      rw [nx_mov h hB hm] at hi
      by_cases him : i = m
      · subst him; rwa [ite_eq_left rfl] at hi
      · rw [ite_eq_right him] at hi; exact absurd (hoth i him) hi
    obtain ⟨h1, h2, h3⟩ := core h hφ he hB hm hem hoth
    refine ⟨h1, fun i => ?_⟩
    have hm' : Mov e' (aim h φ e') m := by rw [h2]; exact core_mov hm hem hne hoth
    rw [nx_mov h h3 hm', nx_mov h hB hm, h2]
    by_cases hi : i = m
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]; exact hoth i hi

private theorem nx_next (hφ : StrictMono fun i => φ i 0) (he : StrictMono fun i => key (e i))
    (hne : ∃ i, nx h φ e i ≠ e i) :
    (StrictMono fun i => key (nx h φ e i)) ∧ mu h φ (nx h φ e) < mu h φ e := by
  by_cases hB : Brk h e
  · have hoth : ∀ i, i ≠ aL h → nx h φ e i = e i := fun i hi => by
      rw [nx_brk h hB, ite_eq_right hi]
    have hL : nx h φ e (aL h) = brkPt h e := by rw [nx_brk h hB, ite_eq_left rfl]
    have hB' : ¬ Brk h (nx h φ e) := by
      rintro ⟨-, h2⟩
      rw [hL, hoth _ (aM_lt_aL h).ne, hoth _ ((a0_lt_aM h).trans (aM_lt_aL h)).ne, brkPt_x] at h2
      linarith
    refine ⟨brk_mono h he hB (by rw [hL]; exact right_mem_segment ℝ _ _) hoth, ?_⟩
    rw [mu, mu, ite_eq_left hB, ite_eq_right hB']
    refine Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans ?_)
    simp
  · have hmv : ∃ m, Mov e (aim h φ e) m := by
      by_contra hno
      obtain ⟨i, hi⟩ := hne
      exact hi (by rw [nx, ite_eq_right hB, ite_eq_right fun hm => hno ⟨i, hm⟩])
    obtain ⟨m, hm⟩ := hmv
    have hoth : ∀ i, i ≠ m → nx h φ e i = e i := fun i hi => by
      rw [nx_mov h hB hm, ite_eq_right hi]
    have hem : nx h φ e m = aim h φ e m := by rw [nx_mov h hB hm, ite_eq_left rfl]
    obtain ⟨h1, h2, h3⟩ := core h hφ he hB hm (e' := nx h φ e)
      (by rw [hem]; exact right_mem_segment ℝ _ _) hoth
    refine ⟨h1, ?_⟩
    rw [mu, mu, ite_eq_right hB, ite_eq_right h3, h2]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨m, ?_, ?_⟩)
    · intro i hi
      have hi' := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
      by_cases him : i = m
      · subst him; exact absurd hem hi'
      · rwa [hoth i him] at hi'
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ m, (mov_ne hm).symm⟩
    · intro hi
      exact (Finset.mem_filter.1 hi).2 hem

private theorem nx_final (hφ : StrictMono fun i => φ i 0) (he : StrictMono fun i => key (e i))
    (hfix : ∀ i, nx h φ e i = e i) : 0 < scl h φ e ∧ ∀ i, e i = aim h φ e i := by
  have hB : ¬ Brk h e := by
    intro hB
    have h1 := hfix (aL h)
    rw [nx_brk h hB, ite_eq_left rfl] at h1
    have h2 := brkPt_x (e := e) h
    rw [h1] at h2
    linarith [hB.2]
  refine ⟨scl_pos h hφ he hB, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := hno
  obtain ⟨m, hm⟩ := mov_exists (e := e) (t := aim h φ e) ⟨i, hi.symm⟩
  have h1 := hfix m
  rw [nx_mov h hB hm, ite_eq_left rfl] at h1
  exact mov_ne hm h1

private theorem nx_equivariant {s : ℝ} (hs : 0 < s) (a : P) (i : Fin n) :
    nx h φ (fun j => s • e j + a) i = s • nx h φ e i + a := by
  have hscl : scl h φ (fun j => s • e j + a) = s * scl h φ e := by
    simp only [scl, aff_apply]; ring
  have haim : ∀ j, aim h φ (fun j => s • e j + a) j = s • aim h φ e j + a := by
    intro j
    simp only [aim, hscl, smul_add, smul_smul]; abel
  have hB : Brk h (fun j => s • e j + a) ↔ Brk h e := by
    have e1 : ∀ x y c : ℝ, (s * x + c) - (s * y + c) = s * (x - y) := fun x y c => by ring
    simp only [Brk, aff_apply, aff_eq hs, e1, mul_lt_mul_iff_right₀ hs]
  have hM : Mov (fun j => s • e j + a) (aim h φ (fun j => s • e j + a)) i ↔
      Mov e (aim h φ e) i := by
    simp only [Mov, haim, key_aff_lt hs, key_aff_le hs]
  have hP : brkPt h (fun j => s • e j + a) = s • brkPt h e + a := by
    apply ext_coord
    · rw [aff_apply, brkPt_x, brkPt_x]; simp only [aff_apply]; ring
    · rw [aff_apply, brkPt_y, brkPt_y, aff_apply]
  unfold nx
  simp only [hB, hM, hP, haim]
  split_ifs <;> rfl

end Seq

/-- The destination of the rank `i` of a sorted configuration `e`, for every team. -/
noncomputable def nxt {n : ℕ} (φ e : Fin n → P) (i : Fin n) : P :=
  if h : 3 ≤ n then nx h φ e i else e i

/-! ## Similarities and the turned pattern -/

/-- The direct similarity `x ↦ p + z (x - u)`, `z = a + b i`. -/
noncomputable def csim (a b : ℝ) (p u x : P) : P :=
  !₂[p 0 + (a * (x 0 - u 0) - b * (x 1 - u 1)), p 1 + (b * (x 0 - u 0) + a * (x 1 - u 1))]

private theorem csim_x (a b : ℝ) (p u x : P) :
    csim a b p u x 0 = p 0 + (a * (x 0 - u 0) - b * (x 1 - u 1)) := by simp [csim]

private theorem csim_y (a b : ℝ) (p u x : P) :
    csim a b p u x 1 = p 1 + (b * (x 0 - u 0) + a * (x 1 - u 1)) := by simp [csim]

private theorem csim_isSimilarity {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (p u : P) :
    Specs.IsSimilarity (csim a b p u) := by
  refine ⟨√(a ^ 2 + b ^ 2), Real.sqrt_pos.2 hab, fun x y => ?_⟩
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Real.sqrt_mul hab.le]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, csim_x, csim_y]
  ring

private theorem isSimilarity_comp {σ τ : P → P} (hσ : Specs.IsSimilarity σ)
    (hτ : Specs.IsSimilarity τ) : Specs.IsSimilarity (σ ∘ τ) := by
  obtain ⟨r, hr, h1⟩ := hσ
  obtain ⟨s, hs, h2⟩ := hτ
  exact ⟨r * s, mul_pos hr hs, fun x y => by
    rw [Function.comp, Function.comp, h1, h2, mul_assoc]⟩

/-- **The turned pattern**: a pattern of distinct points has a similar copy whose points have
pairwise distinct `x`-coordinates, listed by `x`. -/
theorem exists_turned (F : Multiset P) (hF : F.Nodup) : ∃ φ : Fin F.card → P,
    (StrictMono fun i => φ i 0) ∧ ∃ σ, Specs.IsSimilarity σ ∧ strongSnapshot φ = F.map σ := by
  let S : Finset P := F.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image fun q : P × P => (q.1 0 - q.2 0) / (q.2 1 - q.1 1))
  let f : P → ℝ := fun x => x 0 + t * x 1
  have hf : Set.InjOn f S := by
    intro p hp q hq hpq
    have hpq' : p 0 + t * p 1 = q 0 + t * q 1 := hpq
    by_cases hy : q 1 - p 1 = 0
    · have hy' : p 1 = q 1 := by linarith
      rw [hy'] at hpq'
      exact ext_coord (by linarith) hy'
    · refine absurd (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩) ht
      rw [div_eq_iff hy]; linarith
  have hcard : (S.image f).card = F.card := by
    rw [Finset.card_image_of_injOn hf]
    exact Multiset.toFinset_card_of_nodup hF
  let em := (S.image f).orderEmbOfFin hcard
  have hem : ∀ i, ∃ p ∈ S, f p = em i := fun i =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard i)
  choose p hpS hpf using hem
  have hpinj : Function.Injective p := fun i j hij => em.injective (by rw [← hpf, ← hpf, hij])
  have hmap : (Finset.univ.val.map p : Multiset P) = F := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (Multiset.Nodup.map hpinj Finset.univ.nodup)).2 fun x hx => ?_) (by simp)
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.mem_toFinset.1 (hpS i)
  refine ⟨fun i => csim 1 (-t) 0 0 (p i), fun i j hij => ?_, csim 1 (-t) 0 0,
    csim_isSimilarity (by positivity) _ _, ?_⟩
  · have h1 : em i < em j := em.strictMono hij
    rw [← hpf, ← hpf] at h1
    have h2 : p i 0 + t * p i 1 < p j 0 + t * p j 1 := h1
    show csim 1 (-t) 0 0 (p i) 0 < csim 1 (-t) 0 0 (p j) 0
    rw [csim_x, csim_x]
    simp only [PiLp.zero_apply]
    linarith
  · conv_rhs => rw [← hmap]
    rw [Multiset.map_map]; rfl

/-- The turned pattern the program uses. -/
noncomputable def turned (F : Multiset P) : Fin F.card → P :=
  if hF : F.Nodup then (exists_turned F hF).choose else fun _ => 0

private theorem turned_spec {F : Multiset P} (hF : F.Nodup) : (StrictMono fun i => turned F i 0) ∧
    ∃ σ, Specs.IsSimilarity σ ∧ strongSnapshot (turned F) = F.map σ := by
  rw [turned, dite_eq_left hF]
  exact (exists_turned F hF).choose_spec

/-- At most two robots on distinct points already form every pattern of distinct points. -/
private theorem small_similar {n : ℕ} (hn : n < 3) {e φ : Fin n → P} (he : Function.Injective e)
    (hφ : Function.Injective φ) :
    ∃ σ, Specs.IsSimilarity σ ∧ strongSnapshot e = (strongSnapshot φ).map σ := by
  suffices hs : ∃ σ, Specs.IsSimilarity σ ∧ ∀ i, e i = σ (φ i) by
    obtain ⟨σ, h1, h2⟩ := hs
    refine ⟨σ, h1, ?_⟩
    rw [strongSnapshot, strongSnapshot, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => h2 i
  interval_cases n
  · exact ⟨id, ⟨1, one_pos, fun x y => (one_mul _).symm⟩, fun i => i.elim0⟩
  · refine ⟨csim 1 0 (e 0) (φ 0), csim_isSimilarity (by norm_num) _ _, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    apply ext_coord
    · rw [csim_x]; ring
    · rw [csim_y]; ring
  · have hu : φ 0 ≠ φ 1 := fun hh => absurd (hφ hh) (by decide)
    have hp : e 0 ≠ e 1 := fun hh => absurd (he hh) (by decide)
    have pos : ∀ {x y : P}, x ≠ y → 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
      intro x y hxy
      by_contra hc
      have h0 : (y 0 - x 0) = 0 := by
        apply pow_eq_zero_iff (two_ne_zero) |>.1
        nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      have h1 : (y 1 - x 1) = 0 := by
        apply pow_eq_zero_iff (two_ne_zero) |>.1
        nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
      exact hxy (ext_coord (by linarith) (by linarith))
    have hN := pos hu
    have hD := pos hp
    obtain ⟨d0, hd0⟩ : ∃ d, d = φ 1 0 - φ 0 0 := ⟨_, rfl⟩
    obtain ⟨d1, hd1⟩ : ∃ d, d = φ 1 1 - φ 0 1 := ⟨_, rfl⟩
    obtain ⟨g0, hg0⟩ : ∃ d, d = e 1 0 - e 0 0 := ⟨_, rfl⟩
    obtain ⟨g1, hg1⟩ : ∃ d, d = e 1 1 - e 0 1 := ⟨_, rfl⟩
    rw [← hd0, ← hd1] at hN
    rw [← hg0, ← hg1] at hD
    refine ⟨csim ((g0 * d0 + g1 * d1) / (d0 ^ 2 + d1 ^ 2)) ((g1 * d0 - g0 * d1) / (d0 ^ 2 + d1 ^ 2))
      (e 0) (φ 0), csim_isSimilarity ?_ _ _, fun i => ?_⟩
    · have : ((g0 * d0 + g1 * d1) / (d0 ^ 2 + d1 ^ 2)) ^ 2 +
          ((g1 * d0 - g0 * d1) / (d0 ^ 2 + d1 ^ 2)) ^ 2 =
          (g0 ^ 2 + g1 ^ 2) / (d0 ^ 2 + d1 ^ 2) := by
        have := hN.ne'
        field_simp
        ring
      rw [this]
      exact div_pos hD hN
    · have hN' := hN.ne'
      fin_cases i
      · apply ext_coord
        · show e 0 0 = csim _ _ _ _ (φ 0) 0
          rw [csim_x]; ring
        · show e 0 1 = csim _ _ _ _ (φ 0) 1
          rw [csim_y]; ring
      · apply ext_coord
        · show e 1 0 = csim _ _ _ _ (φ 1) 0
          rw [csim_x, ← hd0, ← hd1]
          have : (g0 * d0 + g1 * d1) / (d0 ^ 2 + d1 ^ 2) * d0 -
              (g1 * d0 - g0 * d1) / (d0 ^ 2 + d1 ^ 2) * d1 = g0 := by
            field_simp
            ring
          rw [this, hg0]; ring
        · show e 1 1 = csim _ _ _ _ (φ 1) 1
          rw [csim_y, ← hd0, ← hd1]
          have : (g1 * d0 - g0 * d1) / (d0 ^ 2 + d1 ^ 2) * d0 +
              (g0 * d0 + g1 * d1) / (d0 ^ 2 + d1 ^ 2) * d1 = g1 := by
            field_simp
            ring
          rw [this, hg1]; ring

private theorem nxt_final {F : Multiset P} (hF : F.Nodup) {e : Fin F.card → P}
    (he : StrictMono fun i => key (e i)) (hfix : ∀ i, nxt (turned F) e i = e i) :
    Specs.SimilarTo e F := by
  obtain ⟨hφ, σ, hσ, hmap⟩ := turned_spec hF
  have hs : ∃ τ, Specs.IsSimilarity τ ∧
      strongSnapshot e = (strongSnapshot (turned F)).map τ := by
    by_cases h : 3 ≤ F.card
    · obtain ⟨hs, haim⟩ := nx_final h hφ he fun i => by
        have := hfix i
        rwa [nxt, dite_eq_left h] at this
      refine ⟨csim (scl h (turned F) e) 0 (e (a0 h)) (turned F (a0 h)),
        csim_isSimilarity (by positivity) _ _, ?_⟩
      rw [strongSnapshot, strongSnapshot, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => (haim i).trans ?_
      apply ext_coord
      · rw [Function.comp, csim_x, aim_apply]; ring
      · rw [Function.comp, csim_y, aim_apply]; ring
    · exact small_similar (not_le.1 h) (fun i j hij => he.injective (congrArg key hij))
        (fun i j hij => hφ.injective (congrArg (fun p : P => p 0) hij))
  obtain ⟨τ, hτ, hs⟩ := hs
  exact ⟨τ ∘ σ, isSimilarity_comp hτ hσ, by rw [hs, hmap, Multiset.map_map]⟩

/-! ## The rule -/

/-- **The destination**: sort the observed points, take the own rank, move by `nxt`; a robot that
does not see as many points as the pattern has stays. -/
noncomputable def cdest (F : Multiset P) (S : Finset P) (p : P) : P :=
  if h : ∃ q : (Fin F.card → P) × Fin F.card,
      (StrictMono fun i => key (q.1 i)) ∧ S = Finset.univ.image q.1 ∧ q.1 q.2 = p
  then nxt (turned F) h.choose.1 h.choose.2 else p

private theorem sorted_unique {n : ℕ} {e e' : Fin n → P} (he : StrictMono fun i => key (e i))
    (he' : StrictMono fun i => key (e' i)) (himg : Finset.univ.image e = Finset.univ.image e') :
    e = e' := by
  have hr : Set.range e = Set.range e' := by
    have := congrArg (fun S : Finset P => (S : Set P)) himg
    simpa using this
  have hk : (fun i => key (e i)) = fun i => key (e' i) := by
    refine (StrictMono.range_inj_of_wellFoundedLT he he').1 ?_
    have h1 : Set.range (fun i => key (e i)) = key '' Set.range e := Set.range_comp key e
    have h2 : Set.range (fun i => key (e' i)) = key '' Set.range e' := Set.range_comp key e'
    rw [h1, h2, hr]
  exact funext fun i => key_inj (congrFun hk i)

private theorem cdest_eq (F : Multiset P) {e : Fin F.card → P} (he : StrictMono fun i => key (e i))
    (i : Fin F.card) : cdest F (Finset.univ.image e) (e i) = nxt (turned F) e i := by
  have h : ∃ q : (Fin F.card → P) × Fin F.card, (StrictMono fun i => key (q.1 i)) ∧
      Finset.univ.image e = Finset.univ.image q.1 ∧ q.1 q.2 = e i := ⟨(e, i), he, rfl, rfl⟩
  rw [cdest, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have hee : h.choose.1 = e := (sorted_unique he h1 h2).symm
  have hii : h.choose.2 = i := by
    rw [hee] at h3
    exact he.injective (congrArg key h3)
  rw [hee, hii]

private theorem aff_sorted {n : ℕ} {e : Fin n → P} (he : StrictMono fun i => key (e i)) {s : ℝ}
    (hs : 0 < s) (a : P) : StrictMono fun i => key (s • e i + a) :=
  fun _ _ hij => (key_aff_lt hs a _ _).2 (he hij)

/-- The destination commutes with translations and positive scalings. -/
theorem cdest_equivariant (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ) (hs : 0 < s) :
    cdest F (S.image (fun x => s • x + a)) (s • p + a) = s • cdest F S p + a := by
  by_cases h : ∃ q : (Fin F.card → P) × Fin F.card,
      (StrictMono fun i => key (q.1 i)) ∧ S = Finset.univ.image q.1 ∧ q.1 q.2 = p
  · obtain ⟨⟨e, i⟩, he, rfl, rfl⟩ := h
    simp only
    rw [cdest_eq F he, Finset.image_image]
    refine (cdest_eq F (aff_sorted he hs a) i).trans ?_
    unfold nxt
    split_ifs with h3
    · exact nx_equivariant h3 hs a i
    · rfl
  · have h' : ¬ ∃ q : (Fin F.card → P) × Fin F.card, (StrictMono fun i => key (q.1 i)) ∧
        S.image (fun x => s • x + a) = Finset.univ.image q.1 ∧ q.1 q.2 = s • p + a := by
      rintro ⟨⟨e, i⟩, he, hS, hp⟩
      apply h
      have hinv : ∀ x : P, s⁻¹ • (s • x + a) + (-(s⁻¹ • a)) = x := fun x => by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; abel
      refine ⟨(fun j => s⁻¹ • e j + (-(s⁻¹ • a)), i), aff_sorted he (inv_pos.2 hs) _, ?_, ?_⟩
      · have h1 : S = (S.image (fun x => s • x + a)).image (fun y => s⁻¹ • y + (-(s⁻¹ • a))) := by
          rw [Finset.image_image]
          conv_lhs => rw [← Finset.image_id (s := S)]
          exact Finset.image_congr fun x _ => (hinv x).symm
        rw [h1, hS, Finset.image_image]
        rfl
      · show s⁻¹ • e i + (-(s⁻¹ • a)) = p
        rw [show e i = s • p + a from hp, hinv]
    rw [cdest, dite_eq_right h', cdest, dite_eq_right h]

/-- **The rule of the program.** -/
noncomputable def compassRule : CompassRule := ⟨cdest, cdest_equivariant⟩

/-- Every configuration of distinct points can be sorted. -/
private theorem exists_sort {n : ℕ} (c : Fin n → P) (hc : Function.Injective c) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono fun i => key (c (σ i)) := by
  refine ⟨Tuple.sort (fun i => key (c i)), ?_⟩
  have h1 : Monotone fun i => key (c (Tuple.sort (fun i => key (c i)) i)) :=
    Tuple.monotone_sort (fun i => key (c i))
  exact h1.strictMono_of_injective fun i j hij =>
    (Tuple.sort (fun i => key (c i))).injective (hc (key_inj hij))

private theorem tgt_sorted (F : Multiset P) (c : Fin F.card → P) (σ : Equiv.Perm (Fin F.card))
    (hσ : StrictMono fun i => key (c (σ i))) (i : Fin F.card) :
    tgt compassRule F c (σ i) = nxt (turned F) (fun j => c (σ j)) i := by
  have himg : Finset.univ.image c = Finset.univ.image (fun j => c (σ j)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨σ.symm j, by rw [Equiv.apply_symm_apply]; exact hj⟩,
      fun ⟨j, hj⟩ => ⟨σ j, hj⟩⟩
  show cdest F (Finset.univ.image c) (c (σ i)) = _
  rw [himg]
  exact cdest_eq F hσ i

/-- The measure of a sorted configuration, for every team. -/
noncomputable def muN {n : ℕ} (φ e : Fin n → P) : ℕ := if h : 3 ≤ n then mu h φ e else 0

private theorem similar_perm {n : ℕ} {c : Fin n → P} {F : Multiset P} (σ : Equiv.Perm (Fin n))
    (hs : Specs.SimilarTo (fun i => c (σ i)) F) : Specs.SimilarTo c F := by
  obtain ⟨τ, h1, h2⟩ := hs
  refine ⟨τ, h1, ?_⟩
  rw [← h2, strongSnapshot, strongSnapshot]
  have hu : (Finset.univ.val.map σ : Multiset (Fin n)) = Finset.univ.val := by
    have := congrArg Finset.val (Finset.map_univ_equiv σ)
    rwa [Finset.map_val] at this
  conv_lhs => rw [← hu]
  rw [Multiset.map_map]
  rfl

/-- **The certificate of the rule**: every configuration of distinct points is good. -/
theorem compass_cert (F : Multiset P) (hF : F.Nodup) : Nonempty (Cert compassRule F F.card) := by
  have hφ := (turned_spec hF).1
  refine ⟨{
    Good := fun c m => ∃ σ : Equiv.Perm (Fin F.card), (StrictMono fun i => key (c (σ i))) ∧
      muN (turned F) (fun i => c (σ i)) = m
    final := ?_, keep := ?_, next := ?_, start := ?_ }⟩
  · rintro c m ⟨σ, hσ, -⟩ hfix
    exact similar_perm σ (nxt_final hF hσ fun i => by rw [← tgt_sorted F c σ hσ]; exact hfix (σ i))
  · rintro c m ⟨σ, hσ, -⟩ c' ⟨hseg, i₀, hi₀⟩ i
    have hseg' : ∀ i, c' (σ i) ∈ segment ℝ (c (σ i)) (nxt (turned F) (fun j => c (σ j)) i) :=
      fun i => by rw [← tgt_sorted F c σ hσ]; exact hseg (σ i)
    have hne : c' (σ (σ.symm i₀)) ≠ nxt (turned F) (fun j => c (σ j)) (σ.symm i₀) := by
      rw [← tgt_sorted F c σ hσ, Equiv.apply_symm_apply]; exact hi₀
    by_cases h : 3 ≤ F.card
    · simp only [nxt, dite_eq_left h] at hseg' hne
      obtain ⟨h1, h2⟩ := nx_keep h hφ hσ (e' := fun j => c' (σ j)) hseg' ⟨_, hne⟩
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [tgt_sorted F c' σ h1, tgt_sorted F c σ hσ, nxt, nxt, dite_eq_left h, dite_eq_left h]
      exact h2 j
    · simp only [nxt, dite_eq_right h] at hseg' hne
      have := hseg' (σ.symm i₀)
      rw [segment_same] at this
      exact absurd this hne
  · rintro c m ⟨σ, hσ, rfl⟩ ⟨i₀, hi₀⟩
    have hne : nxt (turned F) (fun j => c (σ j)) (σ.symm i₀) ≠ c (σ (σ.symm i₀)) := by
      rw [← tgt_sorted F c σ hσ, Equiv.apply_symm_apply]; exact hi₀
    by_cases h : 3 ≤ F.card
    · simp only [nxt, dite_eq_left h] at hne
      obtain ⟨h1, h2⟩ := nx_next h hφ hσ ⟨_, hne⟩
      have heq : (fun i => tgt compassRule F c (σ i)) =
          nx h (turned F) (fun j => c (σ j)) := by
        funext i; rw [tgt_sorted F c σ hσ, nxt, dite_eq_left h]
      refine ⟨_, ?_, σ, ?_, rfl⟩
      · rw [heq]; simp only [muN, dite_eq_left h]; exact h2
      · intro i j hij
        show key (tgt compassRule F c (σ i)) < key (tgt compassRule F c (σ j))
        rw [congrFun heq i, congrFun heq j]; exact h1 hij
    · simp only [nxt, dite_eq_right h] at hne
      exact absurd rfl hne
  · intro c hc
    obtain ⟨σ, hσ⟩ := exists_sort c hc
    exact ⟨_, σ, hσ, rfl⟩

/-- **The rule forms every pattern of distinct points**, for every team. -/
theorem compassRule_forms : compassRule.Forms := fun F hF =>
  formsAt_of_cert compassRule F fun n hn => by subst hn; exact compass_cert F hF

/-! ## The two rows -/

/-- **[Flocchini2008Arbitrary] Theorem 4.1** at the variant's model: with a common compass, one
oblivious program without colours forms every pattern of distinct points, from every start of
distinct points, for every team, in every admitted ASYNC run with non-rigid moves. -/
theorem flocchini2008Arbitrary_compass_0 :
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_compass_0_at_model :=
  claim_of_forms compassRule compassRule_forms

/-- **No colours are needed** at the variant's model. -/
theorem optimal_colours_compass :
    Claims.pattern_formation.obligation_optimal_colours_compass_at_model :=
  ⟨flocchini2008Arbitrary_compass_0, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.PatternFormation.CompassAPF
