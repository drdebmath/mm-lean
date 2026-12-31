module

public import MobilityMatters.Survey.PatternFormation.Models.OpaqueLights
public import MobilityMatters.Formalization.Bound.PatternFormation.OpaqueLights
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# An ASYNC event abstraction for opaque luminous robots, with a bridge to `ClaimTOn`

Hub task 1990 (debasish, 29 Nov 2026), the engine prerequisite of hub task 932
([Bose2021Opaque] Thm 7).  The run abstractions used so far to prove `ClaimT` rows from the
abstract rounds of a program (`Assemble/Plane/EventAbs`, `OneAxisAPF/Bridge.claim_of_forms`)
hand every robot the whole configuration.  In an opaque model a robot sees only the robots that
`SeesOpaque` lets it see (`Assemble/Plane/Core.lean`, `sightLook`).  This file gives the
abstraction for that case.

* **The abstraction** (generic in the team `n`, the light type `L`, the visibility `vis`, the
  sight relation `sight` and the movement `mv`).  The global state `GS` holds the positions, the
  lights and a phase per robot.  A *Look* of an idle robot records the adversary's frame and
  travel and the global snapshot `cur g`.  A *Compute* applies the rule to the robot's **opaque
  view** of that snapshot, `oview vis sight Fr cf i`.  That view is built field by field as the
  engine's `sightLook` builds it (`view_sightLook`, by `rfl`): its own position and light, and the
  local positions and lights of the robots in sight (`mem_othersLights`, `mem_seen`, and
  `mem_inSight_unlimited` for unlimited visibility).  A view does not depend on robots out of
  sight (`oview_congr`).  `IsRun` adds fairness.  The activity lemmas of `EventAbs` carry over
  (`activity`, `light_after`, `target_after`).
* **The engine bridge** for the generated model `model_opaque_lights` of pattern formation
  (ASYNC, rigid, one axis, lights, point robots, opaque, unlimited visibility).  `abs_run`: an
  event of the engine maps to `gstep` (the internal state is dropped, since the engine's *Compute*
  never reads it).  `claimTOn_of_forms`: a uniform program with at most 6 colours whose abstract
  opaque runs from every admitted start of a class form the pattern and stop
  (`OpaqueFormsOn`) proves `ClaimTOn model_opaque_lights` on that class.  `row_of_forms` is the
  row `obligation_Bose2021Opaque_opaque_lights_0_at_model`, for the class `¬ MirrorPairedStart`.
* **Sanity witnesses.** Take three collinear robots `lineThree`.  Robot 0 does not see robot 2
  (`lineThree_hidden`), so robot 0's view and the light it computes do not depend on robot 2's
  light (`lineThree_hidden_light`, `lineThree_run_hidden`).  With full visibility robot 2's
  light is in the view (`lineThree_transparent_sees`).
* **Full visibility.** With the trivial sight the view is the engine's transparent view
  (`view_lightLook`).  When nothing is hidden, the opaque and transparent views agree
  (`oview_opaque_of_unhidden`), and an opaque abstract run is a transparent one
  (`isRun_transparent_of_unhidden`).  With two robots nothing is ever hidden
  (`isRun_transparent_two`).

Status: PROVED (engine infrastructure; no survey row is booked here).  `row_of_forms` reduces
the row to `OpaqueFormsOn`, which is the algorithmic content of [Bose2021Opaque] Algs 1-4 and
remains for hub task 932.  Deviation: the bridge is stated for `model_opaque_lights` only.  The
abstraction itself does not depend on the model, but `abs_run` relies on `PlaneAlgo.system`
reducing at concrete axes, so another opaque lights model needs its own copy of `abs_run` and
`claimTOn_of_forms` (about 150 lines).
-/

namespace MobilityMatters.Assemble.Plane.OpaqueEventAbs

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane

set_option linter.unusedSectionVars false

noncomputable section

variable {n : ℕ} {L : Type} [DecidableEq L]

/-! ## Snapshots, sight and the opaque view -/

/-- A snapshot in global coordinates: the position and the light of every robot. -/
abbrev OSnap (n : ℕ) (L : Type) := Fin n → P × L

/-- The sight of opaque point robots, written as the engine writes it for the body `point`
(`PlaneBody.sight`); it is `SeesOpaque` (`opaqueSight_iff`). -/
def opaqueSight (n : ℕ) : Config n → Fin n → Fin n → Prop :=
  fun c i j => PlaneBody.sight .point c i j

theorem opaqueSight_iff (c : Config n) (i j : Fin n) : opaqueSight n c i j ↔ SeesOpaque c i j :=
  Iff.rfl

/-- The robots that robot `i` has in sight in the snapshot `cf`: the engine's `sightRobots`. -/
def inSight (vis : MobilityMatters.Plane.Visibility) (sight : Config n → Fin n → Fin n → Prop)
    (cf : OSnap n L) (i : Fin n) : Finset (Fin n) :=
  sightRobots vis sight (fun j => (cf j).1) i

/-- **The opaque view** of robot `i` of the snapshot `cf`, in the frame `Fr`: the engine's view
of `sightLook` (light access `both`, no multiplicity detection), field by field. -/
def oview (vis : MobilityMatters.Plane.Visibility) (sight : Config n → Fin n → Fin n → Prop)
    (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n L) (i : Fin n) : LightView .none L n where
  own := Fr.toLocal (cf i).1
  seen := Multiplicity.observe .none (sightPositions vis sight Fr (fun j => (cf j).1) i)
  ownLight := some (cf i).2
  othersLights := Multiplicity.observe .none
    ((Fr.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots vis sight Fr (fun j => (cf j).1) (fun j => (cf j).2) i)

/-- **The engine's opaque *Look*, read by a program, is the opaque view.** -/
theorem view_sightLook (vis : MobilityMatters.Plane.Visibility)
    (sight : Config n → Fin n → Fin n → Prop) (c : ℕ) (a : PlaneAdv n) (cf : Fin n → P × Fin c)
    (i : Fin n) :
    planeSnapshot.view (d := .none) (c := c) (n := n) .both
      (sightLook n .none vis .both c sight a cf i) = oview vis sight (a.frames i) cf i := rfl

/-- **The engine's transparent *Look*, read by a program, is the view with the trivial sight.** -/
theorem view_lightLook (vis : MobilityMatters.Plane.Visibility)
    (mv : MobilityMatters.Plane.Movement) (c : ℕ) (a : PlaneAdv n) (cf : Fin n → P × Fin c)
    (i : Fin n) :
    planeSnapshot.view (d := .none) (c := c) (n := n) .both
      ((planeLightSystem n .none vis mv .both c).look a cf i) =
      oview vis (fun _ _ _ => True) (a.frames i) cf i := by
  have h : sightRobots vis (fun _ _ _ => True) (fun j => (cf j).1) i =
      visibleRobots vis (fun j => (cf j).1) i := by
    unfold sightRobots
    ext j
    simp only [Finset.mem_filter, and_true]
  simp only [oview, sightPositions, sightColoredRobots]
  rw [h]
  rfl

/-- With unlimited visibility, robot `i` has `j` in sight exactly when `j` is another robot and
no third robot lies between them. -/
theorem mem_inSight_unlimited (cf : OSnap n L) (i j : Fin n) :
    j ∈ inSight .unlimited (opaqueSight n) cf i ↔
      j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j := by
  simp [inSight, sightRobots, visibleRobots, MobilityMatters.Plane.Visibility.Sees, SeesUnlimited,
    opaqueSight, PlaneBody.sight]

/-- The positions and lights in the view: the robot's own, and those of the robots in sight. -/
theorem mem_othersLights (vis : MobilityMatters.Plane.Visibility)
    (sight : Config n → Fin n → Fin n → Prop) (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n L)
    (i : Fin n) (x : P × L) :
    x ∈ (oview vis sight Fr cf i).othersLights ↔
      x = (Fr.toLocal (cf i).1, (cf i).2) ∨
        ∃ j ∈ inSight vis sight cf i, x = (Fr.toLocal (cf j).1, (cf j).2) := by
  show x ∈ Multiset.toFinset _ ↔ _
  rw [Multiset.mem_toFinset, Multiset.mem_cons]
  simp only [sightColoredRobots, Multiset.mem_map, Finset.mem_val, inSight]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h.symm⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h.symm⟩

/-- The positions in the view: the robot's own, and those of the robots in sight. -/
theorem mem_seen (vis : MobilityMatters.Plane.Visibility)
    (sight : Config n → Fin n → Fin n → Prop) (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n L)
    (i : Fin n) (q : P) :
    q ∈ (oview vis sight Fr cf i).seen ↔
      q = Fr.toLocal (cf i).1 ∨ ∃ j ∈ inSight vis sight cf i, q = Fr.toLocal (cf j).1 := by
  show q ∈ Multiset.toFinset _ ↔ _
  rw [Multiset.mem_toFinset]
  simp only [sightPositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, inSight]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h.symm⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h.symm⟩

/-- **A robot reads nothing out of sight**: two snapshots that agree on the robot, on the robots
it has in sight and on that set give the same view. -/
theorem oview_congr {vis : MobilityMatters.Plane.Visibility}
    {sight : Config n → Fin n → Fin n → Prop} {Fr : MobilityMatters.Plane.Frame}
    {cf cf' : OSnap n L} {i : Fin n} (hi : cf' i = cf i)
    (hS : inSight vis sight cf' i = inSight vis sight cf i)
    (hj : ∀ j ∈ inSight vis sight cf i, cf' j = cf j) :
    oview vis sight Fr cf' i = oview vis sight Fr cf i := by
  have hS' : sightRobots vis sight (fun j => (cf' j).1) i =
      sightRobots vis sight (fun j => (cf j).1) i := hS
  have hm1 : (sightRobots vis sight (fun j => (cf j).1) i).val.map
      (fun j => Fr.toLocal (cf' j).1) =
      (sightRobots vis sight (fun j => (cf j).1) i).val.map (fun j => Fr.toLocal (cf j).1) :=
    Multiset.map_congr rfl fun j hj' => by rw [hj j hj']
  have hm2 : (sightRobots vis sight (fun j => (cf j).1) i).val.map
      (fun j => (Fr.toLocal (cf' j).1, (cf' j).2)) =
      (sightRobots vis sight (fun j => (cf j).1) i).val.map
        (fun j => (Fr.toLocal (cf j).1, (cf j).2)) :=
    Multiset.map_congr rfl fun j hj' => by rw [hj j hj']
  simp only [oview, sightPositions, sightColoredRobots]
  rw [hS', hi, hm1, hm2]

/-- With the trivial sight, the robots in sight are the visible robots. -/
theorem inSight_true (vis : MobilityMatters.Plane.Visibility) (cf : OSnap n L) (i : Fin n) :
    inSight vis (fun _ _ _ => True) cf i = visibleRobots vis (fun j => (cf j).1) i := by
  unfold inSight sightRobots
  ext j
  simp only [Finset.mem_filter, and_true]

/-- **Nothing hidden, nothing lost**: when robot `i` sees every other robot opaquely, its robots in
sight are those of the trivial sight. -/
theorem inSight_opaque_of_unhidden (vis : MobilityMatters.Plane.Visibility) (cf : OSnap n L)
    (i : Fin n) (h : ∀ j, j ≠ i → SeesOpaque (fun l => (cf l).1) i j) :
    inSight vis (opaqueSight n) cf i = inSight vis (fun _ _ _ => True) cf i := by
  unfold inSight sightRobots
  ext j
  simp only [Finset.mem_filter, and_true]
  constructor
  · exact fun hj => hj.1
  · intro hj
    refine ⟨hj, h j ?_⟩
    simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj.1

/-- When robot `i` sees every other robot opaquely, its opaque view is the transparent one. -/
theorem oview_opaque_of_unhidden (vis : MobilityMatters.Plane.Visibility)
    (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n L) (i : Fin n)
    (h : ∀ j, j ≠ i → SeesOpaque (fun l => (cf l).1) i j) :
    oview vis (opaqueSight n) Fr cf i = oview vis (fun _ _ _ => True) Fr cf i := by
  have hS : sightRobots vis (opaqueSight n) (fun j => (cf j).1) i =
      sightRobots vis (fun _ _ _ => True) (fun j => (cf j).1) i :=
    inSight_opaque_of_unhidden vis cf i h
  simp only [oview, sightPositions, sightColoredRobots]
  rw [hS]

/-- **Two robots never hide each other.** -/
theorem unhidden_two (c : Config 2) (i j : Fin 2) (hji : j ≠ i) : SeesOpaque c i j := by
  intro l hli hlj
  exfalso
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-! ## The global abstraction -/

/-- The global phase of a robot: idle, holding the frame, the travel and the snapshot of its
*Look*, or moving to a target. -/
inductive GPh (n : ℕ) (L : Type) where
  | idle : GPh n L
  | looked (Fr : MobilityMatters.Plane.Frame) (τ : ℝ) (cf : OSnap n L) : GPh n L
  | moving (y : P) : GPh n L

/-- The global state: positions, lights and phases. -/
structure GS (n : ℕ) (L : Type) where
  pos : Fin n → P
  lt : Fin n → L
  ph : Fin n → GPh n L

theorem GS.ext' {a b : GS n L} (h1 : a.pos = b.pos) (h2 : a.lt = b.lt) (h3 : a.ph = b.ph) :
    a = b := by
  cases a; cases b; simp_all

/-- The current snapshot. -/
def cur (g : GS n L) : OSnap n L := fun j => (g.pos j, g.lt j)

/-- The target of a *Move* from `p` to the local destination `x` read in the frame `Fr`, with the
travel `τ` (the engine's `planeMove`). -/
def moveTo (mv : MobilityMatters.Plane.Movement) (Fr : MobilityMatters.Plane.Frame) (τ : ℝ)
    (p x : P) : P :=
  match mv with
  | .rigid => Fr.toGlobal x
  | .nonRigid δ => stopPoint p (Fr.toGlobal x) τ δ

variable (vis : MobilityMatters.Plane.Visibility) (sight : Config n → Fin n → Fin n → Prop)
  (mv : MobilityMatters.Plane.Movement) (rule : LightView .none L n → L × P)

open Classical in
/-- **The global effect of an event** (`fr`, `tr`: the frames and travels the adversary chooses
at a *Look*).  The *Compute* applies `rule` (new light, local destination) to the opaque view of
the snapshot of the *Look*. -/
def gstep (g : GS n L) (fr : Fin n → MobilityMatters.Plane.Frame) (tr : Fin n → ℝ) :
    Ev n P → GS n L
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked (fr i) (tr i) (cur g)) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked Fr τ cf =>
      { g with lt := Function.update g.lt i (rule (oview vis sight Fr cf i)).1
               ph := Function.update g.ph i
                 (.moving (moveTo mv Fr τ (cf i).1 (rule (oview vis sight Fr cf i)).2)) }
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y => if q ∈ segment ℝ (g.pos i) y then
        { g with pos := Function.update g.pos i q } else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y => { g with pos := Function.update g.pos i y
                            ph := Function.update g.ph i .idle }
    | _ => g

/-- **A fair run of the opaque abstraction.** -/
structure IsRun (g : ℕ → GS n L) (fr : ℕ → Fin n → MobilityMatters.Plane.Frame)
    (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P) : Prop where
  step : ∀ t, g (t + 1) = gstep vis sight mv rule (g t) (fr t) (tr t) (ev t)
  fair : ∀ i T, ∃ t ≥ T, ev t = .arrive i ∧ ∃ y, (g t).ph i = .moving y

/-! ## One robot across an event -/

variable {vis sight mv rule}

set_option linter.unnecessarySeqFocus false in
theorem gstep_ph_idle {g : GS n L} {fr : Fin n → MobilityMatters.Plane.Frame} {tr : Fin n → ℝ}
    {e : Ev n P} {j : Fin n} (h : g.ph j = .idle) :
    (gstep vis sight mv rule g fr tr e).ph j = .idle ∨
      (e = .look j ∧ (gstep vis sight mv rule g fr tr e).ph j = .looked (fr j) (tr j) (cur g)) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · by_cases hij : i = j
    · subst hij; right; refine ⟨rfl, ?_⟩; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  · by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

set_option linter.unnecessarySeqFocus false in
theorem gstep_ph_looked {g : GS n L} {fr : Fin n → MobilityMatters.Plane.Frame}
    {tr : Fin n → ℝ} {e : Ev n P} {j : Fin n} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ}
    {cf : OSnap n L} (h : g.ph j = .looked Fr τ cf) :
    (gstep vis sight mv rule g fr tr e).ph j = .looked Fr τ cf ∨ e = .compute j := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · by_cases hij : i = j
    · subst hij; right; rfl
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  · left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

theorem gstep_arrive_idle {g : GS n L} {fr : Fin n → MobilityMatters.Plane.Frame}
    {tr : Fin n → ℝ} {j : Fin n} {y : P} (h : g.ph j = .moving y) :
    (gstep vis sight mv rule g fr tr (.arrive j)).ph j = .idle := by
  simp [gstep, h]

theorem gstep_compute_lt {g : GS n L} {fr : Fin n → MobilityMatters.Plane.Frame}
    {tr : Fin n → ℝ} {j : Fin n} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ} {cf : OSnap n L}
    (h : g.ph j = .looked Fr τ cf) :
    (gstep vis sight mv rule g fr tr (.compute j)).lt j = (rule (oview vis sight Fr cf j)).1 := by
  simp [gstep, h]

theorem gstep_compute_ph {g : GS n L} {fr : Fin n → MobilityMatters.Plane.Frame}
    {tr : Fin n → ℝ} {j : Fin n} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ} {cf : OSnap n L}
    (h : g.ph j = .looked Fr τ cf) :
    (gstep vis sight mv rule g fr tr (.compute j)).ph j =
      .moving (moveTo mv Fr τ (cf j).1 (rule (oview vis sight Fr cf j)).2) := by
  simp [gstep, h]

/-! ## Runs -/

section Runs

variable {g : ℕ → GS n L} {fr : ℕ → Fin n → MobilityMatters.Plane.Frame} {tr : ℕ → Fin n → ℝ}
  {ev : ℕ → Ev n P} (hR : IsRun vis sight mv rule g fr tr ev)
include hR

theorem compute_after {i : Fin n} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ} {cf : OSnap n L}
    {y : P} :
    ∀ k s, (g s).ph i = .looked Fr τ cf → (g (s + k)).ph i = .moving y →
      ∃ c, s ≤ c ∧ c < s + k ∧ (g c).ph i = .looked Fr τ cf ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro s hs hb; rw [Nat.add_zero, hs] at hb; cases hb
  | succ k ih =>
    intro s hs hb
    rcases gstep_ph_looked (vis := vis) (sight := sight) (mv := mv) (rule := rule)
      (fr := fr s) (tr := tr s) (e := ev s) hs with h | h
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ :=
        ih (s + 1) h (by rw [show s + 1 + k = s + (k + 1) by ring]; exact hb)
      exact ⟨c, by omega, by omega, h3, h4⟩
    · exact ⟨s, le_rfl, by omega, hs, h⟩

theorem look_then_compute {i : Fin n} {y : P} :
    ∀ k a, (g a).ph i = .idle → (g (a + k)).ph i = .moving y →
      ∃ l c, a ≤ l ∧ l < c ∧
        (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro a ha hb; rw [Nat.add_zero, ha] at hb; cases hb
  | succ k ih =>
    intro a ha hb
    rcases gstep_ph_idle (vis := vis) (sight := sight) (mv := mv) (rule := rule)
      (fr := fr a) (tr := tr a) (e := ev a) ha with h | ⟨-, h⟩
    · rw [← hR.step] at h
      obtain ⟨l, c, h1, h2, h3, h4⟩ :=
        ih (a + 1) h (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨l, c, by omega, h2, h3, h4⟩
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ := compute_after hR k (a + 1) h
        (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨a, c, le_rfl, by omega, h3, h4⟩

/-- **Every robot keeps looking and computing**: after any time, it looks and then computes on
the snapshot of that *Look*. -/
theorem activity (i : Fin n) (T : ℕ) :
    ∃ l c, T ≤ l ∧ l < c ∧
      (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) ∧ ev c = .compute i := by
  obtain ⟨t₁, ht₁, he₁, y₁, hy₁⟩ := hR.fair i T
  have hidle : (g (t₁ + 1)).ph i = .idle := by rw [hR.step, he₁]; exact gstep_arrive_idle hy₁
  obtain ⟨t₂, ht₂, -, y₂, hy₂⟩ := hR.fair i (t₁ + 1)
  obtain ⟨l, c, h1, h2, h3, h4⟩ := look_then_compute hR (t₂ - (t₁ + 1)) (t₁ + 1) hidle
    (by rw [show t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ by omega]; exact hy₂)
  exact ⟨l, c, by omega, h2, h3, h4⟩

/-- The light after a *Compute*: the rule's light on the opaque view. -/
theorem light_after {i : Fin n} {c : ℕ} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ}
    {cf : OSnap n L} (h1 : (g c).ph i = .looked Fr τ cf) (h2 : ev c = .compute i) :
    (g (c + 1)).lt i = (rule (oview vis sight Fr cf i)).1 := by
  rw [hR.step, h2]; exact gstep_compute_lt h1

/-- The target after a *Compute*: the rule's destination on the opaque view, read in the frame. -/
theorem target_after {i : Fin n} {c : ℕ} {Fr : MobilityMatters.Plane.Frame} {τ : ℝ}
    {cf : OSnap n L} (h1 : (g c).ph i = .looked Fr τ cf) (h2 : ev c = .compute i) :
    (g (c + 1)).ph i = .moving (moveTo mv Fr τ (cf i).1 (rule (oview vis sight Fr cf i)).2) := by
  rw [hR.step, h2]; exact gstep_compute_ph h1

end Runs

/-! ## Full visibility: the opaque abstraction when nothing is hidden -/

/-- Two sights that give the same views on the held snapshots give the same event. -/
theorem gstep_congr_sight {s₁ s₂ : Config n → Fin n → Fin n → Prop} (g : GS n L)
    (fr : Fin n → MobilityMatters.Plane.Frame) (tr : Fin n → ℝ) (e : Ev n P)
    (h : ∀ i Fr τ cf, g.ph i = .looked Fr τ cf → oview vis s₁ Fr cf i = oview vis s₂ Fr cf i) :
    gstep vis s₁ mv rule g fr tr e = gstep vis s₂ mv rule g fr tr e := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · rfl
  · cases hp : g.ph i with
    | looked Fr τ cf => simp only [gstep, hp, h i Fr τ cf hp]
    | idle => simp only [gstep, hp]
    | moving y => simp only [gstep, hp]
  · rfl
  · rfl

/-- A run is a run for another sight that gives the same views on the held snapshots. -/
theorem isRun_congr_sight {s₁ s₂ : Config n → Fin n → Fin n → Prop} {g : ℕ → GS n L}
    {fr : ℕ → Fin n → MobilityMatters.Plane.Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hR : IsRun vis s₁ mv rule g fr tr ev)
    (h : ∀ t i Fr τ cf, (g t).ph i = .looked Fr τ cf →
      oview vis s₁ Fr cf i = oview vis s₂ Fr cf i) :
    IsRun vis s₂ mv rule g fr tr ev :=
  ⟨fun t => (hR.step t).trans (gstep_congr_sight _ _ _ _ (h t)), hR.fair⟩

/-- **The specialisation to full visibility**: an opaque run in which no held snapshot hides a
robot from the robot that holds it is a run of the transparent abstraction (the trivial sight,
whose views are the engine's transparent views, `view_lightLook`). -/
theorem isRun_transparent_of_unhidden {g : ℕ → GS n L}
    {fr : ℕ → Fin n → MobilityMatters.Plane.Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hR : IsRun vis (opaqueSight n) mv rule g fr tr ev)
    (h : ∀ t i Fr τ cf, (g t).ph i = .looked Fr τ cf →
      ∀ j, j ≠ i → SeesOpaque (fun l => (cf l).1) i j) :
    IsRun vis (fun _ _ _ => True) mv rule g fr tr ev :=
  isRun_congr_sight hR fun t i Fr τ cf hph =>
    oview_opaque_of_unhidden vis Fr cf i (h t i Fr τ cf hph)

/-- With two robots, every opaque run is a transparent run. -/
theorem isRun_transparent_two {rule : LightView .none L 2 → L × P} {g : ℕ → GS 2 L}
    {fr : ℕ → Fin 2 → MobilityMatters.Plane.Frame} {tr : ℕ → Fin 2 → ℝ} {ev : ℕ → Ev 2 P}
    (hR : IsRun vis (opaqueSight 2) mv rule g fr tr ev) :
    IsRun vis (fun _ _ _ => True) mv rule g fr tr ev :=
  isRun_transparent_of_unhidden hR fun _ i _ _ _ _ j hji => unhidden_two _ i j hji

/-! ## Sanity witness: three collinear robots, one hidden -/

/-- A point of the plane from its coordinates. -/
def pt (x y : ℝ) : P := WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)

/-- Three robots on a line: `(0,0)`, `(1,0)`, `(2,0)`. -/
def lineThree : Config 3 := ![pt 0 0, pt 1 0, pt 2 0]

theorem pt_mem_openSegment : pt 1 0 ∈ openSegment ℝ (pt 0 0) (pt 2 0) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext k
  fin_cases k <;> simp [pt]

/-- **Robot 0 does not see robot 2**: robot 1 stands between them. -/
theorem lineThree_hidden : ¬ SeesOpaque lineThree 0 2 := by
  intro h
  exact h 1 (by decide) (by decide) (by simpa [lineThree] using pt_mem_openSegment)

/-- **Robot 0's view does not depend on robot 2's light.** -/
theorem lineThree_hidden_light (Fr : MobilityMatters.Plane.Frame) (lt : Fin 3 → L) (l₂ : L) :
    oview .unlimited (opaqueSight 3) Fr (fun j => (lineThree j, Function.update lt 2 l₂ j)) 0 =
      oview .unlimited (opaqueSight 3) Fr (fun j => (lineThree j, lt j)) 0 := by
  apply oview_congr
  · simp
  · rfl
  · intro j hj
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact lineThree_hidden ((mem_inSight_unlimited _ 0 2).1 hj).2
    simp [Function.update_of_ne hj2]

/-- With full visibility, robot 2's position and light are in robot 0's view. -/
theorem lineThree_transparent_sees (Fr : MobilityMatters.Plane.Frame) (lt : Fin 3 → L) :
    (Fr.toLocal (lineThree 2), lt 2) ∈
      (oview .unlimited (fun _ _ _ => True) Fr (fun j => (lineThree j, lt j)) 0).othersLights := by
  rw [mem_othersLights]
  right
  refine ⟨2, ?_, rfl⟩
  rw [inSight_true]
  simp [visibleRobots, MobilityMatters.Plane.Visibility.Sees, SeesUnlimited]

/-- From the idle start on the line, robot 0 looks and computes: its light is the rule's light on
its opaque view. -/
theorem lineThree_run_light (rule : LightView .none L 3 → L × P) (lt : Fin 3 → L)
    (fr : Fin 3 → MobilityMatters.Plane.Frame) (tr : Fin 3 → ℝ) :
    (gstep .unlimited (opaqueSight 3) mv rule
      (gstep .unlimited (opaqueSight 3) mv rule ⟨lineThree, lt, fun _ => .idle⟩ fr tr (.look 0))
      fr tr (.compute 0)).lt 0 =
      (rule (oview .unlimited (opaqueSight 3) (fr 0) (fun j => (lineThree j, lt j)) 0)).1 := by
  simp [gstep]
  rfl

/-- **The hidden robot does not matter**: in the opaque abstract run, the light robot 0 computes
is the same whatever robot 2's light, for every rule. -/
theorem lineThree_run_hidden (rule : LightView .none L 3 → L × P) (lt : Fin 3 → L) (l₂ : L)
    (fr : Fin 3 → MobilityMatters.Plane.Frame) (tr : Fin 3 → ℝ) :
    (gstep .unlimited (opaqueSight 3) mv rule
      (gstep .unlimited (opaqueSight 3) mv rule ⟨lineThree, Function.update lt 2 l₂,
        fun _ => .idle⟩ fr tr (.look 0)) fr tr (.compute 0)).lt 0 =
    (gstep .unlimited (opaqueSight 3) mv rule
      (gstep .unlimited (opaqueSight 3) mv rule ⟨lineThree, lt, fun _ => .idle⟩ fr tr (.look 0))
      fr tr (.compute 0)).lt 0 := by
  rw [lineThree_run_light, lineThree_run_light, lineThree_hidden_light]

/-! ## The engine bridge: `model_opaque_lights` of pattern formation -/

section Bridge

open MobilityMatters.Formalization MobilityMatters.Survey.PatternFormation.Models

/-- The system of an algorithm of the variant. -/
abbrev SysO {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) :=
  PlaneAlgo.system axes_opaque_lights alg
/-- The engine's algorithm. -/
abbrev EngO {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) :=
  PlaneAlgo.algorithm axes_opaque_lights alg
/-- The engine's paths. -/
abbrev PthO {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) :=
  MobilityMatters.Assemble.PlaneEvents.planePaths axes_opaque_lights alg
/-- The engine's event states. -/
abbrev StO {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) :=
  EState (SysO alg) (planeState axes_opaque_lights.memory)

/-- **The abstract rule of an algorithm**: its colour and its local destination on a view. -/
def ruleOf {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) :
    LightView .none (Fin alg.c) k → Fin alg.c × P :=
  fun v => ((alg.compute v).2.1, (alg.compute v).2.2)

/-- The global phase of a phase of the event model. -/
def absPh {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) (j : Fin k) :
    Phase (SysO alg) → GPh k (Fin alg.c)
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).frames j)
      ((show PlaneAdv k from a).travel j) (fun l => ((cf l).1, (cf l).2))
  | .moving y => .moving y

/-- The global state of a state of the event model (the internal state is dropped). -/
def absS {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) (s : StO alg) : GS k (Fin alg.c) :=
  ⟨fun j => (s.conf j).1.1, fun j => (s.conf j).1.2, fun j => absPh alg j (s.phase j)⟩

theorem conf_upd {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k)
    (c : Configuration (SysO alg) (planeState axes_opaque_lights.memory)) (i j : Fin k)
    (v : ((SysO alg).Pos × (SysO alg).Light) × planeState axes_opaque_lights.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

/-- **The event model of the opaque variant is simulated by the opaque abstraction.** -/
theorem abs_run {k : ℕ} (alg : PlaneAlgo axes_opaque_lights k) (s : StO alg)
    (adv : (SysO alg).Adv) (ev : Ev k P) :
    absS alg (s.run (EngO alg) (PthO alg) adv ev) =
      gstep .unlimited (opaqueSight k) .rigid (ruleOf alg) (absS alg s)
        (show PlaneAdv k from adv).frames (show PlaneAdv k from adv).travel ev := by
  have hph' : ∀ j, (absS alg s).ph j = absPh alg j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      simp only [EState.run, gstep, hph, hph', absPh]
      refine GS.ext' rfl rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h
        simp only [absS, Function.update_self]
        rfl
      · simp [absS, Function.update_of_ne h]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPh]
    | moving y => simp only [EState.run, gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | looked a cf =>
      simp only [EState.run, gstep, hph, hph', absPh]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]
        rw [conf_upd]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absS]
        rw [conf_upd]
        by_cases h : j = i
        · subst h
          simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => Fin alg.c) j _
            (fun j => (s.conf j).1.2)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => Fin alg.c) h _
            (fun j => (s.conf j).1.2)).symm
      · show absPh alg j (Function.update s.phase i _ j) = Function.update (absS alg s).ph i _ j
        by_cases h : j = i
        · subst h
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPh]
    | moving y => simp only [EState.run, gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPh]
      split_ifs with h1 h2 h2
      · refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) rfl
        · simp only [absS]
          rw [conf_upd]
          by_cases h : j = i
          · subst h; simp only [↓reduceIte]
            exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
          · simp only [h, ↓reduceIte]
            exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
        · simp only [absS]
          rw [conf_upd]
          split_ifs with h
          · subst h; rfl
          · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPh]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPh]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]
        rw [conf_upd]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absS]
        rw [conf_upd]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absS, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPh]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPh]

/-- **The abstract hypothesis**: on every instance of the class `Pw` that the variant admits
(as many pattern points as robots, a distinct start, a pattern of distinct points), every fair
opaque abstract run of the program (rigid moves, unlimited visibility, one-axis frames) from the
idle start forms the pattern and stops (`GoalTerminating`). -/
def OpaqueFormsOn (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_opaque_lights) : Prop :=
  ∀ w : PlaneWorld, Pw w → w.2.pattern.card = w.1 → Function.Injective w.2.start →
    w.2.pattern.Nodup →
    ∀ (g : ℕ → GS w.1 (Fin u.c)) (fr : ℕ → Fin w.1 → MobilityMatters.Plane.Frame)
      (tr : ℕ → Fin w.1 → ℝ) (ev : ℕ → Ev w.1 P),
      IsRun .unlimited (opaqueSight w.1) .rigid (ruleOf ((u.run w.1).at w.2.pattern)) g fr tr ev →
      (∀ t i, (fr t i).R 0 1 = 0 ∧ (fr t i).R 1 1 = 1) →
      g 0 = ⟨w.2.start, fun _ => u.initLight, fun _ => .idle⟩ →
      Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) w.2.pattern

/-- **Every admitted event run** of the program on an instance of the class forms the pattern and
stops. -/
theorem event_solves (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_opaque_lights)
    (hF : OpaqueFormsOn Pw u) (w : PlaneWorld) (hP : Pw w)
    (r : PlaneEventRun axes_opaque_lights ((u.run w.1).at w.2.pattern)) (d : PlaneEventCrash r)
    (hcard : w.2.pattern.card = w.1) (hinj : Function.Injective w.2.start)
    (hnd : w.2.pattern.Nodup)
    (hadm : parts_opaque_lights.eventAdmitted axes_opaque_lights
      (PlaneInstance.initialConf axes_opaque_lights ((u.run w.1).at w.2.pattern) rfl w.2) r d) :
    Survey.PatternFormation.GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfr' : ∀ m i, ((show PlaneAdv w.1 from r.adv m).frames i).R 0 1 = 0 ∧
      ((show PlaneAdv w.1 from r.adv m).frames i).R 1 1 = 1 := fun m i =>
    mem_oneAxisFrames_similarity.1 (PlaneUnit.withUnit.left hfr m i)
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let alg := (u.run w.1).at w.2.pattern
  let g : ℕ → GS w.1 (Fin u.c) := fun t => absS alg (r.state t)
  have hIR : IsRun .unlimited (opaqueSight w.1) .rigid (ruleOf alg) g
      (fun t => (show PlaneAdv w.1 from r.adv t).frames)
      (fun t => (show PlaneAdv w.1 from r.adv t).travel) r.ev := by
    refine ⟨fun t => abs_run alg (r.state t) (r.adv t) (r.ev t), ?_⟩
    intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show absPh alg i ((r.state t).phase i) = _
    rw [hy]; rfl
  have hg0 : g 0 = ⟨w.2.start, fun _ => u.initLight, fun _ => .idle⟩ := by
    show absS alg ⟨r.c₀, fun _ => .idle⟩ = _
    rw [h0]; rfl
  exact hF w hP hcard hinj hnd g _ _ _ hIR hfr' hg0

/-- **The engine bridge**: a uniform program with at most 6 colours whose opaque abstract runs
form the pattern on every admitted instance of an inhabited class `Pw` proves `ClaimTOn` for the
model `model_opaque_lights` on that class. -/
theorem claimTOn_of_forms (Pw : PlaneWorld → Prop) (u : PlaneUniformProgram axes_opaque_lights)
    (hc : u.c ≤ 6) (hinh : ∃ w : model_opaque_lights.World, Pw w.1)
    (hF : OpaqueFormsOn Pw u) :
    ClaimTOn model_opaque_lights (fun w => Pw w.1) Bound.finite (Bound.atMost fun _ => 6)
      Bound.finite Bound.finite := by
  let uu : Compose.UniformAlgo (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
      goal_opaque_lights :=
    ⟨u, parts_opaque_lights.uniform_admissible axes_opaque_lights goal_opaque_lights rfl u⟩
  have hrun : ∀ w : model_opaque_lights.World,
      Compose.uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl) uu () w.1.1 =
      ⟨w.1.1, u.run w.1.1, uu.2 _ w.2.1⟩ := by
    intro w
    have hkT : TeamOk goal_opaque_lights.team w.1.1 := w.2.1
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  obtain ⟨w₀, hw₀⟩ := hinh
  refine ⟨uu, 0, ⟨⟨w₀, ⟨@Compose.composeT_admits axes_opaque_lights goal_opaque_lights
    parts_opaque_lights rfl uu w₀, trivial⟩, hw₀⟩, ?_, trivial, trivial, ?_⟩⟩
  · intro w _
    show (Compose.modelOf axes_opaque_lights goal_opaque_lights
      (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)).colours
      (Compose.uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl) uu ()
        w.1.1) ≤ 6
    rw [hrun w]
    exact hc
  · rintro w ⟨-, hP⟩
    show (Compose.modelOf axes_opaque_lights goal_opaque_lights
      (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)).Solves
      (Compose.uniformRun axes_opaque_lights goal_opaque_lights
        (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights)
        (parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl) uu () w.1.1) w
    rw [hrun w]
    show _ = _ ∧ (if (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights).events
      then _ else _)
    refine ⟨rfl, ?_⟩
    have hev : (parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights).events :=
      (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧
        axes_opaque_lights.atomicAsync = false)
    simp only [hev, ↓reduceIte]
    intro hw r d hadm
    obtain ⟨hcard, hinj, hset⟩ :
        w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
          (goal_opaque_lights.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
    exact event_solves Pw u hF w.1 hP r d hcard hinj (hset rfl) hadm

/-- Three robots spread out, with their own positions as the pattern: an instance of the variant
(the team is at least two, `Problems.GatherAny`). -/
def threeRobots : model_opaque_lights.World :=
  ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
      refine ⟨by simp [TeamOk, goal_opaque_lights, Problems.GatherAny], trivial, ?_⟩
      refine ⟨?_, Compose.spreadConfig_injective, fun _ => ?_⟩
      · simp [strongSnapshot]
      · exact Multiset.Nodup.map Compose.spreadConfig_injective Finset.univ.nodup⟩

/-- Three robots are never paired with mirror images: an involution of three robots has a fixed
point. -/
theorem not_mirror_three (w : PlaneInstance 3) : ¬ Symmetry.MirrorPairedStart w := by
  rintro ⟨c, σ, hσ, hinv, -, -⟩
  have key : ∀ a b d : Fin 3, a ≠ 0 → b ≠ 1 → d ≠ 2 → a ≠ b → a ≠ d → b ≠ d →
      (a = 1 → b = 0) → (a = 2 → d = 0) → False := by decide
  refine key (σ 0) (σ 1) (σ 2) (hσ 0) (hσ 1) (hσ 2)
    (fun h => absurd (σ.injective h) (by decide)) (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide)) (fun ha => ?_) (fun ha => ?_)
  · have h0 := hinv 0
    rw [ha] at h0
    exact h0
  · have h0 := hinv 0
    rw [ha] at h0
    exact h0

/-- **The row of [Bose2021Opaque] Thm 7 from the abstract hypothesis**: a uniform program with
at most 6 colours whose opaque abstract runs form the pattern from every admitted start that is
not mirror-paired proves `obligation_Bose2021Opaque_opaque_lights_0_at_model`. -/
theorem row_of_forms (u : PlaneUniformProgram axes_opaque_lights) (hc : u.c ≤ 6)
    (hF : OpaqueFormsOn (fun w => ¬ Symmetry.MirrorPairedStart w.2) u) :
    Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_0_at_model :=
  claimTOn_of_forms (fun w => ¬ Symmetry.MirrorPairedStart w.2) u hc
    ⟨threeRobots, not_mirror_three _⟩ hF

end Bridge

end

end MobilityMatters.Assemble.Plane.OpaqueEventAbs
