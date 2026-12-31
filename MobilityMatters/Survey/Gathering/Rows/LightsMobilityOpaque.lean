module

public import MobilityMatters.Survey.Gathering.LightsMobilityOpaqueModel
public import MobilityMatters.Survey.Gathering.Rows.TwoLightsMobility

@[expose] public section

/-!
# Indulgent gathering of opaque robots with mobility faults: the lower bound, and a failure of the
printed 7-colour algorithm (hub task 7298)

The rows of the variant `lights_mobility_opaque` (any team of at least two opaque robots, full
lights, any number `f < N` of mobility faults, ASYNC, rigid moves, no common compass or chirality)
over `model_lights_mobility_opaque` (`Survey/Gathering/LightsMobilityOpaqueModel.lean`).  Page
numbers are those of arXiv v2 of [Pramanick2025Mobility].

| source | Lean name | status |
|---|---|---|
| [Pramanick2025Mobility] Theorem 2, p. 7 (row `obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0`) | `obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0` | PROVED |
| Theorem 2 on the runs, from any two distinct points | `two_colours_fail_opaque` | PROVED |
| the class of the lower bound is met by a three-colour program | `lower_bound_met` | PROVED |
| [Pramanick2025Mobility] Theorem 3, p. 14, for two opaque robots | `threeColours_solves` | PROVED |
| [Pramanick2025Mobility] Theorem 4, p. 23, 7 colours, `O(N)` epochs (row `obligation_Pramanick2025Mobility_lights_mobility_opaque_1`) | none | STATED ONLY |
| §4.2, Case 1, pp. 16-19: the printed rules that the run below uses | `PrintedRules` | DEFINITION |
| the printed algorithm of Theorem 4 does not solve three robots, two of them faulty | `printed_run_fails`, `printed_not_solves` | PROVED (counterexample to the algorithm, not to the row) |
| the printed rules are consistent | `printedRules_consistent` | PROVED |
| [Pramanick2025Mobility] Theorem 5, p. 34, 26 colours (row `obligation_Pramanick2025Mobility_lights_mobility_opaque_0`) | none | STATED ONLY |

**The lower bound.**  Two robots never hide each other, so the opaque *Look* of a two-robot program
is the transparent one (`lookO_eq`).  The adversary of `Rows/TwoLightsMobility.lean` therefore
works against the opaque program.  In its runs every event at a common point is the end of a *Move*
(`two_colours_fail_sep`), so the clause that co-located robots act as one entity holds
(`oneEntity_of_looks`).

**Difference from the paper.**  The two frames of the adversary are a half-turn apart, not mirror
images (see `Rows/TwoLightsMobility.lean`).

**Theorem 4: the printed algorithm fails.**  Three robots stand at the corners of a triangle; robots
1 and 2 are faulty from the start and robot 0 is not.  All turn OUTER and then MOVE1.  Robot 0 looks
first and moves to the centre of gravity with the colour INNER; robots 1 and 2 see INNER and go back
to OUTER.  Robot 0 has moved, but it is a corner of the smaller triangle, so the rule for INNER
corners ("it changes its color to FAULT, indicating that it is unable to move to the CG") calls it
faulty.  It then turns FAULT-FINISH and stays at a point with no faulty robot.  The proof of Lemma 6
(p. 22) sends such a robot back to the corners by the stage Inner-To-Outer, but that rule is for
interior robots only.  The rules are read in Case 1, for a non-linear configuration, which the run
never leaves.  A point the text leaves open: a FAULT-FINISH robot has no rule in Case 1 and is read
as standing still.

**The rows of Theorems 4 and 5 stay open here**: no program of seven or of 26 colours is excluded,
and no repaired algorithm is given.  The algorithm of Theorem 5 was not examined.

**Limits.**  Frames are chosen again at every activation (engine finding PE-frames-per-activation),
so the lower bound is weaker than one over a fixed frame per robot.
-/

namespace MobilityMatters.Survey.Gathering.RowsLightsMobilityOpaque

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.RowsTwoLightsMobility

noncomputable section

/-! ## Two robots: the opaque look is the transparent look -/

section Transport

/-- The two-robot program over the axes of the two-robot variant. -/
def toTwo (alg : PlaneAlgo axes_lights_mobility_opaque 2) :
    PlaneAlgo axes_two_lights_mobility 2 where
  c := alg.c
  init := alg.init
  initLight := alg.initLight
  compute := alg.compute
  keep := alg.keep
  halt := alg.halt

variable (alg : PlaneAlgo axes_lights_mobility_opaque 2)

/-- The type of the *Look* of a two-robot program. -/
abbrev LookTy := (SysM (toTwo alg)).Adv →
  (Fin 2 → (SysM (toTwo alg)).Pos × (SysM (toTwo alg)).Light) → Fin 2 → (SysM (toTwo alg)).Snap

/-- The opaque *Look*. -/
def lookO : LookTy alg := (PlaneAlgo.system axes_lights_mobility_opaque alg).look

theorem sightRobots_two (c : Config 2) (i : Fin 2) :
    sightRobots .unlimited (fun c i j => axes_lights_mobility_opaque.sight c i j) c i =
      visibleRobots .unlimited c i := by
  refine Finset.filter_true_of_mem fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_filter.1 hj).2.1
  intro l hl hl'
  exfalso
  have h1 := ne_iff_oth.1 hji
  have h2 := ne_iff_oth.1 hl
  exact hl' (h2.trans h1.symm)

/-- **Two robots never hide each other.** -/
theorem lookO_eq : lookO alg = (SysM (toTwo alg)).look := by
  funext a cf i
  show sightLook 2 .none .unlimited .both alg.c
    (fun c i j => axes_lights_mobility_opaque.sight c i j) a cf i =
      (planeLightSystem 2 .none .unlimited .rigid .both alg.c).look a cf i
  simp only [sightLook, planeLightSystem, sightPositions, sightColoredRobots, visiblePositions,
    visibleColoredRobots, sightRobots_two]
  rfl

/-- The system of the program with the *Look* `L`. -/
abbrev sysL (L : LookTy alg) : System (Fin 2) := { SysM (toTwo alg) with look := L }

/-- The algorithm of the program with the *Look* `L`. -/
abbrev algL (L : LookTy alg) :
    Algorithm (sysL alg L) (planeState axes_two_lights_mobility.memory) where
  init := (AlgM (toTwo alg)).init
  initLight := (AlgM (toTwo alg)).initLight
  compute := (AlgM (toTwo alg)).compute

/-- The segments of the plane, for the *Look* `L`. -/
abbrev pthL (L : LookTy alg) : Paths (sysL alg L) where
  on := (PthM (toTwo alg)).on
  write := (PthM (toTwo alg)).write

end Transport

/-! ## Theorem 2 -/

section Lower

/-- **Theorem 2 on the runs, with the events of the adversary**: as `two_colours_fail`, and every
event at a common point is the end of a *Move*. -/
theorem two_colours_fail_sep (alg : PlaneAlgo axes_two_lights_mobility 2) (hc : alg.c ≤ 2)
    (w : PlaneInstance 2) (hw : w.start 0 ≠ w.start 1) :
    ∃ r : PlaneMobilityRun axes_two_lights_mobility alg,
      r.c₀ = PlaneInstance.initialConf axes_two_lights_mobility alg rfl w ∧
      r.data.faulty.ncard ≤ 1 ∧ MRun.Fair r ∧ ¬ MRun.IndulgentGathering r ∧
      ∀ t, r.pos t 0 ≠ r.pos t 1 ∨
        ∃ i y, r.ev t = .arrive i ∧ (MRun.state r t).phase i = .moving y := by
  obtain ⟨b, hL⟩ := fin_two_colours hc (alg.initLight : Fin alg.c)
  obtain ⟨d, ev, g, h1, h2, h3, h4, h5, h6⟩ := adversary (T := tab alg) hL hw
  let r := crun alg (PlaneInstance.initialConf axes_two_lights_mobility alg rfl w) d ev
  have hg : ∀ t, gst r t = g t := by
    intro t
    induction t with
    | zero =>
      rw [h2]
      refine GS.ext' ?_ ?_ ?_ <;> funext k <;> fin_cases k <;> rfl
    | succ t ih =>
      rw [h3, ← ih, gst_succ]
      show gstep _ (fun i => outG alg (normAdv (X := Fin alg.c) (cst alg _ d ev t).seen)
        (MRun.state r t).seen i) _ _ = _
      rw [← crun_state alg _ d ev t]
      rfl
  have hpos : ∀ t i, (r.pos t i : P) = (g t).pos i := by
    intro t i; rw [← hg t]; rfl
  refine ⟨r, rfl, h1, fun i n => ?_, ?_, fun t => ?_⟩
  · obtain ⟨m, hm, h⟩ := h5 i n
    rw [← hg m] at h
    exact ⟨m, hm, (gst_completes r).2 h⟩
  · rintro ⟨n, x, hall, -⟩
    obtain ⟨m, hm, h⟩ := h6 n
    exact h (by rw [← hpos, ← hpos]; exact (hall m hm 0).trans (hall m hm 1).symm)
  · rcases h4 t with h | ⟨i, y, he, hy⟩
    · exact Or.inl (by rw [← hpos, ← hpos] at h; exact h)
    · rw [← hg t] at hy
      exact Or.inr ⟨i, y, he, absPh_moving.1 hy⟩

/-- Two robots at a common point only at the end of a *Move* act as one entity. -/
theorem oneEntity_two {sys : System (Fin 2)} {S : Type*} {al : Algorithm sys S} {pt : Paths sys}
    (r : MRun sys al pt)
    (h : ∀ t, r.pos t 0 ≠ r.pos t 1 ∨
      ∃ i y, r.ev t = .arrive i ∧ (r.state t).phase i = .moving y) : OneEntity r := by
  have h' : ∀ t (i j : Fin 2), i ≠ j → r.pos t i = r.pos t j →
      ∃ i y, r.ev t = .arrive i ∧ (r.state t).phase i = .moving y := by
    intro t i j hij hp
    refine (h t).resolve_left fun hne => ?_
    have hj := ne_iff_oth.1 (Ne.symm hij)
    subst hj
    fin_cases i
    · exact hne hp
    · exact hne hp.symm
  refine oneEntity_of_looks r ?_ ?_ ?_
  · intro t i j a cf a' cf' hp hi hj
    by_cases hij : i = j
    · subst hij
      rw [hi] at hj
      injection hj with e1 e2
      exact ⟨e1, e2⟩
    · exfalso
      obtain ⟨k, y, -, hk⟩ := h' t i j hij hp
      rcases eq_or_oth i k with rfl | hk'
      · rw [hi] at hk; cases hk
      · rw [← ne_iff_oth.1 (Ne.symm hij)] at hk'
        subst hk'
        rw [hj] at hk; cases hk
  · intro t i j hij hl hp
    obtain ⟨k, y, he, -⟩ := h' t i j hij hp
    have h1 := hl.1
    rw [he] at h1
    cases h1
  · intro t i j hij hp he hi
    obtain ⟨k, y, he', hk⟩ := h' t i j hij hp
    rw [he'] at he
    obtain rfl : k = i := Option.some.inj he
    rw [hi] at hk
    cases hk

/-- **Theorem 2 on the runs of opaque robots** ([Pramanick2025Mobility] p. 7): against every program
with at most two colours, from any two distinct points, there is an admitted run that does not
gather in the sense of Definition 1. -/
theorem two_colours_fail_opaque (alg : PlaneAlgo axes_lights_mobility_opaque 2) (hc : alg.c ≤ 2)
    (w : PlaneInstance 2) (hw : w.start 0 ≠ w.start 1) :
    ∃ r : PlaneMobilityRun axes_lights_mobility_opaque alg,
      OpaqueAdmitted parts_lights_mobility_opaque axes_lights_mobility_opaque
        (PlaneInstance.initialConf axes_lights_mobility_opaque alg rfl w) r ∧
      ¬ Definition1 r := by
  have key : ∀ L : LookTy alg, L = (SysM (toTwo alg)).look →
      ∃ r : MRun (sysL alg L) (algL alg L) (pthL alg L),
        r.c₀ = PlaneInstance.initialConf axes_two_lights_mobility (toTwo alg) rfl w ∧
        r.data.faulty.ncard ≤ 1 ∧ MRun.Fair r ∧ ¬ MRun.IndulgentGathering r ∧
        ∀ t, r.pos t 0 ≠ r.pos t 1 ∨
          ∃ i y, r.ev t = .arrive i ∧ (MRun.state r t).phase i = .moving y := by
    rintro L rfl
    exact two_colours_fail_sep (toTwo alg) hc w hw
  obtain ⟨r, h0, h1, h2, h3, h4⟩ := key (lookO alg) (lookO_eq alg)
  refine ⟨r, ⟨⟨h0, fun _ _ => Subgroup.mem_top _, ⟨Set.toFinite _, h1⟩, fun i _ => h2 i, ?_⟩,
    oneEntity_two r h4⟩, fun h => h3 ((definition1_iff_leaf r h1).1 h)⟩
  rintro i t ⟨h, -⟩
  exact absurd h (by decide)

end Lower

/-! ## Theorem 3 for two opaque robots: the class of the lower bound is met -/

section Upper

/-- The program of [Pramanick2025Mobility] §3.1 (p. 14), as a program of opaque robots.  The source
gives it for two robots only. -/
def threeColoursO : PlaneUniformProgram axes_lights_mobility_opaque where
  c := 3
  init := fun _ => false
  initLight := (0 : Fin 3)
  compute := fun _ (v : LightView .none (Fin 3) 0) =>
    (fun _ => false, ruleCol (v.ownLight.getD 0) (seenOther v).2,
      ruleDst v.own (seenOther v).1 (v.ownLight.getD 0) (seenOther v).2)

/-- **Theorem 3 for two opaque robots** ([Pramanick2025Mobility] p. 14). -/
theorem threeColoursO_gathers (F : Multiset P)
    (r : PlaneMobilityRun axes_lights_mobility_opaque
      ((PlaneUniformProgram.run threeColoursO 2).at F))
    (h0 : ∀ i, (r.c₀ i).1.2 = (0 : Fin 3)) (hf : r.data.faulty.ncard ≤ 1)
    (hfair : MRun.Fair r) : Definition1 r := by
  have key : ∀ L : LookTy ((PlaneUniformProgram.run threeColoursO 2).at F),
      L = (SysM (toTwo ((PlaneUniformProgram.run threeColoursO 2).at F))).look →
      ∀ r : MRun (sysL _ L) (algL _ L) (pthL _ L),
        (∀ i, (r.c₀ i).1.2 = (0 : Fin 3)) → r.data.faulty.ncard ≤ 1 → MRun.Fair r →
        MRun.IndulgentGathering r := by
    rintro L rfl r h0 hf hfair
    exact threeColours_gathers F r h0 hf hfair
  exact (definition1_iff_leaf r hf).2 (key _ (lookO_eq _) r h0 hf hfair)

end Upper

/-! ## Theorem 4: the printed algorithm does not gather three robots -/

section Printed

/-- A view of the variant with seven colours. -/
abbrev V7 := LightView .none (Fin 7) 0

/-- The visible robots of a view, the observer included: pairs of a point and a colour. -/
def robotsOf (v : V7) : Finset (P × Fin 7) := v.othersLights

/-- The visible points of a view, the observer's own included. -/
def ptsOf (v : V7) : Finset P := (robotsOf v).image Prod.fst

/-- `o` is a **corner** of `T` ([Pramanick2025Mobility] §4.1, p. 15): there are two distinct lines
through `o` such that all other points of `T` lie in the intersection of one open half-plane of
each.  The lines are given by their normals. -/
def IsCorner (T : Finset P) (o : P) : Prop :=
  ∃ a b : ℝ × ℝ, a.1 * b.2 - a.2 * b.1 ≠ 0 ∧ ∀ x ∈ T, x ≠ o →
    0 < a.1 * (x 0 - o 0) + a.2 * (x 1 - o 1) ∧ 0 < b.1 * (x 0 - o 0) + b.2 * (x 1 - o 1)

/-- The points of `T` do not lie on one line (Case 1 of §4.2, p. 16). -/
def NonLinear (T : Finset P) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0

/-- **The printed rules of the 7-colour algorithm that the run below uses**
([Pramanick2025Mobility] §4.2, Case 1, pp. 16-19).  The colours are `0` OFF, `1` INNER, `2` OUTER,
`3` MOVE1, `4` MOVE2, `5` FAULT, `6` FAULT-FINISH.  A rule returns the new colour and the
destination.  Every rule but the last is stated on fewer views than in the paper, so a program that
follows the paper follows it.  The last rule is our reading of a case for which the paper gives no
rule. -/
structure PrintedRules (f : V7 → Fin 7 × P) : Prop where
  /-- Robot-Classification: an OFF robot that is not an interior robot turns OUTER. -/
  classify : ∀ v, v.ownLight = some 0 → IsCorner (ptsOf v) v.own → f v = (2, v.own)
  /-- Boundary-To-Corner: an OUTER corner that sees only OUTER robots turns MOVE1. -/
  signal : ∀ v, v.ownLight = some 2 → NonLinear (ptsOf v) → IsCorner (ptsOf v) v.own →
    (∀ x ∈ robotsOf v, x.2 = 2) → f v = (3, v.own)
  /-- Gathering, MOVE1: a corner that sees no FAULT-FINISH robot, all robots on the hull being
  MOVE1, moves to the centre of gravity of the hull with the colour INNER.  Stated for a
  triangle, where every reading of "centre of gravity" is the mean of the corners. -/
  toCG : ∀ v, v.ownLight = some 3 → NonLinear (ptsOf v) → IsCorner (ptsOf v) v.own →
    (ptsOf v).card = 3 → (∀ x ∈ robotsOf v, x.2 = 3) →
    f v = (1, (3 : ℝ)⁻¹ • ∑ x ∈ ptsOf v, x)
  /-- Gathering, MOVE1: "it is possible that some other robots change their color to INNER before
  `r`. In that case, `r` changes its color to OUTER". -/
  late : ∀ v, v.ownLight = some 3 → NonLinear (ptsOf v) → IsCorner (ptsOf v) v.own →
    (∀ x ∈ robotsOf v, x.2 ≠ 6) → (∃ x ∈ robotsOf v, x.2 = 1) → f v = (2, v.own)
  /-- Gathering, INNER, no FAULT-FINISH robot: "if `r` is a corner or a boundary robot on `CH_r`,
  it changes its color to FAULT". -/
  inner : ∀ v, v.ownLight = some 1 → NonLinear (ptsOf v) → IsCorner (ptsOf v) v.own →
    (∀ x ∈ robotsOf v, x.2 ≠ 6) → f v = (5, v.own)
  /-- Confirmation-Signal-To-Outers: a FAULT robot that sees no INNER, MOVE1 or MOVE2 robot turns
  FAULT-FINISH if the inside of its layer is empty.  Stated for views in which every robot is a
  corner and the observer is the only FAULT or FAULT-FINISH robot, so that the last rule of the
  stage Gathering, which sends a FAULT robot to another such robot, does not apply. -/
  confirm : ∀ v, v.ownLight = some 5 → NonLinear (ptsOf v) → (∀ x ∈ ptsOf v, IsCorner (ptsOf v) x) →
    (∀ x ∈ robotsOf v, x.1 ≠ v.own → x.2 = 2) → f v = (6, v.own)
  /-- Case 1 has no rule for a FAULT-FINISH robot: it keeps its colour and its place. -/
  finished : ∀ v, v.ownLight = some 6 → NonLinear (ptsOf v) → f v = (6, v.own)

/-- The rules are consistent: some program follows them. -/
theorem printedRules_consistent : ∃ f, PrintedRules f := by
  refine ⟨fun v =>
    if v.ownLight = some 0 then (2, v.own) else
    if v.ownLight = some 1 then (5, v.own) else
    if v.ownLight = some 2 then (3, v.own) else
    if v.ownLight = some 3 then
      (if ∃ x ∈ robotsOf v, x.2 = 1 then (2, v.own) else (1, (3 : ℝ)⁻¹ • ∑ x ∈ ptsOf v, x)) else
    (6, v.own), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h _; simp [h]
  · intro v h _ _ _; simp [h]
  · intro v h _ _ _ h3
    have : ¬ ∃ x ∈ robotsOf v, x.2 = 1 := by
      rintro ⟨x, hx, h1⟩
      rw [h3 x hx] at h1
      exact absurd h1 (by decide)
    simp only [h, this, ite_false]
    simp
  · intro v h _ _ _ h1
    simp only [h, h1, ite_true]
    simp
  · intro v h _ _ _; simp [h]
  · intro v h _ _ _; simp [h]
  · intro v h _; simp [h]

/-- The uniform program with seven colours of a rule, all robots OFF at the start. -/
def prog7 (f : V7 → Fin 7 × P) : PlaneUniformProgram axes_lights_mobility_opaque where
  c := 7
  init := fun _ => false
  initLight := (0 : Fin 7)
  compute := fun _ (v : V7) => (fun _ => false, (f v).1, (f v).2)

/-! ### Three robots in global coordinates -/

/-- The global state of the three robots. -/
structure G3 where
  /-- the positions -/
  pos : Fin 3 → P
  /-- the colours -/
  col : Fin 3 → Fin 7
  /-- the phases -/
  ph : Fin 3 → GPh (Fin 7)

theorem G3.ext' {g h : G3} (h1 : g.pos = h.pos) (h2 : g.col = h.col) (h3 : g.ph = h.ph) :
    g = h := by
  cases g; cases h; simp_all

variable (f : V7 → Fin 7 × P) (F : Multiset P)

/-- The program of the three robots. -/
abbrev alg7 : PlaneAlgo axes_lights_mobility_opaque 3 := (PlaneUniformProgram.run (prog7 f) 3).at F
/-- Its system. -/
abbrev Sys7 := PlaneAlgo.system axes_lights_mobility_opaque (alg7 f F)
/-- Its algorithm. -/
abbrev Alg7 := PlaneAlgo.algorithm axes_lights_mobility_opaque (alg7 f F)
/-- Its paths. -/
abbrev Pth7 := planePaths axes_lights_mobility_opaque (alg7 f F)
/-- A state of a run. -/
abbrev St7 := EState (Sys7 f F) (planeState axes_lights_mobility_opaque.memory)

/-- The view of robot `i` in the frame `fr`. -/
def view3 (fr : Frame) (pos : Fin 3 → P) (col : Fin 3 → Fin 7) (i : Fin 3) : V7 :=
  ⟨fr.toLocal (pos i),
    Multiplicity.observe .none (sightPositions .unlimited
      (fun c i j => axes_lights_mobility_opaque.sight c i j) fr pos i),
    some (col i),
    Multiplicity.observe .none ((fr.toLocal (pos i), col i) ::ₘ
      sightColoredRobots .unlimited (fun c i j => axes_lights_mobility_opaque.sight c i j) fr
        pos col i)⟩

/-- The colour and the destination that robot `i` computes. -/
def out3 (fr : Frame) (pos : Fin 3 → P) (col : Fin 3 → Fin 7) (i : Fin 3) : Fin 7 × P :=
  ((f (view3 fr pos col i)).1, fr.toGlobal (f (view3 fr pos col i)).2)

/-- The global phase. -/
def absPh3 (i : Fin 3) : Phase (Sys7 f F) → GPh (Fin 7)
  | .idle => .idle
  | .looked a cf => .looked
      (out3 f (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i).1
      (out3 f (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i).2
  | .moving y => .moving y

/-- The global state of a state of the engine. -/
def abs3 (s : St7 f F) : G3 :=
  ⟨fun i => (s.conf i).1.1, fun i => (s.conf i).1.2, fun i => absPh3 f F i (s.phase i)⟩

variable {f F}

theorem absPh3_idle {s : St7 f F} {i : Fin 3} (h : (abs3 f F s).ph i = .idle) :
    s.phase i = .idle := by
  have h' : absPh3 f F i (s.phase i) = .idle := h
  cases hp : s.phase i <;> rw [hp] at h' <;> first | rfl | cases h'

theorem absPh3_looked {s : St7 f F} {i : Fin 3} {c : Fin 7} {y : P}
    (h : (abs3 f F s).ph i = .looked c y) : ∃ a cf, s.phase i = .looked a cf := by
  have h' : absPh3 f F i (s.phase i) = .looked c y := h
  cases hp : s.phase i with
  | looked a cf => exact ⟨a, cf, rfl⟩
  | idle => rw [hp] at h'; cases h'
  | moving z => rw [hp] at h'; cases h'

theorem absPh3_moving {s : St7 f F} {i : Fin 3} {y : P}
    (h : (abs3 f F s).ph i = .moving y) : s.phase i = .moving y := by
  have h' : absPh3 f F i (s.phase i) = .moving y := h
  cases hp : s.phase i with
  | looked a cf => rw [hp] at h'; cases h'
  | idle => rw [hp] at h'; cases h'
  | moving z => rw [hp] at h'; exact congrArg Phase.moving (GPh.moving.inj h')

theorem abs3_ph (s : St7 f F) (i : Fin 3) (x : Phase (Sys7 f F)) :
    (fun j => absPh3 f F j (Function.update s.phase i x j)) =
      Function.update (abs3 f F s).ph i (absPh3 f F i x) :=
  funext fun j => Function.apply_update (fun j => absPh3 f F j) s.phase i x j

theorem abs3_pos (s : St7 f F) (i : Fin 3)
    (v : ((Sys7 f F).Pos × (Sys7 f F).Light) ×
      planeState axes_lights_mobility_opaque.memory) :
    (fun j => ((Function.update s.conf i v j).1.1 : P)) =
      Function.update (abs3 f F s).pos i v.1.1 :=
  funext fun j => Function.apply_update
    (fun (_ : Fin 3) (w : ((Sys7 f F).Pos × (Sys7 f F).Light) ×
      planeState axes_lights_mobility_opaque.memory) => (w.1.1 : P)) s.conf i v j

theorem abs3_col (s : St7 f F) (i : Fin 3)
    (v : ((Sys7 f F).Pos × (Sys7 f F).Light) ×
      planeState axes_lights_mobility_opaque.memory) :
    (fun j => ((Function.update s.conf i v j).1.2 : Fin 7)) =
      Function.update (abs3 f F s).col i v.1.2 :=
  funext fun j => Function.apply_update
    (fun (_ : Fin 3) (w : ((Sys7 f F).Pos × (Sys7 f F).Light) ×
      planeState axes_lights_mobility_opaque.memory) => (w.1.2 : Fin 7)) s.conf i v j

variable {d : MobilityData 3} {adv : (Sys7 f F).Adv} {t : ℕ} {s : St7 f F} {i : Fin 3}

theorem abs3_look (h : (abs3 f F s).ph i = .idle) :
    abs3 f F (s.mrun (Alg7 f F) (Pth7 f F) d adv t (.look i)) =
      ⟨(abs3 f F s).pos, (abs3 f F s).col, Function.update (abs3 f F s).ph i
        (.looked (out3 f ((show PlaneAdv 3 from adv).frames i) (abs3 f F s).pos
            (abs3 f F s).col i).1
          (out3 f ((show PlaneAdv 3 from adv).frames i) (abs3 f F s).pos
            (abs3 f F s).col i).2)⟩ := by
  have h1 : s.mrun (Alg7 f F) (Pth7 f F) d adv t (.look i) =
      ⟨s.conf, Function.update s.phase i (.looked adv s.seen)⟩ := by
    rw [EState.mrun_look]; simp only [EState.run, absPh3_idle h]
  rw [h1]
  exact G3.ext' rfl rfl (abs3_ph s i _)

theorem abs3_compute {c : Fin 7} {y : P} (h : (abs3 f F s).ph i = .looked c y) :
    abs3 f F (s.mrun (Alg7 f F) (Pth7 f F) d adv t (.compute i)) =
      ⟨(abs3 f F s).pos, Function.update (abs3 f F s).col i c,
        Function.update (abs3 f F s).ph i (.moving y)⟩ := by
  obtain ⟨a, cf, hp⟩ := absPh3_looked h
  have h' : absPh3 f F i (s.phase i) = .looked c y := h
  rw [hp] at h'
  have e1 := (GPh.looked.inj h').1
  have e2 := (GPh.looked.inj h').2
  have h1 : s.mrun (Alg7 f F) (Pth7 f F) d adv t (.compute i) =
      ⟨Function.update s.conf i (((s.conf i).1.1,
          (out3 f (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i).1), fun _ => false),
        Function.update s.phase i
          (.moving (out3 f (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i).2)⟩ := by
    rw [EState.mrun_compute]; simp only [EState.run, hp]; rfl
  rw [h1, e1, e2]
  refine G3.ext' ?_ (abs3_col s i _) (abs3_ph s i _)
  exact (abs3_pos s i _).trans (Function.update_eq_self i _)

theorem abs3_arrive {y : P} (h : (abs3 f F s).ph i = .moving y) :
    abs3 f F (s.mrun (Alg7 f F) (Pth7 f F) d adv t (.arrive i)) =
      ⟨Function.update (abs3 f F s).pos i (if d.Immobile t i then (abs3 f F s).pos i else y),
        (abs3 f F s).col, Function.update (abs3 f F s).ph i .idle⟩ := by
  have hp := absPh3_moving h
  have h1 : s.mrun (Alg7 f F) (Pth7 f F) d adv t (.arrive i) =
      ⟨Function.update s.conf i (((if d.Immobile t i then (s.conf i).1.1 else y),
        (s.conf i).1.2), (s.conf i).2), Function.update s.phase i .idle⟩ := by
    by_cases hi : d.Immobile t i
    · simp only [EState.mrun, hi, ite_true, hp]
      exact EState.ext' (Function.update_eq_self i s.conf).symm rfl
    · have h2 : s.mrun (Alg7 f F) (Pth7 f F) d adv t (.arrive i) =
          ⟨Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2),
            Function.update s.phase i .idle⟩ := by
        simp only [EState.mrun, hi, ite_false, EState.run, hp]
      exact h2.trans (congrArg (fun z : P =>
        (⟨Function.update s.conf i ((z, (s.conf i).1.2), (s.conf i).2),
          Function.update s.phase i .idle⟩ : St7 f F)) (ite_eq_right hi).symm)
  rw [h1]
  refine G3.ext' (abs3_pos s i _) ?_ (abs3_ph s i _)
  exact (abs3_col s i _).trans (Function.update_eq_self i _)

/-! ### The triangles of the run -/

/-- The triangle with the corners `(s, 3 - 2 s)`, `(3, 0)` and `(0, 0)`.  The run starts at `s = 0`;
its centre of gravity is the first corner at `s = 1`. -/
def tri (s : ℝ) : Fin 3 → P := ![!₂[s, 3 - 2 * s], !₂[3, 0], !₂[0, 0]]

/-- Two normals at each corner, the same for all triangles of the run. -/
def nrm : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) :=
  ![((0, -1), (1, -3)), ((-1, 0), (-2, 1)), ((1, 1), (1, 2))]

theorem tri_corner {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {i j : Fin 3} (hij : j ≠ i) :
    0 < (nrm i).1.1 * (tri s j 0 - tri s i 0) + (nrm i).1.2 * (tri s j 1 - tri s i 1) ∧
      0 < (nrm i).2.1 * (tri s j 0 - tri s i 0) + (nrm i).2.2 * (tri s j 1 - tri s i 1) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp [nrm, tri]; constructor <;> linarith)
    | (simp [nrm, tri]; linarith)
    | (simp [nrm, tri])

theorem nrm_indep (i : Fin 3) : (nrm i).1.1 * (nrm i).2.2 - (nrm i).1.2 * (nrm i).2.1 ≠ 0 := by
  fin_cases i <;> simp [nrm] <;> norm_num

theorem tri_inj {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {i j : Fin 3} (hij : j ≠ i) :
    tri s j ≠ tri s i := by
  intro h
  have := (tri_corner h0 h1 hij).1
  rw [h] at this
  simp at this

theorem tri_sees {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (i j : Fin 3) : SeesOpaque (tri s) i j := by
  intro l hi hj hl
  obtain ⟨a, b, ha, hb, hab, he⟩ := hl
  have h2 := (tri_corner h0 h1 (Ne.symm hi)).1
  have h3 := (tri_corner h0 h1 (Ne.symm hj)).1
  have e0 := congrArg (fun p : P => p 0) he
  have e1 := congrArg (fun p : P => p 1) he
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have h4 := mul_pos ha h2
  have h5 := mul_pos hb h3
  obtain rfl : b = 1 - a := by linarith
  rw [← e0, ← e1] at h4 h5
  nlinarith [h4, h5]

theorem view3_robots {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (col : Fin 3 → Fin 7) (i : Fin 3)
    (x : P × Fin 7) :
    x ∈ robotsOf (view3 compassFrame (tri s) col i) ↔ ∃ j, x = (tri s j, col j) := by
  change x ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, sightColoredRobots, Multiset.mem_map, Finset.mem_val,
    compassFrame_toLocal]
  constructor
  · rintro (h | ⟨j, -, h⟩)
    · exact ⟨i, h⟩
    · exact ⟨j, h.symm⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl h
    · refine Or.inr ⟨j, ?_, h.symm⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, trivial⟩, ?_⟩
      exact tri_sees h0 h1 i j

theorem view3_own (pos : Fin 3 → P) (col : Fin 3 → Fin 7) (i : Fin 3) :
    (view3 compassFrame pos col i).own = pos i := compassFrame_toLocal _

theorem view3_pts {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (col : Fin 3 → Fin 7) (i : Fin 3) :
    ptsOf (view3 compassFrame (tri s) col i) = Finset.univ.image (tri s) := by
  ext x
  simp only [ptsOf, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := (view3_robots h0 h1 col i y).1 hy
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, (view3_robots h0 h1 col i _).2 ⟨j, rfl⟩, rfl⟩

theorem tri_isCorner {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (i : Fin 3) :
    IsCorner (Finset.univ.image (tri s)) (tri s i) := by
  refine ⟨(nrm i).1, (nrm i).2, nrm_indep i, fun x hx hne => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact tri_corner h0 h1 (fun h => hne (by rw [h]))

theorem tri_nonLinear {s : ℝ} (h1 : s ≤ 1) : NonLinear (Finset.univ.image (tri s)) := by
  refine ⟨tri s 2, Finset.mem_image_of_mem _ (Finset.mem_univ _), tri s 1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), tri s 0,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ne_of_gt ?_⟩
  simp [tri]
  linarith

theorem tri_injective {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Function.Injective (tri s) :=
  fun i j h => by
    by_contra hij
    exact tri_inj h0 h1 hij h

theorem tri_centroid : (3 : ℝ)⁻¹ • ∑ x ∈ Finset.univ.image (tri 0), x = tri 1 0 := by
  rw [Finset.sum_image fun i _ j _ h => tri_injective le_rfl zero_le_one h, Fin.sum_univ_three]
  apply pext <;> simp [tri] <;> norm_num

/-- What the rules give on the triangles of the run. -/
theorem out3_eq {s : ℝ} (col : Fin 3 → Fin 7) (i : Fin 3) {c : Fin 7} {y : P}
    (h : f (view3 compassFrame (tri s) col i) = (c, y)) :
    out3 f compassFrame (tri s) col i = (c, y) := by
  unfold out3
  rw [h, compassFrame_toGlobal]

section Rules

variable (hf : PrintedRules f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
include hf h0 h1

theorem r_classify (col : Fin 3 → Fin 7) (i : Fin 3) (hc : col i = 0) :
    out3 f compassFrame (tri s) col i = (2, tri s i) := by
  refine out3_eq col i ?_
  rw [hf.classify _ (congrArg some hc) (by
    rw [view3_pts h0 h1, view3_own]; exact tri_isCorner h0 h1 i), view3_own]

theorem r_signal (i : Fin 3) :
    out3 f compassFrame (tri s) (fun _ => 2) i = (3, tri s i) := by
  refine out3_eq _ i ?_
  rw [hf.signal _ rfl (by rw [view3_pts h0 h1]; exact tri_nonLinear h1) (by
    rw [view3_pts h0 h1, view3_own]; exact tri_isCorner h0 h1 i) (fun x hx => by
    obtain ⟨j, rfl⟩ := (view3_robots h0 h1 _ i x).1 hx
    rfl), view3_own]

theorem r_late (col : Fin 3 → Fin 7) (i j : Fin 3) (hc : col i = 3) (hj : col j = 1)
    (h6 : ∀ j, col j ≠ 6) : out3 f compassFrame (tri s) col i = (2, tri s i) := by
  refine out3_eq _ i ?_
  rw [hf.late _ (congrArg some hc) (by rw [view3_pts h0 h1]; exact tri_nonLinear h1) (by
    rw [view3_pts h0 h1, view3_own]; exact tri_isCorner h0 h1 i) (fun x hx => by
    obtain ⟨j, rfl⟩ := (view3_robots h0 h1 _ i x).1 hx
    exact h6 j) ⟨_, (view3_robots h0 h1 _ i _).2 ⟨j, rfl⟩, hj⟩, view3_own]

theorem r_inner (col : Fin 3 → Fin 7) (i : Fin 3) (hc : col i = 1)
    (h6 : ∀ j, col j ≠ 6) : out3 f compassFrame (tri s) col i = (5, tri s i) := by
  refine out3_eq _ i ?_
  rw [hf.inner _ (congrArg some hc) (by rw [view3_pts h0 h1]; exact tri_nonLinear h1) (by
    rw [view3_pts h0 h1, view3_own]; exact tri_isCorner h0 h1 i) (fun x hx => by
    obtain ⟨j, rfl⟩ := (view3_robots h0 h1 _ i x).1 hx
    exact h6 j), view3_own]

theorem r_confirm (col : Fin 3 → Fin 7) (i : Fin 3) (hc : col i = 5)
    (h2 : ∀ j, j ≠ i → col j = 2) : out3 f compassFrame (tri s) col i = (6, tri s i) := by
  refine out3_eq _ i ?_
  rw [hf.confirm _ (congrArg some hc) (by rw [view3_pts h0 h1]; exact tri_nonLinear h1)
    (fun x hx => by
      rw [view3_pts h0 h1] at hx ⊢
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact tri_isCorner h0 h1 j) (fun x hx hne => by
      obtain ⟨j, rfl⟩ := (view3_robots h0 h1 _ i x).1 hx
      rw [view3_own] at hne
      exact h2 j fun h => hne (by rw [h])), view3_own]

theorem r_finished (col : Fin 3 → Fin 7) (i : Fin 3) (hc : col i = 6) :
    out3 f compassFrame (tri s) col i = (6, tri s i) := by
  refine out3_eq _ i ?_
  rw [hf.finished _ (congrArg some hc) (by rw [view3_pts h0 h1]; exact tri_nonLinear h1),
    view3_own]

end Rules

theorem r_toCG (hf : PrintedRules f) (i : Fin 3) :
    out3 f compassFrame (tri 0) (fun _ => 3) i = (1, tri 1 0) := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  refine out3_eq _ i ?_
  rw [hf.toCG _ rfl (by rw [view3_pts h0 h1]; exact tri_nonLinear h1) (by
    rw [view3_pts h0 h1, view3_own]; exact tri_isCorner h0 h1 i) (by
    rw [view3_pts h0 h1, Finset.card_image_of_injective _ (tri_injective h0 h1)]; rfl)
    (fun x hx => by
    obtain ⟨j, rfl⟩ := (view3_robots h0 h1 _ i x).1 hx
    rfl), view3_pts h0 h1, tri_centroid]

/-! ### The run -/

/-- The event of stage `q` (*Look*, *Compute*, end of the *Move*) of robot `i`. -/
def stageEv (q : ℕ) (i : Fin 3) : Ev 3 P :=
  if q = 0 then .look i else if q = 1 then .compute i else .arrive i

/-- The robot of the `m`-th single cycle: `0, 1, 2, 0, 0`, and then all in turn. -/
def turn (m : ℕ) : Fin 3 :=
  if m = 3 then 0 else if m = 4 then 0 else if m < 3 then Fin.ofNat 3 m else Fin.ofNat 3 (m - 5)

/-- The events: two rounds in which the three robots act together, and then single cycles. -/
def ev7 (t : ℕ) : Ev 3 P :=
  if t < 18 then stageEv (t % 9 / 3) (Fin.ofNat 3 (t % 3)) else
    stageEv ((t - 18) % 3) (turn ((t - 18) / 3))

/-- Robots 1 and 2 are faulty from the start; robot 0 is not faulty. -/
def dat7 : MobilityData 3 := ⟨{1, 2}, fun _ => 0⟩

variable (f F) in
/-- The run of the program from the triangle `tri 0`, in the global frame. -/
def run7 : PlaneMobilityRun axes_lights_mobility_opaque (alg7 f F) where
  c₀ := PlaneInstance.initialConf axes_lights_mobility_opaque (alg7 f F) rfl ⟨tri 0, F⟩
  ev := ev7
  adv := fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3)
  data := dat7

variable (f F) in
/-- The global states of the run. -/
def g7 (t : ℕ) : G3 := abs3 f F (MRun.state (run7 f F) t)

theorem g7_look {t : ℕ} {i : Fin 3} (he : ev7 t = .look i) (h : (g7 f F t).ph i = .idle) :
    g7 f F (t + 1) = ⟨(g7 f F t).pos, (g7 f F t).col, Function.update (g7 f F t).ph i
      (.looked (out3 f compassFrame (g7 f F t).pos (g7 f F t).col i).1
        (out3 f compassFrame (g7 f F t).pos (g7 f F t).col i).2)⟩ := by
  show abs3 f F ((MRun.state (run7 f F) t).mrun _ _ _ _ t (ev7 t)) = _
  rw [he]
  exact abs3_look h

theorem g7_compute {t : ℕ} {i : Fin 3} {c : Fin 7} {y : P} (he : ev7 t = .compute i)
    (h : (g7 f F t).ph i = .looked c y) :
    g7 f F (t + 1) = ⟨(g7 f F t).pos, Function.update (g7 f F t).col i c,
      Function.update (g7 f F t).ph i (.moving y)⟩ := by
  show abs3 f F ((MRun.state (run7 f F) t).mrun _ _ _ _ t (ev7 t)) = _
  rw [he]
  exact abs3_compute h

theorem g7_arrive {t : ℕ} {i : Fin 3} {y : P} (he : ev7 t = .arrive i)
    (h : (g7 f F t).ph i = .moving y) :
    g7 f F (t + 1) = ⟨Function.update (g7 f F t).pos i
        (if i = 0 then y else (g7 f F t).pos i), (g7 f F t).col,
      Function.update (g7 f F t).ph i .idle⟩ := by
  have h1 : g7 f F (t + 1) = ⟨Function.update (g7 f F t).pos i
      (if dat7.Immobile t i then (g7 f F t).pos i else y), (g7 f F t).col,
      Function.update (g7 f F t).ph i .idle⟩ := by
    show abs3 f F ((MRun.state (run7 f F) t).mrun _ _ _ _ t (ev7 t)) = _
    rw [he]
    exact abs3_arrive h
  rw [h1]
  have h2 : dat7.Immobile t i ↔ i ≠ 0 := by
    unfold MobilityData.Immobile dat7
    fin_cases i <;> simp
  by_cases hi : i = 0
  · rw [ite_eq_right (fun h => h2.1 h hi), ite_eq_left hi]
  · rw [ite_eq_left (h2.2 hi), ite_eq_right hi]

/-- All robots are idle. -/
def idle3 : Fin 3 → GPh (Fin 7) := fun _ => .idle

/-- **A single cycle** of robot `i`. -/
theorem cycle7 {t : ℕ} {i : Fin 3} {pos : Fin 3 → P} {col : Fin 3 → Fin 7} {c : Fin 7} {y : P}
    (e0 : ev7 t = .look i) (e1 : ev7 (t + 1) = .compute i) (e2 : ev7 (t + 2) = .arrive i)
    (hg : g7 f F t = ⟨pos, col, idle3⟩) (ho : out3 f compassFrame pos col i = (c, y)) :
    (g7 f F (t + 1)).pos = pos ∧ (g7 f F (t + 2)).pos = pos ∧
      (g7 f F (t + 2)).ph i = .moving y ∧
      g7 f F (t + 3) = ⟨Function.update pos i (if i = 0 then y else pos i),
        Function.update col i c, idle3⟩ := by
  have a1 := g7_look (f := f) (F := F) e0 (by rw [hg]; rfl)
  rw [hg] at a1
  simp only [ho] at a1
  have a2 := g7_compute (f := f) (F := F) (c := c) (y := y) e1
    (by rw [a1]; exact Function.update_self _ _ _)
  rw [a1] at a2
  have a3 := g7_arrive (f := f) (F := F) (y := y) e2
    (by rw [a2]; exact Function.update_self _ _ _)
  rw [a2] at a3
  refine ⟨by rw [a1], by rw [a2], by rw [a2]; exact Function.update_self _ _ _, a3.trans ?_⟩
  refine G3.ext' rfl rfl ?_
  funext j
  by_cases hj : j = i
  · subst hj; simp [idle3]
  · simp [Function.update_of_ne hj, idle3]

/-- **A round of all three robots together** in which every robot stays. -/
theorem sync7 {t : ℕ} {pos : Fin 3 → P} {col : Fin 3 → Fin 7} {c : Fin 7}
    (he : ∀ m, m < 9 → ev7 (t + m) = stageEv (m / 3) (Fin.ofNat 3 (m % 3)))
    (hg : g7 f F t = ⟨pos, col, idle3⟩) (ho : ∀ i, out3 f compassFrame pos col i = (c, pos i)) :
    (∀ m, m < 9 → (g7 f F (t + m)).pos = pos) ∧ g7 f F (t + 9) = ⟨pos, fun _ => c, idle3⟩ := by
  have a1 := g7_look (f := f) (F := F) (t := t + 0) (i := 0) (he 0 (by omega))
    (by rw [add_zero, hg]; rfl)
  rw [add_zero, hg] at a1
  simp only [ho] at a1
  have a2 := g7_look (f := f) (F := F) (t := t + 1) (i := 1) (he 1 (by omega))
    (by rw [a1]; simp [idle3])
  rw [a1] at a2
  simp only [ho] at a2
  have a3 := g7_look (f := f) (F := F) (t := t + 1 + 1) (i := 2) (he 2 (by omega))
    (by rw [a2]; simp [idle3])
  rw [a2] at a3
  simp only [ho] at a3
  have a4 := g7_compute (f := f) (F := F) (t := t + 1 + 1 + 1) (i := 0) (c := c) (y := pos 0)
    (he 3 (by omega)) (by rw [a3]; simp)
  rw [a3] at a4
  have a5 := g7_compute (f := f) (F := F) (t := t + 1 + 1 + 1 + 1) (i := 1) (c := c)
    (y := pos 1) (he 4 (by omega)) (by rw [a4]; simp)
  rw [a4] at a5
  have a6 := g7_compute (f := f) (F := F) (t := t + 1 + 1 + 1 + 1 + 1) (i := 2) (c := c)
    (y := pos 2) (he 5 (by omega)) (by rw [a5]; simp)
  rw [a5] at a6
  have a7 := g7_arrive (f := f) (F := F) (t := t + 1 + 1 + 1 + 1 + 1 + 1) (i := 0)
    (y := pos 0) (he 6 (by omega)) (by rw [a6]; simp)
  rw [a6] at a7
  simp only [ite_true, Function.update_eq_self] at a7
  have a8 := g7_arrive (f := f) (F := F) (t := t + 1 + 1 + 1 + 1 + 1 + 1 + 1) (i := 1)
    (y := pos 1) (he 7 (by omega)) (by rw [a7]; simp)
  rw [a7] at a8
  simp only [ite_self, Function.update_eq_self] at a8
  have a9 := g7_arrive (f := f) (F := F) (t := t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (i := 2)
    (y := pos 2) (he 8 (by omega)) (by rw [a8]; simp)
  rw [a8] at a9
  simp only [ite_self, Function.update_eq_self] at a9
  refine ⟨fun m hm => ?_, a9.trans (G3.ext' rfl ?_ ?_)⟩
  · interval_cases m
    · exact congrArg G3.pos hg
    · exact congrArg G3.pos a1
    · exact congrArg G3.pos a2
    · exact congrArg G3.pos a3
    · exact congrArg G3.pos a4
    · exact congrArg G3.pos a5
    · exact congrArg G3.pos a6
    · exact congrArg G3.pos a7
    · exact congrArg G3.pos a8
  · funext j; fin_cases j <;> simp
  · funext j; fin_cases j <;> simp [idle3]

theorem ev7_sync (b m : ℕ) (hb : b < 2) (hm : m < 9) :
    ev7 (9 * b + m) = stageEv (m / 3) (Fin.ofNat 3 (m % 3)) := by
  have h1 : 9 * b + m < 18 := by omega
  have h2 : (9 * b + m) % 9 = m := by omega
  have h3 : (9 * b + m) % 3 = m % 3 := by omega
  simp only [ev7, h1, ite_true, h2, h3]

theorem ev7_cycle (m q : ℕ) (hq : q < 3) : ev7 (18 + 3 * m + q) = stageEv q (turn m) := by
  have h1 : ¬ 18 + 3 * m + q < 18 := by omega
  have h2 : (18 + 3 * m + q - 18) % 3 = q := by omega
  have h3 : (18 + 3 * m + q - 18) / 3 = m := by omega
  simp only [ev7, h1, ite_false, h2, h3]

/-- A cycle in the schedule of single cycles. -/
theorem cycle7' (m : ℕ) {i : Fin 3} (hi : turn m = i) {pos : Fin 3 → P} {col : Fin 3 → Fin 7}
    {c : Fin 7} {y : P} (hg : g7 f F (18 + 3 * m) = ⟨pos, col, idle3⟩)
    (ho : out3 f compassFrame pos col i = (c, y)) :
    (g7 f F (18 + 3 * m + 1)).pos = pos ∧ (g7 f F (18 + 3 * m + 2)).pos = pos ∧
      (g7 f F (18 + 3 * m + 2)).ph i = .moving y ∧
      g7 f F (18 + 3 * (m + 1)) = ⟨Function.update pos i (if i = 0 then y else pos i),
        Function.update col i c, idle3⟩ := by
  subst hi
  exact cycle7 (ev7_cycle m 0 (by omega)) (ev7_cycle m 1 (by omega)) (ev7_cycle m 2 (by omega))
    hg ho

theorem tri_update : Function.update (tri 0) 0 (tri 1 0) = tri 1 := by
  funext j
  fin_cases j
  · simp
  · simp [tri]
  · simp [tri]

/-- The states between the single cycles, from the fifth on: robot 0 is FAULT-FINISH at the centre
of gravity of the start. -/
def Stuck (g : G3) : Prop := g.pos = tri 1 ∧ g.col 0 = 6 ∧ g.ph = idle3

theorem stuck_step (hf : PrintedRules f) (m : ℕ) (h : Stuck (g7 f F (18 + 3 * m))) :
    (g7 f F (18 + 3 * m + 1)).pos = tri 1 ∧ (g7 f F (18 + 3 * m + 2)).pos = tri 1 ∧
      (∃ y, (g7 f F (18 + 3 * m + 2)).ph (turn m) = .moving y) ∧
      Stuck (g7 f F (18 + 3 * (m + 1))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hg : g7 f F (18 + 3 * m) = ⟨tri 1, (g7 f F (18 + 3 * m)).col, idle3⟩ :=
    G3.ext' h1 rfl h3
  obtain ⟨b1, b2, b3, b4⟩ := cycle7' m rfl hg (c := (out3 f compassFrame (tri 1)
    (g7 f F (18 + 3 * m)).col (turn m)).1) (y := (out3 f compassFrame (tri 1)
    (g7 f F (18 + 3 * m)).col (turn m)).2) rfl
  refine ⟨b1, b2, ⟨_, b3⟩, ?_⟩
  by_cases h0 : turn m = 0
  · rw [h0, r_finished hf zero_le_one le_rfl _ 0 h2] at b4
    rw [b4]
    refine ⟨?_, by simp, rfl⟩
    simp
  · rw [b4]
    refine ⟨?_, ?_, rfl⟩
    · simp [h0]
    · show Function.update _ _ _ 0 = _
      rw [Function.update_of_ne (Ne.symm h0)]
      exact h2

/-- **The run of the printed rules**: the positions are always one of two triangles, and from the
fifth single cycle on robot 0 is stuck. -/
theorem run7_states (hf : PrintedRules f) :
    (∀ t < 33, (g7 f F t).pos = tri 0 ∨ (g7 f F t).pos = tri 1) ∧ Stuck (g7 f F 33) ∧
      ∀ i, ∃ t < 33, ev7 t = .arrive i := by
  have z0 : (0 : ℝ) ≤ 0 := le_rfl
  have z1 : (0 : ℝ) ≤ 1 := zero_le_one
  have o1 : (1 : ℝ) ≤ 1 := le_rfl
  have s0 : g7 f F (9 * 0) = ⟨tri 0, fun _ => 0, idle3⟩ := rfl
  obtain ⟨p1, s1⟩ := sync7 (c := 2) (fun m hm => ev7_sync 0 m (by omega) hm) s0
    fun i => r_classify hf z0 z1 _ i rfl
  have s1' : g7 f F (9 * 1) = ⟨tri 0, fun _ => 2, idle3⟩ := s1
  obtain ⟨p2, s2⟩ := sync7 (c := 3) (fun m hm => ev7_sync 1 m (by omega) hm) s1'
    fun i => r_signal hf z0 z1 i
  have s2' : g7 f F (18 + 3 * 0) = ⟨tri 0, fun _ => 3, idle3⟩ := s2
  obtain ⟨p3, p3', -, s3⟩ := cycle7' 0 (i := 0) rfl s2' (r_toCG hf 0)
  rw [ite_eq_left rfl, tri_update] at s3
  obtain ⟨p4, p4', -, s4⟩ := cycle7' (0 + 1) (i := 1) rfl s3
    (r_late hf z1 o1 _ 1 0 (by simp) (by simp) (by decide))
  rw [ite_eq_right (by decide), Function.update_eq_self] at s4
  obtain ⟨p5, p5', -, s5⟩ := cycle7' (0 + 1 + 1) (i := 2) rfl s4
    (r_late hf z1 o1 _ 2 0 (by simp) (by simp) (by decide))
  rw [ite_eq_right (by decide), Function.update_eq_self] at s5
  obtain ⟨p6, p6', -, s6⟩ := cycle7' (0 + 1 + 1 + 1) (i := 0) rfl s5
    (r_inner hf z1 o1 _ 0 (by simp) (by decide))
  rw [ite_self, Function.update_eq_self] at s6
  obtain ⟨p7, p7', -, s7⟩ := cycle7' (0 + 1 + 1 + 1 + 1) (i := 0) rfl s6
    (r_confirm hf z1 o1 _ 0 (by simp) (by decide))
  rw [ite_self, Function.update_eq_self] at s7
  refine ⟨fun t ht => ?_, ?_, fun i => ?_⟩
  · by_cases h1 : t < 9
    · have := p1 t h1
      rw [mul_zero, zero_add] at this
      exact Or.inl this
    by_cases h2 : t < 18
    · have := p2 (t - 9) (by omega)
      rw [show 9 * 1 + (t - 9) = t by omega] at this
      exact Or.inl this
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
    have hu : u < 15 := by omega
    interval_cases u
    · exact Or.inl (congrArg G3.pos s2')
    · exact Or.inl p3
    · exact Or.inl p3'
    · exact Or.inr (congrArg G3.pos s3)
    · exact Or.inr p4
    · exact Or.inr p4'
    · exact Or.inr (congrArg G3.pos s4)
    · exact Or.inr p5
    · exact Or.inr p5'
    · exact Or.inr (congrArg G3.pos s5)
    · exact Or.inr p6
    · exact Or.inr p6'
    · exact Or.inr (congrArg G3.pos s6)
    · exact Or.inr p7
    · exact Or.inr p7'
  · have s7' : g7 f F 33 = _ := s7
    rw [s7']
    exact ⟨rfl, by simp, rfl⟩
  · fin_cases i
    · exact ⟨6, by norm_num, rfl⟩
    · exact ⟨7, by norm_num, rfl⟩
    · exact ⟨8, by norm_num, rfl⟩

theorem stuck_all (hf : PrintedRules f) (m : ℕ) : Stuck (g7 f F (18 + 3 * (5 + m))) := by
  induction m with
  | zero => exact (run7_states hf).2.1
  | succ m ih => exact (stuck_step hf _ ih).2.2.2

theorem pos_late (hf : PrintedRules f) (t : ℕ) (ht : 33 ≤ t) : (g7 f F t).pos = tri 1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h := stuck_all (F := F) hf (u / 3)
  have h2 := stuck_step hf _ h
  have h3 : u % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h4 : 33 + u = 18 + 3 * (5 + u / 3) + u % 3 := by omega
  rw [h4]
  generalize u % 3 = q at h3 ⊢
  interval_cases q
  · exact h.1
  · exact h2.1
  · exact h2.2.1

/-- The three robots never share a point. -/
theorem run7_injective (hf : PrintedRules f) (t : ℕ) :
    Function.Injective (fun i => ((run7 f F).pos t i : P)) := by
  show Function.Injective (g7 f F t).pos
  by_cases ht : t < 33
  · rcases (run7_states (F := F) hf).1 t ht with h | h <;> rw [h]
    · exact tri_injective le_rfl zero_le_one
    · exact tri_injective zero_le_one le_rfl
  · rw [pos_late hf t (not_lt.1 ht)]
    exact tri_injective zero_le_one le_rfl

/-- Every robot completes infinitely many cycles. -/
theorem run7_fair (hf : PrintedRules f) : MRun.Fair (run7 f F) := by
  intro i T
  have h1 : turn (5 + (3 * T + i.1)) = i := by
    have e1 : ¬ 5 + (3 * T + i.1) = 3 := by omega
    have e2 : ¬ 5 + (3 * T + i.1) = 4 := by omega
    have e3 : ¬ 5 + (3 * T + i.1) < 3 := by omega
    simp only [turn, e1, e2, e3, ite_false]
    apply Fin.ext
    show (5 + (3 * T + i.1) - 5) % 3 = i.1
    have := i.2
    omega
  obtain ⟨-, -, ⟨y, hy⟩, -⟩ := stuck_step hf _ (stuck_all (F := F) hf (3 * T + i.1))
  rw [h1] at hy
  refine ⟨18 + 3 * (5 + (3 * T + i.1)) + 2, by omega, ?_, y, absPh3_moving hy⟩
  have := ev7_cycle (5 + (3 * T + i.1)) 2 (by norm_num)
  rw [h1] at this
  exact this

/-- **The printed algorithm of Theorem 4 fails on three robots** ([Pramanick2025Mobility] §4.2,
Case 1): robot 0 is not faulty, moves alone to the centre of gravity of the triangle, is still a
corner of the hull there, takes this for a failed move, and turns FAULT and then FAULT-FINISH.  It
never moves again, and no faulty robot is at its point. -/
theorem printed_run_fails (hf : PrintedRules f) :
    OpaqueAdmitted parts_lights_mobility_opaque axes_lights_mobility_opaque
      (PlaneInstance.initialConf axes_lights_mobility_opaque (alg7 f F) rfl ⟨tri 0, F⟩)
      (run7 f F) ∧ ¬ Definition1 (run7 f F) := by
  have hinj := run7_injective (F := F) hf
  refine ⟨⟨⟨rfl, fun _ _ => Subgroup.mem_top _, ⟨Set.toFinite _, ?_⟩,
    fun i _ => run7_fair hf i, ?_⟩, ?_⟩, ?_⟩
  · show ({1, 2} : Set (Fin 3)).ncard ≤ 2
    rw [Set.ncard_pair (by decide)]
  · rintro i t ⟨h, -⟩
    exact absurd h (by decide)
  · refine oneEntity_of_looks _ ?_ (fun t i j hij _ hp => hij (hinj t hp))
      (fun t i j hij hp => absurd (hinj t hp) hij)
    intro t i j a cf a' cf' hp hi hj
    obtain rfl := hinj t hp
    rw [hi] at hj
    injection hj with e1 e2
    exact ⟨e1, e2⟩
  · rintro ⟨T, p, hall, hne⟩
    obtain ⟨k, hk, hkp⟩ := hne ⟨1, Or.inl rfl⟩
    have h0 : (0 : Fin 3) ∉ (run7 f F).data.faulty := by
      show (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3))
      simp
    have e1 := hall T le_rfl 0 h0
    have e2 := hkp T le_rfl
    exact h0 (hinj T (e1.trans e2.symm) ▸ hk)

end Printed

/-! ## The rows -/

section Rows

/-- The program of a uniform program on the team of an instance. -/
theorem uniformRun_eq (u : model_lights_mobility_opaque.Algo)
    (w : model_lights_mobility_opaque.World) :
    Compose.uniformRun axes_lights_mobility_opaque goal_lights_mobility_opaque
      readings_lights_mobility_opaque
      (parts_lights_mobility_opaque.admitsIdle axes_lights_mobility_opaque
        goal_lights_mobility_opaque rfl)
      u () w.1.1 = ⟨w.1.1, PlaneUniformProgram.run u.1 w.1.1, u.2 w.1.1 w.2.1⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left w.2.1

/-- A program solves an instance when every admitted run gathers. -/
theorem solves_iff (u : model_lights_mobility_opaque.Algo)
    (w : model_lights_mobility_opaque.World) :
    model_lights_mobility_opaque.Solves u w ↔
      (opaqueEvents parts_lights_mobility_opaque axes_lights_mobility_opaque).solves w.1.1
        (PlaneUniformProgram.run u.1 w.1.1) w.1 := by
  show (Compose.modelOf axes_lights_mobility_opaque goal_lights_mobility_opaque
    readings_lights_mobility_opaque).Solves (Compose.uniformRun axes_lights_mobility_opaque
      goal_lights_mobility_opaque readings_lights_mobility_opaque
      (parts_lights_mobility_opaque.admitsIdle axes_lights_mobility_opaque
        goal_lights_mobility_opaque rfl)
      u () w.1.1) w ↔ _
  rw [uniformRun_eq]
  constructor
  · rintro ⟨-, h⟩
    rwa [ite_eq_left readings_lights_mobility_opaque_events] at h
  · intro h
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left readings_lights_mobility_opaque_events]
    exact h

theorem admits_all (u : model_lights_mobility_opaque.Algo)
    (w : model_lights_mobility_opaque.World) : model_lights_mobility_opaque.admits u w := by
  show (Compose.modelOf axes_lights_mobility_opaque goal_lights_mobility_opaque
    readings_lights_mobility_opaque).admits (Compose.uniformRun axes_lights_mobility_opaque
      goal_lights_mobility_opaque readings_lights_mobility_opaque
      (parts_lights_mobility_opaque.admitsIdle axes_lights_mobility_opaque
        goal_lights_mobility_opaque rfl)
      u () w.1.1) w
  rw [uniformRun_eq]
  rfl

theorem coloursAt_eq (u : model_lights_mobility_opaque.Algo)
    (w : model_lights_mobility_opaque.World) :
    model_lights_mobility_opaque.coloursAt u w = u.1.c := by
  show (Compose.modelOf axes_lights_mobility_opaque goal_lights_mobility_opaque
    readings_lights_mobility_opaque).colours (Compose.uniformRun axes_lights_mobility_opaque
      goal_lights_mobility_opaque readings_lights_mobility_opaque
      (parts_lights_mobility_opaque.admitsIdle axes_lights_mobility_opaque
        goal_lights_mobility_opaque rfl)
      u () w.1.1) = _
  rw [uniformRun_eq]
  rfl

/-- The world of two robots at the distinct points `(0, 0)` and `(1, 0)`. -/
def pairWorld : model_lights_mobility_opaque.World :=
  ⟨⟨2, ⟨![0, e1], 0⟩⟩, ⟨le_refl 2, trivial, trivial⟩⟩

/-- No program with at most two colours solves the instance `pairWorld`. -/
theorem two_colours_not_solves (u : model_lights_mobility_opaque.Algo) (hc : u.1.c ≤ 2) :
    ¬ model_lights_mobility_opaque.Solves u pairWorld := by
  rw [solves_iff]
  intro hs
  obtain ⟨r, h1, h2⟩ := two_colours_fail_opaque
    ((PlaneUniformProgram.run u.1 2).at pairWorld.1.2.pattern) hc pairWorld.1.2
    (show (0 : P) ≠ e1 from e1_ne_zero.symm)
  exact h2 (hs rfl r h1)

/-- **[Pramanick2025Mobility] Theorem 2** (p. 7): two colours do not suffice for two opaque robots
with a mobility fault under ASYNC. -/
theorem obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0 :
    Claims.gathering.obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0
      model_lights_mobility_opaque model_lights_mobility_opaque_assumptions := by
  rintro ⟨u, C, -, hc, -, -, hs⟩
  have hcov : Covers model_lights_mobility_opaque (Bound.exact 2) C u pairWorld ∧ True :=
    ⟨⟨admits_all _ _, rfl⟩, trivial⟩
  refine two_colours_not_solves u ?_ (hs pairWorld hcov)
  rw [← coloursAt_eq u pairWorld]
  exact hc pairWorld hcov

/-- The world of three robots at the corners `(0, 3)`, `(3, 0)` and `(0, 0)`. -/
def triWorld : model_lights_mobility_opaque.World :=
  ⟨⟨3, ⟨tri 0, 0⟩⟩, ⟨Nat.le_succ 2, trivial, trivial⟩⟩

/-- A seven-colour rule as an algorithm of the model. -/
def algo7 (f : V7 → Fin 7 × P) : model_lights_mobility_opaque.Algo :=
  ⟨prog7 f, Compose.Parts.uniform_admissible parts_lights_mobility_opaque
    axes_lights_mobility_opaque goal_lights_mobility_opaque rfl (prog7 f)⟩

/-- **No program that follows the printed rules of the 7-colour algorithm solves the instance
`triWorld`** ([Pramanick2025Mobility] §4.2 and Theorem 4, p. 23).  This refutes the printed
algorithm, not the row: another program with seven colours is not excluded. -/
theorem printed_not_solves (f : V7 → Fin 7 × P) (hf : PrintedRules f) :
    ¬ model_lights_mobility_opaque.Solves (algo7 f) triWorld := by
  rw [solves_iff]
  intro hs
  obtain ⟨h1, h2⟩ := printed_run_fails (F := 0) hf
  exact h2 (hs rfl _ h1)

/-- The three-colour program as an algorithm of the model. -/
def algo3O : model_lights_mobility_opaque.Algo :=
  ⟨threeColoursO, Compose.Parts.uniform_admissible parts_lights_mobility_opaque
    axes_lights_mobility_opaque goal_lights_mobility_opaque rfl threeColoursO⟩

/-- Three colours solve every instance with two robots ([Pramanick2025Mobility] Theorem 3,
p. 14). -/
theorem threeColours_solves (w : model_lights_mobility_opaque.World)
    (hw : model_lights_mobility_opaque.team w = 2) :
    model_lights_mobility_opaque.Solves algo3O w := by
  rw [solves_iff]
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  obtain rfl : k = 2 := hw
  intro h r hadm
  obtain ⟨⟨h0, -, hf, hfair, -⟩, -⟩ := hadm
  refine threeColoursO_gathers inst.pattern r (fun i => ?_) hf.2 (fun i => hfair i ?_)
  · rw [h0]; rfl
  · rintro ⟨t, ht, -⟩
    exact absurd ht (by decide)

/-- **The class of the lower bound is not empty and its goal can be met**: a program (three colours)
solves a covered instance with two robots at distinct points. -/
theorem lower_bound_met : QuestionOnT.Met model_lights_mobility_opaque (fun _ => True)
    (Bound.exact 2) :=
  ⟨algo3O, 0, pairWorld, ⟨admits_all _ _, rfl⟩, trivial, threeColours_solves _ rfl⟩

end Rows

end

end MobilityMatters.Survey.Gathering.RowsLightsMobilityOpaque
