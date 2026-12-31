module

public import MobilityMatters.Survey.MutualVisibility.Models.FatFsync
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import MobilityMatters.Survey.MutualVisibility.Shared.DupFrDistTolocal

@[expose] public section

/-!
# Mutual visibility, fat robots, FSYNC (Alsaedi route): the 2-colour program `alProg`

Piece of hub task #925 (Contract A approved 21 Dec 2026).  Restubbed 22 Dec 2026 (coordinator's
ruling of 22 Dec 06:1x): the program is now `h2`, which replaces the perpendicular exit R3 and the
length-2 corner move R2.  Status: the definitions are DEFINED; all theorems are PROVED.

Own program (the coordinator's ruling of 7 Dec 2026 accepts an own algorithm), modelled on
[Alsaedi2022Fat] arXiv v3, Alg. 1-5 pp. 18-20, §3 pp. 7-10 and the proof of Thm 2 pp. 14-15, in
radius units (source diameter 1 = model radius 1, so source lengths are doubled).  Colours: `0`
Off, `1` Red.  A robot computes on its own position, its colour and the robots it sees
(`SeesFatBoundary`), with their colours, in its own local frame.

* (R1) line end (Alg. 1 l. 6-10; Thm 2 proof): an Off robot that sees exactly one robot moves 2
  (one source diameter) perpendicular to the segment towards it, to the side its frame chooses, and
  turns Red.
* (R0) middle of three (Alg. 1 l. 14-18; Thm 2 proof, `n = 3`): an Off robot that sees exactly
  two robots, both Red, with its own centre on the open segment between them, moves 2
  perpendicular to that line, to the side its frame chooses, and turns Red.
* (B) hull boundary (after Alg. 3; own move length): a robot whose seen centres lie in a closed
  half-plane through its centre, and not all on its border, moves outward along the bisector `u` of
  the two extreme seen directions by `max 2 (1 / cos (θ/2))`, `θ` the exterior angle, and turns (or
  stays) Red.  Robots inside a hull edge move too (`θ = 0`, length 2).  A robot that sees one
  direction only (`cos (θ/2) = 0`) moves 2 straight away from it.
* (X) exit (after Alg. 2 and 4; own rule): an Off robot `o` that is none of the above picks two seen
  Red robots `a`, `b` on a line with outward unit normal `n` that has every seen centre on its inner
  side and `o` strictly inside, and a point `p` of the segment `a b`.  It moves to `d = p + 2 n` and
  turns Red, provided that `d - o` makes no acute angle with the direction of any seen Off robot,
  every seen Red centre is more than 3 from the path `o d`, and `a`, `b` are strictly in front of
  `o` along `d - o`.  When several choices qualify the robot picks one (in its own frame).
* otherwise the robot stays with its colour.

Why this program: the previous exit (perpendicular to the edge, foot at lateral distance at least 4
from its ends) leaves a robot Off for a number of rounds that grows with the diameter of a flat
start (counterexample of #5726, Lean `ownscratch/lane3/Cex5726.lean`).  Paper proof of the O(k) bound:
Lean `ownscratch/lane6/t925/PROOF.md`.  Simulation of this program with exact boundary sight
(Lean `ownscratch/lane2/t925`): the 1515 runs of the earlier sweep and 983 runs against an adversary
that maximises hidden pairs all reach mutual sight with every robot Red, with no collision.

The tests use distances and inner products only, so the SET of allowed moves `GView.Moves` is
invariant under every isometry, reflections included (`moves_equivariant`).  The choice inside that
set (the side in R1/R0, the exit in X) is the robot's: `rule` picks a move of the view in the
robot's local frame, and a global run `IsRun` carries the per-robot, per-round frames (as the engine
does) and maps each rule output back through its robot's frame (`framedMove`).

| source | Lean name | status |
|---|---|---|
| own program after [Alsaedi2022Fat] Alg. 1-5 pp. 18-20 and Thm 2 proof pp. 14-15 (R1, R0, B, X above) | `GView.Moves`, `rule`, `alProg` | DEFINED |
| global FSYNC dynamics with per-robot frames | `gview`, `framedMove`, `IsRun` | DEFINED |
| there is always an allowed move; the rule picks one | `moves_nonempty`, `rule_mem` | PROVED |
| allowed moves commute with isometries (reflections included) | `moves_equivariant` | PROVED |
| frame covariance: whatever the frame, the global move is an allowed move of the global view; it does not depend on the frame where the move is forced | `framedMove_mem`, `IsRun.mem_moves`, `framedMove_frame_free` | PROVED |
| an admitted engine run of `alProg` is an `IsRun` of its start, with the engine's frames (FSYNC, no faults, unit `known`: a frame of scale 1 is an affine isometry `frameIso`, and `ofView` of the engine's Look is `GView.map` of `gview`, `engine_view`) | `engine_isRun` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi

open MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- Positions and colours (`0` Off, `1` Red) of `k` robots. -/
abbrev LConf (k : ℕ) := Fin k → P × Fin 2

/-- The positions of a coloured configuration. -/
def pos {k : ℕ} (x : LConf k) : Config k := fun i => (x i).1

/-- What a robot computes on, in one frame: its position, its colour, and the robots it sees
(others only), with their colours. -/
structure GView where
  own : P
  light : Fin 2
  seen : Finset (P × Fin 2)

open Classical in
/-- The view of robot `i` in global coordinates, under boundary sight.  Robots at `i`'s own
  position are not seen (the engine's `ofView` drops them; restub 21 Dec 2026, #5724). -/
noncomputable def gview {k : ℕ} (x : LConf k) (i : Fin k) : GView where
  own := (x i).1
  light := (x i).2
  seen := (Finset.univ.filter (fun j => j ≠ i ∧ (x j).1 ≠ (x i).1 ∧ SeesFatBoundary (pos x) i j)).image x

/-- The unit vector of `v` (`0` for `v = 0`). -/
noncomputable def unitV (v : P) : P := ‖v‖⁻¹ • v

/-- The cross product of two plane vectors; only its sign pattern over a set is used, which a
reflection reverses as a whole. -/
def cross (a b : P) : ℝ := a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0

open Classical in
/-- The seen centres. -/
noncomputable def GView.pts (v : GView) : Finset P := v.seen.image Prod.fst

open Classical in
/-- The unit directions from the robot to the seen centres. -/
noncomputable def GView.dirs (v : GView) : Finset P := v.pts.image (fun x => unitV (x - v.own))

/-- (R1) An Off robot that sees exactly one robot. -/
def GView.LineCase (v : GView) : Prop := v.light = 0 ∧ v.pts.card = 1

/-- (R0) An Off robot that sees exactly two robots, both Red, and lies on the open segment between
their centres ([Alsaedi2022Fat] Alg. 1 l. 14-18, the `n = 3` case of the proof of Thm 2). -/
def GView.MidCase (v : GView) : Prop :=
  v.light = 0 ∧ (∀ m ∈ v.seen, m.2 = 1) ∧
    ∃ x y : P, x ≠ y ∧ v.pts = {x, y} ∧ v.own ∈ openSegment ℝ x y

/-- (B) The robot is on the hull boundary of its view: `u` is the outward unit bisector of the two
extreme seen directions `e`, `f` (the seen directions nearest to `u`, equally near), no seen
direction is on the outer side, some seen direction is strictly on the inner side, and
`c = ‖e - f‖ / 2` is `cos (θ/2)` for the exterior angle `θ`.  If there is one extreme direction only,
it is the only seen direction and `u` points straight away from it (`c = 0`). -/
structure GView.IsOut (v : GView) (u : P) (c : ℝ) : Prop where
  unit_u : ‖u‖ = 1
  neg : ∃ d ∈ v.dirs, inner ℝ d u < 0
  ext : ∃ e ∈ v.dirs, ∃ f ∈ v.dirs, inner ℝ e u = inner ℝ f u ∧
    (∀ d ∈ v.dirs, inner ℝ d u ≤ inner ℝ e u) ∧ inner ℝ e u ≤ 0 ∧ c = ‖e - f‖ / 2 ∧
    (e = f → v.dirs = {e} ∧ u = -e)

/-- The robot is on the hull boundary of its view (rule B applies). -/
def GView.Bd (v : GView) : Prop := ∃ u c, v.IsOut u c

/-- The length of the move of rule B: `max 2 (1 / cos (θ/2))`, and `2` for `cos (θ/2) = 0`
(`0⁻¹ = 0`). -/
noncomputable def disp (c : ℝ) : ℝ := max 2 c⁻¹

/-- (X) The exit over the point `p` of the segment between two seen Red robots `a`, `b` on a
supporting line of the view with outward unit normal `n`; the destination is `p + 2 n`. -/
structure GView.ExitVia (v : GView) (a b n p : P) : Prop where
  ha : (a, (1 : Fin 2)) ∈ v.seen
  hb : (b, (1 : Fin 2)) ∈ v.seen
  mem : p ∈ segment ℝ a b
  unit_n : ‖n‖ = 1
  perp : inner ℝ (b - a) n = 0
  inside : inner ℝ (v.own - a) n < 0
  support : ∀ x ∈ v.pts, inner ℝ (x - a) n ≤ 0
  /-- The path points away from every seen Off robot. -/
  away : ∀ m ∈ v.seen, m.2 = 0 → inner ℝ (p + (2 : ℝ) • n - v.own) (m.1 - v.own) ≤ 0
  /-- Every seen Red robot is more than 3 from the path. -/
  clear : ∀ m ∈ v.seen, m.2 = 1 → 3 < Metric.infDist m.1 (segment ℝ v.own (p + (2 : ℝ) • n))
  front_a : 0 < inner ℝ (p + (2 : ℝ) • n - v.own) (a - v.own)
  front_b : 0 < inner ℝ (p + (2 : ℝ) • n - v.own) (b - v.own)

open Classical in
/-- The allowed moves (destination, new colour) of the rules R1, R0, B, X. -/
noncomputable def GView.Moves (v : GView) : Set (P × Fin 2) :=
  if v.LineCase ∨ v.MidCase then
    {m | ∃ s : P, ‖s‖ = 1 ∧ (∀ x ∈ v.pts, inner ℝ (x - v.own) s = 0) ∧
      m = (v.own + (2 : ℝ) • s, 1)}
  else if v.Bd then {m | ∃ u c, v.IsOut u c ∧ m = (v.own + disp c • u, 1)}
  else if v.light = 0 ∧ ∃ a b n p, v.ExitVia a b n p then
    {m | ∃ a b n p, v.ExitVia a b n p ∧ m = (p + (2 : ℝ) • n, 1)}
  else {(v.own, v.light)}

open Classical in
/-- The robot's choice, computed on its view in its own frame: an allowed move (the robot stays if
there were none). -/
noncomputable def rule (v : GView) : P × Fin 2 :=
  if h : v.Moves.Nonempty then h.some else (v.own, v.light)

open Classical in
/-- The engine's view as a `GView`: the robot's own entry is dropped from the seen colours. -/
noncomputable def ofView (v : LightView Common.Multiplicity.none (Fin 2) 0) : GView where
  own := v.own
  light := v.ownLight.getD 0
  seen := v.othersLights.filter (fun m => m.1 ≠ v.own)

/-- The **2-colour team-free program**: every robot starts Off. -/
noncomputable def alProg : PlaneUniformProgram axes_fat_fsync_alsaedi where
  c := 2
  init := (fun _ => false : ℕ → Bool)
  initLight := (0 : Fin 2)
  compute := fun _ v =>
    ((fun _ => false),
      (rule (ofView (show LightView Common.Multiplicity.none (Fin 2) 0 from v))).2,
      (rule (ofView (show LightView Common.Multiplicity.none (Fin 2) 0 from v))).1)

/-- The start: every robot Off at its start position. -/
def startConf {k : ℕ} (c : Config k) : LConf k := fun i => (c i, 0)

open Classical in
/-- The view moved by an isometry. -/
noncomputable def GView.map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : GView where
  own := g v.own
  light := v.light
  seen := v.seen.image (fun m => (g m.1, m.2))

/-- The global move of a robot with global view `v` whose local frame is the isometry `F`
(global to local coordinates): the rule runs on the view in the local frame, and its destination
is mapped back. -/
noncomputable def framedMove (F : P ≃ᵃⁱ[ℝ] P) (v : GView) : P × Fin 2 :=
  (F.symm (rule (v.map F)).1, (rule (v.map F)).2)

/-- A **global run** from the start `c`, with frames chosen by the adversary: there are frames
`F t i` (robot `i`, round `t`; unit scale, any orientation) such that in every round every robot
makes the rule's move computed in its frame. -/
structure IsRun {k : ℕ} (c : Config k) (xs : ℕ → LConf k) : Prop where
  init : xs 0 = startConf c
  framed : ∃ F : ℕ → Fin k → P ≃ᵃⁱ[ℝ] P, ∀ t i, xs (t + 1) i = framedMove (F t i) (gview (xs t) i)

/-! ## Helpers: affine isometries act on views (`moves_equivariant`) -/

/-- An affine isometry acts on differences by its linear part. -/
theorem iso_sub (g : P ≃ᵃⁱ[ℝ] P) (x y : P) : g x - g y = g.linearIsometryEquiv (x - y) :=
  (g.toAffineIsometry.map_vsub x y).symm

/-- An affine isometry of a translate. -/
theorem iso_add (g : P ≃ᵃⁱ[ℝ] P) (x w : P) : g (x + w) = g x + g.linearIsometryEquiv w := by
  have h := iso_sub g (x + w) x
  rw [add_sub_cancel_left] at h
  rw [← h]; abel

/-- The unit vector commutes with a linear isometry. -/
theorem unitV_map (L : P ≃ₗᵢ[ℝ] P) (w : P) : unitV (L w) = L (unitV w) := by
  simp only [unitV, LinearIsometryEquiv.norm_map, map_smul]

/-- The inner product in coordinates. -/
theorem inner_coord (x y : P) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- A unit vector perpendicular to a given vector. -/
theorem perp_unit (w : P) : ∃ s : P, ‖s‖ = 1 ∧ inner ℝ w s = 0 := by
  by_cases hw : w = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hw]⟩
  · set r : P := !₂[-(w.ofLp 1), w.ofLp 0]
    have hr : r ≠ 0 := by
      intro h
      apply hw
      have h0 := congrArg (fun z : P => z.ofLp 0) h
      have h1 := congrArg (fun z : P => z.ofLp 1) h
      simp [r] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨‖r‖⁻¹ • r, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    · have h0 : r.ofLp 0 = -(w.ofLp 1) := rfl
      have h1 : r.ofLp 1 = w.ofLp 0 := rfl
      rw [inner_smul_right, inner_coord, h0, h1]; ring

open Classical in
/-- The seen centres of a moved view. -/
theorem pts_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : (v.map g).pts = v.pts.image g := by
  simp only [GView.pts, GView.map, Finset.image_image]; rfl

open Classical in
/-- The seen directions of a moved view. -/
theorem dirs_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) :
    (v.map g).dirs = v.dirs.image g.linearIsometryEquiv := by
  show (v.map g).pts.image (fun x => unitV (x - g v.own)) = _
  rw [pts_map, GView.dirs, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp, iso_sub, unitV_map]

/-- Moving the view back. -/
theorem map_symm_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : (v.map g).map g.symm = v := by
  obtain ⟨o, l, s⟩ := v
  simp only [GView.map, GView.mk.injEq, AffineIsometryEquiv.symm_apply_apply, Finset.image_image,
    true_and]
  conv_rhs => rw [← Finset.image_id (s := s)]
  apply Finset.image_congr
  intro m _
  simp

/-- The line-end case is frame-free. -/
theorem lineCase_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : (v.map g).LineCase ↔ v.LineCase := by
  unfold GView.LineCase
  rw [pts_map, Finset.card_image_of_injective _ g.injective]
  rfl

open Classical in
/-- The outward bisector is transported by an isometry. -/
theorem isOut_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) {u : P} {c : ℝ} (h : v.IsOut u c) :
    (v.map g).IsOut (g.linearIsometryEquiv u) c := by
  obtain ⟨hu, ⟨d0, hd0, hneg⟩, e, he, f, hf, hef, hmax, hle, hc, hone⟩ := h
  set L := g.linearIsometryEquiv
  refine ⟨by rw [LinearIsometryEquiv.norm_map]; exact hu, ⟨L d0, ?_, ?_⟩, L e, ?_, L f, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [dirs_map]; exact Finset.mem_image_of_mem _ hd0
  · rw [LinearIsometryEquiv.inner_map_map]; exact hneg
  · rw [dirs_map]; exact Finset.mem_image_of_mem _ he
  · rw [dirs_map]; exact Finset.mem_image_of_mem _ hf
  · rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]; exact hef
  · intro d hd
    rw [dirs_map] at hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    exact hmax d' hd'
  · rw [LinearIsometryEquiv.inner_map_map]; exact hle
  · rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hc
  · intro h
    obtain ⟨h1, h2⟩ := hone (L.injective h)
    refine ⟨?_, by rw [h2, map_neg]⟩
    rw [dirs_map, h1, Finset.image_singleton]

/-- Being on the hull boundary of the view is frame-free. -/
theorem bd_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : (v.map g).Bd ↔ v.Bd := by
  constructor
  · rintro ⟨u, c, h⟩
    have h' := isOut_map g.symm _ h
    rw [map_symm_map] at h'
    exact ⟨_, _, h'⟩
  · rintro ⟨u, c, h⟩
    exact ⟨_, _, isOut_map g v h⟩

/-- The displacement of an exit in a moved view. -/
theorem exitDisp_map (g : P ≃ᵃⁱ[ℝ] P) (p n o : P) :
    g p + (2 : ℝ) • g.linearIsometryEquiv n - g o =
      g.linearIsometryEquiv (p + (2 : ℝ) • n - o) := by
  rw [← map_smul, ← iso_add, iso_sub]

/-- A segment moved by an affine isometry. -/
theorem segment_map (g : P ≃ᵃⁱ[ℝ] P) (p q : P) : segment ℝ (g p) (g q) = g '' segment ℝ p q :=
  (image_segment ℝ g.toAffineEquiv.toAffineMap p q).symm

open Classical in
/-- The middle-of-three case is preserved by an isometry. -/
theorem midCase_fwd (g : P ≃ᵃⁱ[ℝ] P) (v : GView) (h : v.MidCase) : (v.map g).MidCase := by
  obtain ⟨hl, hcol, x, y, hxy, hpts, a, b, ha, hb, hab, hown⟩ := h
  refine ⟨hl, ?_, g x, g y, fun h => hxy (g.injective h), ?_, a, b, ha, hb, hab, ?_⟩
  · intro m hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    exact hcol m' hm'
  · rw [pts_map, hpts, Finset.image_insert, Finset.image_singleton]
  · have ha' : a = 1 - b := by linarith
    have h1 : a • x + b • y = x + b • (y - x) := by rw [ha']; module
    have h2 : a • g x + b • g y = g x + b • (g y - g x) := by rw [ha']; module
    show a • g x + b • g y = g v.own
    rw [← hown, h1, h2, iso_add, map_smul, ← iso_sub]

/-- The middle-of-three case is frame-free. -/
theorem midCase_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) : (v.map g).MidCase ↔ v.MidCase :=
  ⟨fun h => by have h' := midCase_fwd g.symm _ h; rwa [map_symm_map] at h', midCase_fwd g v⟩

open Classical in
/-- An exit witness is transported by an isometry. -/
theorem exitVia_map (g : P ≃ᵃⁱ[ℝ] P) (v : GView) {a b n p : P} (h : v.ExitVia a b n p) :
    (v.map g).ExitVia (g a) (g b) (g.linearIsometryEquiv n) (g p) where
  ha := Finset.mem_image.mpr ⟨(a, 1), h.ha, rfl⟩
  hb := Finset.mem_image.mpr ⟨(b, 1), h.hb, rfl⟩
  mem := by rw [segment_map]; exact Set.mem_image_of_mem _ h.mem
  unit_n := by rw [LinearIsometryEquiv.norm_map]; exact h.unit_n
  perp := by rw [iso_sub, LinearIsometryEquiv.inner_map_map]; exact h.perp
  inside := by
    show inner ℝ (g v.own - g a) (g.linearIsometryEquiv n) < 0
    rw [iso_sub, LinearIsometryEquiv.inner_map_map]
    exact h.inside
  support := by
    intro x hx
    rw [pts_map] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [iso_sub, LinearIsometryEquiv.inner_map_map]
    exact h.support y hy
  away := by
    intro m hm hm0
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    show inner ℝ (g p + (2 : ℝ) • g.linearIsometryEquiv n - g v.own) (g m'.1 - g v.own) ≤ 0
    rw [exitDisp_map, iso_sub, LinearIsometryEquiv.inner_map_map]
    exact h.away m' hm' hm0
  clear := by
    intro m hm hm1
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    show 3 < Metric.infDist (g m'.1)
      (segment ℝ (g v.own) (g p + (2 : ℝ) • g.linearIsometryEquiv n))
    rw [← map_smul, ← iso_add, segment_map, Metric.infDist_image g.isometry]
    exact h.clear m' hm' hm1
  front_a := by
    show 0 < inner ℝ (g p + (2 : ℝ) • g.linearIsometryEquiv n - g v.own) (g a - g v.own)
    rw [exitDisp_map, iso_sub, LinearIsometryEquiv.inner_map_map]
    exact h.front_a
  front_b := by
    show 0 < inner ℝ (g p + (2 : ℝ) • g.linearIsometryEquiv n - g v.own) (g b - g v.own)
    rw [exitDisp_map, iso_sub, LinearIsometryEquiv.inner_map_map]
    exact h.front_b

/-- Existence of an exit is frame-free. -/
theorem exit_map_iff (g : P ≃ᵃⁱ[ℝ] P) (v : GView) :
    (∃ a b n p, (v.map g).ExitVia a b n p) ↔ (∃ a b n p, v.ExitVia a b n p) := by
  constructor
  · rintro ⟨a, b, n, p, h⟩
    have h' := exitVia_map g.symm (v.map g) h
    rw [map_symm_map] at h'
    exact ⟨_, _, _, _, h'⟩
  · rintro ⟨a, b, n, p, h⟩
    exact ⟨_, _, _, _, exitVia_map g v h⟩

open Classical in
/-- Forward equivariance of allowed moves. -/
theorem moves_fwd (g : P ≃ᵃⁱ[ℝ] P) (v : GView) {m : P × Fin 2} (hm : m ∈ v.Moves) :
    (g m.1, m.2) ∈ (v.map g).Moves := by
  unfold GView.Moves at hm ⊢
  have hlight : (v.map g).light = v.light := rfl
  rw [lineCase_map, midCase_map, bd_map, hlight, exit_map_iff]
  split_ifs at hm ⊢ with h1 h2 h3
  · obtain ⟨s, hs1, hs2, rfl⟩ := hm
    refine ⟨g.linearIsometryEquiv s, ?_, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]; exact hs1
    · intro x hx
      rw [pts_map] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      show inner ℝ (g y - g v.own) (g.linearIsometryEquiv s) = 0
      rw [iso_sub, LinearIsometryEquiv.inner_map_map]
      exact hs2 y hy
    · show (g (v.own + (2 : ℝ) • s), (1 : Fin 2)) =
        (g v.own + (2 : ℝ) • g.linearIsometryEquiv s, 1)
      rw [iso_add, map_smul]
  · obtain ⟨u, c, h, rfl⟩ := hm
    refine ⟨g.linearIsometryEquiv u, c, isOut_map g v h, ?_⟩
    show (g (v.own + disp c • u), (1 : Fin 2)) = (g v.own + disp c • g.linearIsometryEquiv u, 1)
    rw [iso_add, map_smul]
  · obtain ⟨a, b, n, p, h, rfl⟩ := hm
    refine ⟨g a, g b, g.linearIsometryEquiv n, g p, exitVia_map g v h, ?_⟩
    show (g (p + (2 : ℝ) • n), (1 : Fin 2)) = (g p + (2 : ℝ) • g.linearIsometryEquiv n, 1)
    rw [iso_add, map_smul]
  · rw [Set.mem_singleton_iff] at hm ⊢
    subst hm
    rfl

/-! ## Helpers: a frame of unit scale is an affine isometry (`engine_isRun`) -/

/-- A frame scales distances by its unit. -/
theorem fr_dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_dist_toLocal F x y

/-- A frame of unit scale, as an affine isometry of the plane (its `toLocal`). -/
noncomputable def frameIso (F : Frame) (h : F.scale = 1) : P ≃ᵃⁱ[ℝ] P :=
  IsometryEquiv.toRealAffineIsometryEquiv
    { toFun := F.toLocal
      invFun := F.toGlobal
      left_inv := F.toGlobal_toLocal
      right_inv := F.toLocal_toGlobal
      isometry_toFun := Isometry.of_dist_eq (fun x y => by rw [fr_dist_toLocal, h, one_mul]) }

theorem frameIso_apply (F : Frame) (h : F.scale = 1) (x : P) : frameIso F h x = F.toLocal x := by
  rw [frameIso, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]; rfl

open Classical in
/-- The engine's view, read by `ofView`, is the global view moved into the robot's frame. -/
theorem engine_view {k : ℕ} (F : Frame) (hF : F.scale = 1) (x : LConf k) (i : Fin k)
    (sn : Common.Multiplicity.View Common.Multiplicity.none P) (inst : DecidableEq (P × Fin 2)) :
    ofView ⟨F.toLocal (x i).1, sn, some (x i).2,
      @Common.Multiplicity.observe _ inst Common.Multiplicity.none
        ((F.toLocal (x i).1, (x i).2) ::ₘ sightColoredRobots Visibility.unlimited
          (fun c i j => SeesFatBoundary c i j) F (pos x) (fun j => (x j).2) i)⟩ =
      (gview x i).map (frameIso F hF) := by
  have hinj : ∀ p q : P, F.toLocal p = F.toLocal q ↔ p = q := fun p q =>
    ⟨fun h => by rw [← F.toGlobal_toLocal p, h, F.toGlobal_toLocal], fun h => by rw [h]⟩
  have hsr : ∀ j, j ∈ sightRobots Visibility.unlimited (fun c i j => SeesFatBoundary c i j)
      (pos x) i ↔ j ≠ i ∧ SeesFatBoundary (pos x) i j := by
    intro j
    simp [sightRobots, visibleRobots, Visibility.Sees, SeesUnlimited]
  simp only [ofView, GView.map, gview, frameIso_apply, Option.getD_some, GView.mk.injEq,
    true_and]
  ext m
  rw [Finset.mem_filter]
  change m ∈ Multiset.toFinset _ ∧ _ ↔ _
  rw [Multiset.mem_toFinset]
  clear inst
  rw [Multiset.mem_cons, Finset.image_image, Finset.mem_image]
  simp only [sightColoredRobots, Multiset.mem_map, Finset.mem_val, hsr, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨hm | ⟨j, ⟨hji, hs⟩, rfl⟩, hne⟩
    · exact (hne (by rw [hm])).elim
    · exact ⟨j, ⟨hji, fun h => hne (by show F.toLocal (x j).1 = _; rw [h]), hs⟩, rfl⟩
  · rintro ⟨j, ⟨hji, hne, hs⟩, rfl⟩
    exact ⟨Or.inr ⟨j, ⟨hji, hs⟩, rfl⟩, fun h => hne ((hinj _ _).mp h)⟩

/-- The allowed moves are always available. -/
theorem moves_nonempty (v : GView) : v.Moves.Nonempty := by
  unfold GView.Moves
  split_ifs with h1 h2 h3
  · obtain ⟨s, hs1, hs2⟩ : ∃ s : P, ‖s‖ = 1 ∧ ∀ x ∈ v.pts, inner ℝ (x - v.own) s = 0 := by
      rcases h1 with ⟨-, hc⟩ | ⟨-, -, x, y, -, hxy⟩
      · obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hc
        obtain ⟨s, hs1, hs2⟩ := perp_unit (x0 - v.own)
        refine ⟨s, hs1, fun x hx => ?_⟩
        rw [hx0, Finset.mem_singleton] at hx
        rw [hx]; exact hs2
      · obtain ⟨s, hs1, hs2⟩ := perp_unit (x - y)
        have hpts : v.pts = {x, y} := hxy.1
        obtain ⟨a, b, -, -, hab, hown⟩ := hxy.2
        refine ⟨s, hs1, fun z hz => ?_⟩
        rw [hpts, Finset.mem_insert, Finset.mem_singleton] at hz
        have hb : b = 1 - a := by linarith
        subst hb
        rcases hz with hz | hz <;> rw [hz]
        · have : x - v.own = (1 - a) • (x - y) := by rw [← hown]; module
          rw [this, inner_smul_left, hs2, mul_zero]
        · have : y - v.own = (-a) • (x - y) := by rw [← hown]; module
          rw [this, inner_smul_left, hs2, mul_zero]
    exact ⟨(v.own + (2 : ℝ) • s, 1), s, hs1, hs2, rfl⟩
  · obtain ⟨u, c, h⟩ := h2
    exact ⟨(v.own + disp c • u, 1), u, c, h, rfl⟩
  · obtain ⟨-, a, b, n, p, h⟩ := h3
    exact ⟨(p + (2 : ℝ) • n, 1), a, b, n, p, h, rfl⟩
  · exact Set.singleton_nonempty _

/-- The rule picks an allowed move. -/
theorem rule_mem (v : GView) : rule v ∈ v.Moves := by
  unfold rule
  rw [dite_eq_left (moves_nonempty v)]
  exact (moves_nonempty v).some_mem

/-- **Frame-freeness of the move set**: the allowed moves commute with every isometry,
reflections included. -/
theorem moves_equivariant (g : P ≃ᵃⁱ[ℝ] P) (v : GView) :
    (v.map g).Moves = (fun m : P × Fin 2 => (g m.1, m.2)) '' v.Moves := by
  ext m
  constructor
  · intro hm
    have h' := moves_fwd g.symm (v.map g) hm
    rw [map_symm_map] at h'
    exact ⟨(g.symm m.1, m.2), h', by simp⟩
  · rintro ⟨m', hm', rfl⟩
    exact moves_fwd g v hm'

/-- **Frame covariance**: whatever the robot's frame, its global move is an allowed move of its
global view. -/
theorem framedMove_mem (F : P ≃ᵃⁱ[ℝ] P) (v : GView) : framedMove F v ∈ v.Moves := by
  have hr := rule_mem (v.map F)
  rw [moves_equivariant] at hr
  obtain ⟨m, hm, hmeq⟩ := hr
  have h1 : m.1 = F.symm (rule (v.map F)).1 := by
    rw [← hmeq]; exact (F.symm_apply_apply m.1).symm
  have h2 : m.2 = (rule (v.map F)).2 := by rw [← hmeq]
  have : m = framedMove F v := Prod.ext h1 h2
  rw [← this]; exact hm

/-- In a global run every robot makes an allowed move of its global view in every round. -/
theorem IsRun.mem_moves {k : ℕ} {c : Config k} {xs : ℕ → LConf k} (hr : IsRun c xs) (t : ℕ)
    (i : Fin k) : xs (t + 1) i ∈ (gview (xs t) i).Moves := by
  obtain ⟨F, hF⟩ := hr.framed
  rw [hF t i]
  exact framedMove_mem _ _

/-- **Equivariance where it holds**: when the move is forced (one allowed move),
the global move does not depend on the frame. -/
theorem framedMove_frame_free (F G : P ≃ᵃⁱ[ℝ] P) (v : GView) (h : v.Moves.Subsingleton) :
    framedMove F v = framedMove G v :=
  h (framedMove_mem F v) (framedMove_mem G v)

/-- **Engine bridge**: the coloured configurations of an admitted run of `alProg` (FSYNC, no
faults, frames chosen by the adversary every round, common unit) form a global run of its start,
with the engine's frames as the run's frames. -/
theorem engine_isRun {k : ℕ} (w : PlaneInstance k)
    (e : PlaneRun axes_fat_fsync_alsaedi ((alProg.run k).at w.pattern))
    (hadm : Compose.Admitted (parts_fat_fsync_alsaedi.readings axes_fat_fsync_alsaedi
      goal_fat_fsync (some .touchAllowed)) _ rfl w e) :
    IsRun w.start (fun t i => (show P × Fin 2 from (e.conf t i).1)) := by
  classical
  have hs : Schedule.IsFSync e.sched := hadm.2.1
  have hf : Common.NoFaults e := hadm.2.2.2
  have hfr : axes_fat_fsync_alsaedi.unit.withUnit _ (fun t i => ((e.adv t).frames i).scale) :=
    hadm.2.2.1
  have hsc : ∀ t i, ((e.adv t).frames i).scale = 1 := PlaneUnit.withUnit.holds hfr
  refine ⟨funext fun i => congrArg (fun x => (x i).1) hadm.1,
    fun t i => frameIso ((e.adv t).frames i) (hsc t i), fun t i => ?_⟩
  have hi : i ∈ e.sched t := hs t ▸ Set.mem_univ i
  have h := hf t i
  unfold Common.RelaxedExecution.FollowsStep Common.step at h
  rw [ite_eq_left hi] at h
  have h1 := congrArg Prod.fst h
  set Fr := (e.adv t).frames i
  set xt : LConf k := fun j => (show P × Fin 2 from (e.conf t j).1)
  set W := (gview xt i).map (frameIso Fr (hsc t i))
  have key : (show P × Fin 2 from (e.conf (t + 1) i).1) = (Fr.toGlobal (rule W).1, (rule W).2) :=
    h1.trans (congrArg (fun V => (Fr.toGlobal (rule V).1, (rule V).2))
      (engine_view Fr (hsc t i) xt i _ _))
  have hsymm : ∀ x, (frameIso Fr (hsc t i)).symm x = Fr.toGlobal x := by
    intro x
    apply (frameIso Fr (hsc t i)).injective
    rw [AffineIsometryEquiv.apply_symm_apply, frameIso_apply, Frame.toLocal_toGlobal]
  show (show P × Fin 2 from (e.conf (t + 1) i).1) = framedMove _ (gview xt i)
  rw [key]
  unfold framedMove
  rw [hsymm]

end MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi
