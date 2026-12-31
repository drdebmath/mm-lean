module

public import MobilityMatters.Survey.Gathering.Models.LightsAsync
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Survey.Gathering.NakaiRule
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Nakai et al.'s three-colour ASYNC gathering, every team: the rule (hub task 1970, piece Rule)

[Nakai2021Asynchronous] Algorithm 4 (3-color-Gather-in-ASYNC, p.20), stated once for every team on
the **support** `S` of the (position, colour) pairs a robot sees (its own pair included, no
multiplicity: exactly the lights-async view), its own point `x` and its own colour `o`:

* the occupied points collinear: **LUMI-Gather-in-ASYNC** (Algorithm 5, p.23), the case table of
  `Nakai.lumi` read on the support;
* otherwise **SIM-for-Unfair** (Algorithm 1, p.8) around **ElectOneLDS** (Algorithm 2, p.11) on the
  convex hull of the occupied points (chirality: `orient` keeps its sign in every frame).

The global meaning is a relation (`ElectDest`, `Out4`): the nearest-vertex tie of ElectOneLDS and
the midpoint tie of Algorithm 5 are the frame's choice.  The program reads the robot's frame and
takes one allowed outcome (`out4L`); `out4L_frame` says it is allowed in global coordinates.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.Nakai (orient cS cM cE)

/-- A support: the (position, colour) pairs shown. -/
abbrev Sp := Finset (P × Fin 3)

/-! ## ElectOneLDS on the occupied points (Algorithm 2, p.11) -/

/-- The occupied points of a support. -/
noncomputable def pts (S : Sp) : Finset P := S.image Prod.fst

/-- The points are on one line (or fewer than three distinct points). -/
def Col (A : Finset P) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, orient a b c = 0

/-- The vertices of the convex hull: the points outside the hull of the others. -/
noncomputable def verts (A : Finset P) : Finset P :=
  A.filter fun x => x ∉ convexHull ℝ (↑(A.erase x) : Set P)

/-- The counter-clockwise successor of a hull vertex (every other vertex to its left). -/
noncomputable def succV (A : Finset P) (v : P) : P :=
  if h : ∃ w ∈ verts A, w ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ w → 0 < orient v w y then h.choose
  else v

/-- The counter-clockwise predecessor of a hull vertex. -/
noncomputable def predV (A : Finset P) (v : P) : P :=
  if h : ∃ u ∈ verts A, u ≠ v ∧ succV A u = v then h.choose else v

/-- The length of the hull edge from `v` to its successor. -/
noncomputable def elen (A : Finset P) (v : P) : ℝ := dist v (succV A v)

/-- The edge from `v` is a minimum edge. -/
def IsMinE (A : Finset P) (v : P) : Prop := ∀ w ∈ verts A, elen A v ≤ elen A w

/-- **Symmetric** (p.10): all hull edges have the same length. -/
def Sym (A : Finset P) : Prop := ∀ v ∈ verts A, ∀ w ∈ verts A, elen A v = elen A w

/-- The centre of the hull (the centre of its vertices). -/
noncomputable def hc (A : Finset P) : P := centre (verts A)

/-- The point `x` is on the boundary of the hull. -/
def OnBd (A : Finset P) (x : P) : Prop := ∃ v ∈ verts A, x ∈ segment ℝ v (succV A v)

/-- **Contractible** (p.10): symmetric with every robot on a vertex or the centre, or asymmetric
with every robot on the boundary. -/
def Contr (A : Finset P) : Prop :=
  (Sym A ∧ ∀ x ∈ A, x ∈ verts A ∨ x = hc A) ∨ (¬ Sym A ∧ ∀ x ∈ A, OnBd A x)

/-- The edge from `v` is contracted: a minimum edge whose predecessor is not one (the rightmost of
consecutive minimum edges, p.11 fn.8); its right end, seen from inside, is `v`. -/
def ChosenE (A : Finset P) (v : P) : Prop := v ∈ verts A ∧ IsMinE A v ∧ ¬ IsMinE A (predV A v)

/-- `v` is a nearest hull vertex of `x`. -/
def NearV (A : Finset P) (x v : P) : Prop := v ∈ verts A ∧ ∀ w ∈ verts A, dist x v ≤ dist x w

/-- **ElectOneLDS** (Algorithm 2, p.11): `d` is an allowed destination of a robot at `x` when the
occupied points are `A` (`d = x`: the robot stays). -/
def ElectDest (A : Finset P) (x d : P) : Prop :=
  if Sym A then
    (if (Contr A ∧ x ≠ hc A) ∨ (¬ Contr A ∧ x ∉ verts A ∧ x ≠ hc A) then d = hc A else d = x)
  else if Contr A then
    (if ∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v then
        ∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v ∧ d = v
      else d = x)
  else (if x ∈ verts A then d = x else NearV A x d)

/-! ## LUMI-Gather-in-ASYNC on a line (Algorithm 5, p.23), on the support -/

/-- The colours shown at the point `x`. -/
noncomputable def colsAt (S : Sp) (x : P) : Finset (Fin 3) :=
  (S.filter fun q => q.1 = x).image Prod.snd

/-- The endpoints: occupied points strictly between no two occupied points. -/
noncomputable def ends (S : Sp) : Finset P :=
  (pts S).filter fun x => ¬ ∃ y ∈ pts S, ∃ z ∈ pts S, Sbtw ℝ y x z

/-- The inner occupied points. -/
noncomputable def innerPts (S : Sp) : Finset P := pts S \ ends S

/-- The midpoint of the segment. -/
noncomputable def mid (S : Sp) : P := centre (ends S)

/-- The number of points showing colour `c`. -/
noncomputable def num (S : Sp) (c : Fin 3) : ℕ := ((pts S).filter fun x => c ∈ colsAt S x).card

/-- The colours shown. -/
noncomputable def colset (S : Sp) : Finset (Fin 3) := S.image Prod.snd

/-- The point showing E (the gathering point, when there is one). -/
noncomputable def pE (S : Sp) : P := centre ((pts S).filter fun x => cE ∈ colsAt S x)

/-- The endpoints nearest to `x`. -/
noncomputable def nearSet (S : Sp) (x : P) : Finset P :=
  (ends S).filter fun e => ∀ e' ∈ ends S, dist x e ≤ dist x e'

/-- The nearest endpoint of `x`; at a tie (the exact midpoint) the bit `tb` chooses. -/
noncomputable def pn (S : Sp) (x : P) (tb : Bool) : P :=
  if h : (nearSet S x).Nonempty then
    (if tb then h.choose else (2 : ℝ) • centre (nearSet S x) - h.choose)
  else x

/-- **LUMI-Gather-in-ASYNC** (Algorithm 5) on a line: new colour and destination of a robot at `x`
with colour `o` (the case table of `Nakai.lumi`, read on the support). -/
noncomputable def lumiN (S : Sp) (x : P) (o : Fin 3) (tb : Bool) : Fin 3 × P :=
  let k := (pts S).card
  let isEnd := x ∈ ends S
  if colset S = {cS} then
    (if k = 1 then (o, x) else if k = 2 then (cM, mid S)
      else if isEnd then (o, x) else (o, pn S x tb))
  else if colset S = {cS, cM} then
    (if num S cS = 1 then (if o = cS then (cE, x) else (o, x))
      else if num S cS = 2 ∧ (∀ y ∈ pts S, cS ∈ colsAt S y → y ∈ ends S) ∧ o = cS then
        (cM, mid S)
      else if 2 ≤ num S cS ∧ o = cS then (cM, x)
      else (o, x))
  else if colset S = {cS, cE} then
    (if k = 2 then (if o = cE then (cS, x) else (o, x))
      else if k = 3 ∧ ∀ y ∈ innerPts S, colsAt S y = {cE} then
        (if 1 < num S cE ∧ isEnd ∧ o = cE then (cS, x)
          else if (∀ y ∈ ends S, colsAt S y = {cS}) ∧ o = cS then (cM, x)
          else (o, x))
      else (o, x))
  else if colset S = {cM} then (cE, x)
  else if colset S = {cM, cE} then
    (if num S cE = 1 ∧ 2 ≤ k then (if x ≠ pE S then (o, pE S) else (o, x))
      else if o = cM then (cE, x) else (o, x))
  else if colset S = {cE} then
    (if k = 1 then (o, x) else if k = 2 then (cS, x)
      else if ∀ y ∈ innerPts S, y = mid S then (if isEnd then (cS, x) else (o, x))
      else if isEnd then (o, x) else (o, mid S))
  else
    (if ((pts S).filter fun y => cS ∈ colsAt S y ∨ cE ∈ colsAt S y).card = 1 ∧ o = cS then
        (cE, x)
      else if k = 3 ∧ (∀ y ∈ innerPts S, colsAt S y = {cE}) ∧ isEnd ∧ o = cS ∧
          (∀ y ∈ ends S, cE ∉ colsAt S y) then (cM, x)
      else (o, x))

/-! ## SIM-for-Unfair (Algorithm 1, p.8) and Algorithm 4 -/

/-- Some robot shows colour `k`. -/
def HasC (S : Sp) (k : Fin 3) : Prop := ∃ q ∈ S, q.2 = k

/-- **SIM-for-Unfair** around a simulated destination `d` (colours S = 0, M = 1, E = 2). -/
noncomputable def simOut (S : Sp) (x : P) (o : Fin 3) (d : P) : Fin 3 × P :=
  if ¬ HasC S cM ∧ ¬ HasC S cE then (if d ≠ x then (cM, d) else (o, x))
  else if HasC S cS ∧ ¬ HasC S cE then (cM, x)
  else if ¬ HasC S cS ∧ HasC S cM then (cE, x)
  else if ¬ HasC S cM then (cS, x)
  else (o, x)

/-- **Algorithm 4, globally**: `r` is an allowed outcome (new colour, destination) of a robot at
`x` with colour `o` seeing the support `S`; `tb` is the frame's midpoint choice. -/
def Out4 (S : Sp) (x : P) (o : Fin 3) (tb : Bool) (r : Fin 3 × P) : Prop :=
  if Col (pts S) then r = lumiN S x o tb
  else ∃ d, ElectDest (pts S) x d ∧ r = simOut S x o d

/-- **Algorithm 4, in the robot's frame**: one allowed outcome. -/
noncomputable def out4L (S : Sp) (x : P) (o : Fin 3) : Fin 3 × P :=
  if Col (pts S) then lumiN S x o true
  else simOut S x o (if h : ∃ d, ElectDest (pts S) x d then h.choose else x)

/-- **The uniform program** (three colours, initially S), for every team. -/
noncomputable def nakaiNProg : PlaneUniformProgram axes_lights_async where
  c := 3
  init := fun _ => false
  initLight := cS
  compute := fun _ v => (fun _ => false, (out4L v.othersLights v.own (v.ownLight.getD cS)).1,
    (out4L v.othersLights v.own (v.ownLight.getD cS)).2)

theorem nakaiNProg_c : nakaiNProg.c = 3 := rfl

/-- A support read in the frame `F`. -/
noncomputable def locS (F : Frame) (S : Sp) : Sp := S.image fun q => (F.toLocal q.1, q.2)

/-! ## Helpers for the frame bridge (hub task 1976)

A chiral frame is an injective affine similarity: it maps convex hulls, segments and strict
betweenness, scales distances by `F.scale` and orientations by `F.scale ^ 2`.  Hence every
ingredient of ElectOneLDS and of LUMI-Gather-in-ASYNC commutes with it (the successor and
predecessor of a hull vertex are unique when they exist).  The hull-vertex lemmas are those of
`NakaiN/Exit.lean` (#1978), copied here because `Exit` imports this file. -/

/-- Every point of a finite set lies in the hull of its hull vertices (finite Krein-Milman). -/
theorem ru_subset_hull_verts (A : Finset P) :
    (A : Set P) ⊆ convexHull ℝ (↑(verts A) : Set P) := by
  have hK : IsCompact (convexHull ℝ (A : Set P)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) A.finite_toSet
  have hext : Set.extremePoints ℝ (convexHull ℝ (A : Set P)) ⊆ (↑(verts A) : Set P) := by
    intro x hx
    have hxA : x ∈ A := extremePoints_convexHull_subset hx
    have h2 := (Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      (convex_convexHull ℝ (A : Set P))).1 hx
    simp only [verts, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨hxA, fun hin => h2.2 ?_⟩
    refine convexHull_mono ?_ hin
    intro z hz
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hz ⊢
    exact ⟨subset_convexHull ℝ _ hz.1, hz.2⟩
  have hkm := closure_convexHull_extremePoints hK (convex_convexHull ℝ (A : Set P))
  intro x hx
  have hx' : x ∈ convexHull ℝ (A : Set P) := subset_convexHull ℝ _ hx
  rw [← hkm] at hx'
  have hcl : IsClosed (convexHull ℝ (↑(verts A) : Set P)) :=
    Set.Finite.isClosed_convexHull (𝕜 := ℝ) (verts A).finite_toSet
  exact (closure_minimal (convexHull_mono hext) hcl) hx'

/-- A nonempty finite set has a hull vertex. -/
theorem ru_verts_nonempty {A : Finset P} (hA : A.Nonempty) : (verts A).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨x, hx⟩ := hA
  have := ru_subset_hull_verts A hx
  rw [h] at this
  simp at this

/-- **ElectOneLDS always allows some destination** (helper form). -/
theorem ru_electDest_exists (A : Finset P) (hA : A.Nonempty) (x : P) : ∃ d, ElectDest A x d := by
  by_cases hS : Sym A
  · by_cases c : (Contr A ∧ x ≠ hc A) ∨ (¬ Contr A ∧ x ∉ verts A ∧ x ≠ hc A)
    · exact ⟨hc A, by unfold ElectDest; rw [ite_eq_left hS, ite_eq_left c]⟩
    · exact ⟨x, by unfold ElectDest; rw [ite_eq_left hS, ite_eq_right c]⟩
  · by_cases hC : Contr A
    · by_cases c : ∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v
      · obtain ⟨v, h1, h2, h3⟩ := c
        refine ⟨v, ?_⟩
        unfold ElectDest
        rw [ite_eq_right hS, ite_eq_left hC, ite_eq_left ⟨v, h1, h2, h3⟩]
        exact ⟨v, h1, h2, h3, rfl⟩
      · exact ⟨x, by unfold ElectDest; rw [ite_eq_right hS, ite_eq_left hC, ite_eq_right c]⟩
    · by_cases c : x ∈ verts A
      · exact ⟨x, by unfold ElectDest; rw [ite_eq_right hS, ite_eq_right hC, ite_eq_left c]⟩
      · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (verts A) (dist x) (ru_verts_nonempty hA)
        refine ⟨v, ?_⟩
        unfold ElectDest
        rw [ite_eq_right hS, ite_eq_right hC, ite_eq_right c]
        exact ⟨hv, hmin⟩

/-! ### A frame as an injective affine similarity -/

/-- The linear part of the local coordinates of a frame. -/
noncomputable def ruLin (F : Frame) : P →ₗ[ℝ] P where
  toFun v := WithLp.toLp (2 : ENNReal) (F.scale • F.R.mulVec v.ofLp)
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_add, Matrix.mulVec_add]
    constructor <;> ring
  map_smul' := by
    intro r x
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_smul, Matrix.mulVec_smul]
    constructor <;> ring

theorem ru_toLocal_eq (F : Frame) (x : P) : F.toLocal x = ruLin F (x - F.origin) := rfl

theorem ru_toLocal_sub (F : Frame) (x y : P) :
    F.toLocal x - F.toLocal y = ruLin F (x - y) := by
  rw [ru_toLocal_eq, ru_toLocal_eq, ← map_sub]; congr 1; abel

theorem ru_cross (F : Frame) (v w : P) :
    Nakai.cross (ruLin F v) (ruLin F w) = F.scale ^ 2 * F.R.det * Nakai.cross v w := by
  simp only [Nakai.cross, ruLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.det_fin_two]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem ru_orient (F : Frame) (hdet : F.R.det = 1) (x y z : P) :
    orient (F.toLocal x) (F.toLocal y) (F.toLocal z) = F.scale ^ 2 * orient x y z := by
  unfold Nakai.orient
  rw [ru_toLocal_sub, ru_toLocal_sub, ru_cross, hdet, mul_one]

theorem ru_pos (F : Frame) (t : ℝ) : 0 < F.scale ^ 2 * t ↔ 0 < t := by
  have h := pow_pos F.scale_pos 2
  constructor
  · intro ht; by_contra hn; push Not at hn; nlinarith
  · intro ht; exact mul_pos h ht

theorem ru_le (F : Frame) (a b : ℝ) : F.scale * a ≤ F.scale * b ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_left F.scale_pos

theorem ru_eq (F : Frame) (a b : ℝ) : F.scale * a = F.scale * b ↔ a = b :=
  ⟨fun h => mul_left_cancel₀ F.scale_pos.ne' h, fun h => by rw [h]⟩

/-- A frame scales every distance by its unit. -/
theorem ru_dist (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

theorem ru_inj (F : Frame) : Function.Injective F.toLocal := fun x y h => by
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

theorem ru_centre (F : Frame) {s : Finset P} (hs : s.Nonempty) :
    centre (s.image F.toLocal) = F.toLocal (centre s) := by
  have := ThreeColourGeometry.centre_frame F s hs
  rw [← this, F.toLocal_toGlobal]

/-- The local coordinates as an affine map. -/
noncomputable def ruAff (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := ruLin F
  map_vadd' p v := by
    show F.toLocal (v + p) = ruLin F v + F.toLocal p
    rw [← sub_eq_iff_eq_add, ru_toLocal_sub, add_sub_cancel_right]

theorem ru_mem_hull (F : Frame) (B : Finset P) (x : P) :
    F.toLocal x ∈ convexHull ℝ (↑(B.image F.toLocal) : Set P) ↔ x ∈ convexHull ℝ (↑B : Set P) := by
  have h := (ruAff F).image_convexHull (↑B : Set P)
  rw [Finset.coe_image]
  change F.toLocal x ∈ convexHull ℝ (⇑(ruAff F) '' ↑B) ↔ _
  rw [← h]
  exact (ru_inj F).mem_set_image

theorem ru_seg (F : Frame) (x a b : P) :
    F.toLocal x ∈ segment ℝ (F.toLocal a) (F.toLocal b) ↔ x ∈ segment ℝ a b := by
  have h := image_segment ℝ (ruAff F) a b
  change F.toLocal x ∈ segment ℝ (ruAff F a) (ruAff F b) ↔ _
  rw [← h]
  exact (ru_inj F).mem_set_image

theorem ru_sbtw (F : Frame) (x y z : P) :
    Sbtw ℝ (F.toLocal x) (F.toLocal y) (F.toLocal z) ↔ Sbtw ℝ x y z :=
  Function.Injective.sbtw_map_iff (f := ruAff F) (ru_inj F)

theorem ru_ex (F : Frame) {p q : P → Prop} (h : ∀ v, q (F.toLocal v) ↔ p v) :
    (∃ z, q z) ↔ ∃ v, p v :=
  ⟨fun ⟨z, hz⟩ => ⟨F.toGlobal z, (h _).1 (by rw [F.toLocal_toGlobal]; exact hz)⟩,
    fun ⟨v, hv⟩ => ⟨_, (h v).2 hv⟩⟩

theorem ru_choose (F : Frame) {p q : P → Prop} (hp : ∃ v, p v) (hq : ∃ z, q z)
    (h : ∀ v, q (F.toLocal v) ↔ p v) (hu : ∀ a b, p a → p b → a = b) :
    hq.choose = F.toLocal hp.choose := by
  have h1 : p (F.toGlobal hq.choose) := (h _).1 (by rw [F.toLocal_toGlobal]; exact hq.choose_spec)
  rw [← hu _ _ h1 hp.choose_spec, F.toLocal_toGlobal]

theorem ru_filter (F : Frame) (A : Finset P) {p q : P → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p (F.toLocal x) ↔ q x) :
    (A.image F.toLocal).filter p = (A.filter q).image F.toLocal := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩; exact ⟨x, ⟨hx, (h x).1 hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (h x).2 hq⟩

/-! ### The hull read in a frame -/

theorem ru_verts (F : Frame) (A : Finset P) :
    verts (A.image F.toLocal) = (verts A).image F.toLocal := by
  unfold verts
  exact ru_filter F A (fun x => by rw [← Finset.image_erase (ru_inj F), ru_mem_hull])

theorem ru_succV_unique (A : Finset P) (v : P) : ∀ a b : P,
    (a ∈ verts A ∧ a ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ a → 0 < orient v a y) →
    (b ∈ verts A ∧ b ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ b → 0 < orient v b y) → a = b := by
  intro a b ha hb
  by_contra hab
  have h1 := ha.2.2 b hb.1 hb.2.1 (Ne.symm hab)
  have h2 := hb.2.2 a ha.1 ha.2.1 hab
  have : orient v b a = - orient v a b := by
    unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
  linarith

theorem ru_succV (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (v : P) :
    succV (A.image F.toLocal) (F.toLocal v) = F.toLocal (succV A v) := by
  have hq : ∀ w, (F.toLocal w ∈ verts (A.image F.toLocal) ∧ F.toLocal w ≠ F.toLocal v ∧
      ∀ y ∈ verts (A.image F.toLocal), y ≠ F.toLocal v → y ≠ F.toLocal w →
        0 < orient (F.toLocal v) (F.toLocal w) y) ↔
      (w ∈ verts A ∧ w ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ w → 0 < orient v w y) := by
    intro w
    simp only [ru_verts, (ru_inj F).mem_finset_image, (ru_inj F).ne_iff, Finset.forall_mem_image,
      ru_orient F hdet, ru_pos]
  unfold succV
  by_cases h : ∃ w ∈ verts A, w ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ w → 0 < orient v w y
  · have h' : ∃ w ∈ verts (A.image F.toLocal), w ≠ F.toLocal v ∧
        ∀ y ∈ verts (A.image F.toLocal), y ≠ F.toLocal v → y ≠ w →
          0 < orient (F.toLocal v) w y := by
      obtain ⟨w, hw⟩ := h; exact ⟨F.toLocal w, (hq w).2 hw⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact ru_choose F h h' hq (ru_succV_unique A v)
  · have h' : ¬ ∃ w ∈ verts (A.image F.toLocal), w ≠ F.toLocal v ∧
        ∀ y ∈ verts (A.image F.toLocal), y ≠ F.toLocal v → y ≠ w →
          0 < orient (F.toLocal v) w y := by
      rintro ⟨z, hz⟩
      apply h
      exact ⟨F.toGlobal z, (hq _).1 (by rw [F.toLocal_toGlobal]; exact hz)⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem ru_succV_spec {A : Finset P} {u v : P} (h : succV A u = v) (hvu : v ≠ u) :
    v ∈ verts A ∧ ∀ y ∈ verts A, y ≠ u → y ≠ v → 0 < orient u v y := by
  unfold succV at h
  split_ifs at h with hh
  · rw [← h]; exact ⟨hh.choose_spec.1, hh.choose_spec.2.2⟩
  · exact absurd h.symm hvu

theorem ru_predV_unique (A : Finset P) (v : P) : ∀ a b : P,
    (a ∈ verts A ∧ a ≠ v ∧ succV A a = v) → (b ∈ verts A ∧ b ≠ v ∧ succV A b = v) → a = b := by
  intro a b ha hb
  by_contra hab
  have h1 := (ru_succV_spec ha.2.2 (Ne.symm ha.2.1)).2 b hb.1 (Ne.symm hab) hb.2.1
  have h2 := (ru_succV_spec hb.2.2 (Ne.symm hb.2.1)).2 a ha.1 hab ha.2.1
  have : orient b v a = - orient a v b := by
    unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
  linarith

theorem ru_predV (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (v : P) :
    predV (A.image F.toLocal) (F.toLocal v) = F.toLocal (predV A v) := by
  have hq : ∀ u, (F.toLocal u ∈ verts (A.image F.toLocal) ∧ F.toLocal u ≠ F.toLocal v ∧
      succV (A.image F.toLocal) (F.toLocal u) = F.toLocal v) ↔
      (u ∈ verts A ∧ u ≠ v ∧ succV A u = v) := by
    intro u
    rw [ru_verts, (ru_inj F).mem_finset_image, (ru_inj F).ne_iff, ru_succV F hdet,
      (ru_inj F).eq_iff]
  unfold predV
  by_cases h : ∃ u ∈ verts A, u ≠ v ∧ succV A u = v
  · have h' : ∃ u ∈ verts (A.image F.toLocal), u ≠ F.toLocal v ∧
        succV (A.image F.toLocal) u = F.toLocal v := by
      obtain ⟨u, hu⟩ := h; exact ⟨F.toLocal u, (hq u).2 hu⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact ru_choose F h h' hq (ru_predV_unique A v)
  · have h' : ¬ ∃ u ∈ verts (A.image F.toLocal), u ≠ F.toLocal v ∧
        succV (A.image F.toLocal) u = F.toLocal v := by
      rintro ⟨z, hz⟩
      apply h
      exact ⟨F.toGlobal z, (hq _).1 (by rw [F.toLocal_toGlobal]; exact hz)⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem ru_elen (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (v : P) :
    elen (A.image F.toLocal) (F.toLocal v) = F.scale * elen A v := by
  unfold elen; rw [ru_succV F hdet, ru_dist]

theorem ru_isMinE (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (v : P) :
    IsMinE (A.image F.toLocal) (F.toLocal v) ↔ IsMinE A v := by
  unfold IsMinE
  simp only [ru_verts, Finset.forall_mem_image, ru_elen F hdet, ru_le]

theorem ru_sym (F : Frame) (hdet : F.R.det = 1) (A : Finset P) :
    Sym (A.image F.toLocal) ↔ Sym A := by
  unfold Sym
  simp only [ru_verts, Finset.forall_mem_image, ru_elen F hdet, ru_eq]

theorem ru_hc (F : Frame) {A : Finset P} (hA : A.Nonempty) :
    hc (A.image F.toLocal) = F.toLocal (hc A) := by
  unfold hc; rw [ru_verts, ru_centre F (ru_verts_nonempty hA)]

theorem ru_onBd (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (x : P) :
    OnBd (A.image F.toLocal) (F.toLocal x) ↔ OnBd A x := by
  unfold OnBd
  simp only [ru_verts, Finset.exists_mem_image, ru_succV F hdet, ru_seg]

theorem ru_contr (F : Frame) (hdet : F.R.det = 1) {A : Finset P} (hA : A.Nonempty) :
    Contr (A.image F.toLocal) ↔ Contr A := by
  unfold Contr
  simp only [ru_sym F hdet, Finset.forall_mem_image, ru_verts, (ru_inj F).mem_finset_image,
    ru_hc F hA, (ru_inj F).eq_iff, ru_onBd F hdet]

theorem ru_chosen (F : Frame) (hdet : F.R.det = 1) (A : Finset P) (v : P) :
    ChosenE (A.image F.toLocal) (F.toLocal v) ↔ ChosenE A v := by
  unfold ChosenE
  rw [ru_verts, (ru_inj F).mem_finset_image, ru_isMinE F hdet, ru_predV F hdet, ru_isMinE F hdet]

theorem ru_nearV (F : Frame) (A : Finset P) (x d : P) :
    NearV (A.image F.toLocal) (F.toLocal x) (F.toLocal d) ↔ NearV A x d := by
  unfold NearV
  simp only [ru_verts, (ru_inj F).mem_finset_image, Finset.forall_mem_image, ru_dist, ru_le]

/-- **ElectOneLDS commutes with a chiral frame.** -/
theorem ru_electDest (F : Frame) (hdet : F.R.det = 1) {A : Finset P} (hA : A.Nonempty)
    (x d : P) :
    ElectDest (A.image F.toLocal) (F.toLocal x) (F.toLocal d) ↔ ElectDest A x d := by
  have hS := ru_sym F hdet A
  have hC := ru_contr F hdet hA
  have hh := ru_hc F hA
  unfold ElectDest
  by_cases s : Sym A
  · rw [ite_eq_left (hS.2 s), ite_eq_left s]
    have e : ((Contr (A.image F.toLocal) ∧ F.toLocal x ≠ hc (A.image F.toLocal)) ∨
        (¬ Contr (A.image F.toLocal) ∧ F.toLocal x ∉ verts (A.image F.toLocal) ∧
          F.toLocal x ≠ hc (A.image F.toLocal))) ↔
        ((Contr A ∧ x ≠ hc A) ∨ (¬ Contr A ∧ x ∉ verts A ∧ x ≠ hc A)) := by
      simp only [hC, hh, ru_verts, (ru_inj F).ne_iff, (ru_inj F).mem_finset_image]
    by_cases c : (Contr A ∧ x ≠ hc A) ∨ (¬ Contr A ∧ x ∉ verts A ∧ x ≠ hc A)
    · rw [ite_eq_left (e.2 c), ite_eq_left c, hh, (ru_inj F).eq_iff]
    · rw [ite_eq_right (mt e.1 c), ite_eq_right c, (ru_inj F).eq_iff]
  · rw [ite_eq_right (mt hS.1 s), ite_eq_right s]
    by_cases k : Contr A
    · rw [ite_eq_left (hC.2 k), ite_eq_left k]
      have e1 : (∃ v, ChosenE (A.image F.toLocal) v ∧
          F.toLocal x ∈ segment ℝ v (succV (A.image F.toLocal) v) ∧ F.toLocal x ≠ v) ↔
          (∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v) :=
        ru_ex F (fun v => by
          simp only [ru_chosen F hdet, ru_succV F hdet, ru_seg, (ru_inj F).ne_iff])
      have e2 : (∃ v, ChosenE (A.image F.toLocal) v ∧
          F.toLocal x ∈ segment ℝ v (succV (A.image F.toLocal) v) ∧ F.toLocal x ≠ v ∧
            F.toLocal d = v) ↔
          (∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v ∧ d = v) :=
        ru_ex F (fun v => by
          simp only [ru_chosen F hdet, ru_succV F hdet, ru_seg, (ru_inj F).ne_iff,
            (ru_inj F).eq_iff])
      by_cases c : ∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v
      · rw [ite_eq_left (e1.2 c), ite_eq_left c]; exact e2
      · rw [ite_eq_right (mt e1.1 c), ite_eq_right c, (ru_inj F).eq_iff]
    · rw [ite_eq_right (mt hC.1 k), ite_eq_right k]
      by_cases c : x ∈ verts A
      · rw [ite_eq_left (show F.toLocal x ∈ verts (A.image F.toLocal) by
            rw [ru_verts]; exact Finset.mem_image_of_mem _ c), ite_eq_left c, (ru_inj F).eq_iff]
      · rw [ite_eq_right (show F.toLocal x ∉ verts (A.image F.toLocal) by
            rw [ru_verts, (ru_inj F).mem_finset_image]; exact c), ite_eq_right c]
        exact ru_nearV F A x d

theorem ru_col (F : Frame) (hdet : F.R.det = 1) (A : Finset P) :
    Col (A.image F.toLocal) ↔ Col A := by
  have h0 : ∀ a b c : P, orient (F.toLocal a) (F.toLocal b) (F.toLocal c) = 0 ↔
      orient a b c = 0 := fun a b c => by
    rw [ru_orient F hdet]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_pos F.scale_pos 2).ne',
      fun h => by rw [h, mul_zero]⟩
  unfold Col
  simp only [Finset.forall_mem_image, h0]

/-! ### The supports read in a frame -/

theorem ru_pts (F : Frame) (S : Sp) : pts (locS F S) = (pts S).image F.toLocal := by
  unfold pts locS; rw [Finset.image_image, Finset.image_image]; rfl

theorem ru_colsAt (F : Frame) (S : Sp) (x : P) : colsAt (locS F S) (F.toLocal x) = colsAt S x := by
  ext c
  simp only [colsAt, locS, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨a', b', h, he⟩, hx⟩, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨a', b', ⟨h, (ru_inj F) hx⟩, rfl⟩
  · rintro ⟨a, b, ⟨h, rfl⟩, rfl⟩
    exact ⟨F.toLocal a, b, ⟨⟨a, b, h, rfl⟩, rfl⟩, rfl⟩

theorem ru_colset (F : Frame) (S : Sp) : colset (locS F S) = colset S := by
  unfold colset locS; rw [Finset.image_image]; rfl

theorem ru_hasC (F : Frame) (S : Sp) (k : Fin 3) : HasC (locS F S) k ↔ HasC S k := by
  unfold HasC locS
  simp only [Finset.exists_mem_image]

theorem ru_ends (F : Frame) (S : Sp) : ends (locS F S) = (ends S).image F.toLocal := by
  unfold ends
  rw [ru_pts]
  exact ru_filter F _ (fun x => by simp only [Finset.exists_mem_image, ru_sbtw])

theorem ru_inner (F : Frame) (S : Sp) : innerPts (locS F S) = (innerPts S).image F.toLocal := by
  unfold innerPts; rw [ru_pts, ru_ends, Finset.image_sdiff _ _ (ru_inj F)]

theorem ru_verts_sub_ends (S : Sp) : verts (pts S) ⊆ ends S := by
  intro x hx
  obtain ⟨hxA, hxn⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨hxA, ?_⟩
  rintro ⟨y, hy, z, hz, hs⟩
  apply hxn
  have hseg : x ∈ segment ℝ y z := mem_segment_iff_wbtw.2 hs.1
  refine segment_subset_convexHull ?_ ?_ hseg
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hs.2.1, hy⟩)
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hs.2.2, hz⟩)

theorem ru_ends_nonempty {S : Sp} (h : (pts S).Nonempty) : (ends S).Nonempty :=
  (ru_verts_nonempty h).mono (ru_verts_sub_ends S)

theorem ru_mid (F : Frame) (S : Sp) (h : (pts S).Nonempty) : mid (locS F S) = F.toLocal (mid S) := by
  unfold mid; rw [ru_ends, ru_centre F (ru_ends_nonempty h)]

theorem ru_num (F : Frame) (S : Sp) (c : Fin 3) : num (locS F S) c = num S c := by
  have e : ((pts (locS F S)).filter fun x => c ∈ colsAt (locS F S) x) =
      ((pts S).filter fun x => c ∈ colsAt S x).image F.toLocal := by
    rw [ru_pts]; exact ru_filter F _ (fun x => by rw [ru_colsAt])
  unfold num; rw [e, Finset.card_image_of_injective _ (ru_inj F)]

theorem ru_cardSE (F : Frame) (S : Sp) :
    (((pts S).image F.toLocal).filter fun y =>
        cS ∈ colsAt (locS F S) y ∨ cE ∈ colsAt (locS F S) y).card =
      ((pts S).filter fun y => cS ∈ colsAt S y ∨ cE ∈ colsAt S y).card := by
  rw [ru_filter F _ (q := fun y => cS ∈ colsAt S y ∨ cE ∈ colsAt S y)
    (fun y => by simp only [ru_colsAt]), Finset.card_image_of_injective _ (ru_inj F)]

theorem ru_pE (F : Frame) (S : Sp) (h : num S cE = 1) : pE (locS F S) = F.toLocal (pE S) := by
  have hne : ((pts S).filter fun x => cE ∈ colsAt S x).Nonempty := by
    rw [← Finset.card_pos]; unfold num at h; omega
  have e : ((pts (locS F S)).filter fun x => cE ∈ colsAt (locS F S) x) =
      ((pts S).filter fun x => cE ∈ colsAt S x).image F.toLocal := by
    rw [ru_pts]; exact ru_filter F _ (fun x => by rw [ru_colsAt])
  unfold pE; rw [e, ru_centre F hne]

theorem ru_nearSet (F : Frame) (S : Sp) (x : P) :
    nearSet (locS F S) (F.toLocal x) = (nearSet S x).image F.toLocal := by
  unfold nearSet
  rw [ru_ends]
  exact ru_filter F _ (fun e => by simp only [Finset.forall_mem_image, ru_dist, ru_le])

/-! ### On a line: at most two ends, so the midpoint tie is a bit -/

theorem ru_col3 {a b c : P} (hab : a ≠ b) (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set P) := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  refine ⟨b - a, ?_⟩
  unfold Nakai.orient Nakai.cross at h
  simp only [PiLp.sub_apply] at h
  have hu : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    have : b - a = 0 := by
      ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.zero_apply]; exact hcon.1
      · simp only [PiLp.sub_apply, PiLp.zero_apply]; exact hcon.2
    exact (sub_eq_zero.1 this).symm
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · exact ⟨0, by rw [hp, zero_smul, zero_vadd]⟩
  · exact ⟨1, by rw [hp, one_smul, vadd_eq_add, sub_add_cancel]⟩
  · rw [hp]
    rcases hu with hu | hu
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      rw [vadd_eq_add]
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue]
        rw [div_mul_cancel₀ _ hu]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue]
        have : (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = c 1 - a 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff hu]; linear_combination -h
        linarith
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      rw [vadd_eq_add]
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue]
        have : (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) = c 0 - a 0 := by
          rw [div_mul_eq_mul_div, div_eq_iff hu]; linear_combination h
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue]
        rw [div_mul_cancel₀ _ hu]; ring

theorem ru_ends3 {S : Sp} (hcol : Col (pts S)) :
    ∀ a ∈ ends S, ∀ b ∈ ends S, ∀ c ∈ ends S, a = b ∨ a = c ∨ b = c := by
  intro a ha b hb c hc
  by_contra hne
  push Not at hne
  obtain ⟨hab, hac, hbc⟩ := hne
  have hA := Finset.mem_filter.1 ha
  have hB := Finset.mem_filter.1 hb
  have hC := Finset.mem_filter.1 hc
  rcases (ru_col3 hab (hcol a hA.1 b hB.1 c hC.1)).wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hB.2 ⟨a, hA.1, c, hC.1, h, Ne.symm hab, hbc⟩
  · exact hC.2 ⟨b, hB.1, a, hA.1, h, Ne.symm hbc, Ne.symm hac⟩
  · exact hA.2 ⟨c, hC.1, b, hB.1, h, hac, hab⟩

theorem ru_two {N : Finset P} (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a = b ∨ a = c ∨ b = c)
    {c e : P} (hc : c ∈ N) (he : e ∈ N) : e = c ∨ e = (2 : ℝ) • centre N - c := by
  by_cases hec : e = c
  · exact Or.inl hec
  · right
    have hN' : N = {c, e} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases h3 z hz c hc e he with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h.symm hec
      · rintro (rfl | rfl) <;> assumption
    rw [hN', centre, Finset.card_pair (Ne.symm hec), Finset.sum_pair (Ne.symm hec)]
    push_cast; module

/-- The nearest end chosen in the frame is a nearest end of the global support, for one bit. -/
theorem ru_pn (F : Frame) (S : Sp) (x : P) (hcol : Col (pts S)) :
    ∃ tb, pn (locS F S) (F.toLocal x) true = F.toLocal (pn S x tb) := by
  have hN := ru_nearSet F S x
  unfold pn
  by_cases hne : (nearSet S x).Nonempty
  · have hne' : (nearSet (locS F S) (F.toLocal x)).Nonempty := by rw [hN]; exact hne.image _
    have hmem : hne'.choose ∈ (nearSet S x).image F.toLocal := by rw [← hN]; exact hne'.choose_spec
    obtain ⟨e, he, hLe⟩ := Finset.mem_image.1 hmem
    have h3 : ∀ a ∈ nearSet S x, ∀ b ∈ nearSet S x, ∀ c ∈ nearSet S x, a = b ∨ a = c ∨ b = c :=
      fun a ha b hb c hc => ru_ends3 hcol a (Finset.filter_subset _ _ ha) b
        (Finset.filter_subset _ _ hb) c (Finset.filter_subset _ _ hc)
    rcases ru_two h3 hne.choose_spec he with h | h
    · refine ⟨true, ?_⟩
      rw [dite_eq_left hne', dite_eq_left hne]
      simp only [↓reduceIte]
      rw [← hLe, h]
    · refine ⟨false, ?_⟩
      rw [dite_eq_left hne', dite_eq_left hne]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← hLe, h]
  · have hne' : ¬ (nearSet (locS F S) (F.toLocal x)).Nonempty := by
      rw [hN, Finset.image_nonempty]; exact hne
    exact ⟨true, by rw [dite_eq_right hne', dite_eq_right hne]⟩

/-- An outcome with its destination read in the frame. -/
noncomputable def ru_pm (F : Frame) (r : Fin 3 × P) : Fin 3 × P := (r.1, F.toLocal r.2)

theorem ru_pm_mk (F : Frame) (a : Fin 3) (b : P) : ru_pm F (a, b) = (a, F.toLocal b) := rfl

theorem ru_lumiN (F : Frame) (S : Sp) (x : P) (o : Fin 3) (hx : x ∈ pts S) (tb : Bool)
    (hpn : pn (locS F S) (F.toLocal x) true = F.toLocal (pn S x tb)) :
    lumiN (locS F S) (F.toLocal x) o true = ru_pm F (lumiN S x o tb) := by
  have hne : (pts S).Nonempty := ⟨x, hx⟩
  by_cases hE : num S cE = 1
  · simp only [lumiN, ru_colset, ru_pts, Finset.card_image_of_injective _ (ru_inj F), ru_ends,
      (ru_inj F).mem_finset_image, ru_num, Finset.forall_mem_image, ru_colsAt, ru_inner,
      ru_mid F S hne, (ru_inj F).eq_iff, (ru_inj F).ne_iff, ru_cardSE F S, ru_pE F S hE, hpn,
      apply_ite (ru_pm F), ru_pm_mk]
  · simp only [lumiN, ru_colset, ru_pts, Finset.card_image_of_injective _ (ru_inj F), ru_ends,
      (ru_inj F).mem_finset_image, ru_num, Finset.forall_mem_image, ru_colsAt, ru_inner,
      ru_mid F S hne, (ru_inj F).eq_iff, ru_cardSE F S, hpn, hE, false_and,
      ↓reduceIte, apply_ite (ru_pm F), ru_pm_mk]

theorem ru_simOut (F : Frame) (S : Sp) (x : P) (o : Fin 3) (d : P) :
    simOut (locS F S) (F.toLocal x) o (F.toLocal d) =
      ((simOut S x o d).1, F.toLocal (simOut S x o d).2) := by
  unfold simOut
  simp only [ru_hasC, (ru_inj F).ne_iff]
  split_ifs <;> rfl

/-- **The rule read in a chiral frame is allowed globally**: for every frame without reflection,
the outcome the program computes in the frame, mapped back, is an allowed global outcome (for one
midpoint choice). -/
theorem out4L_frame (F : Frame) (hdet : F.R.det = 1) (S : Sp) (x : P) (o : Fin 3)
    (hx : x ∈ pts S) :
    ∃ tb, Out4 S x o tb ((out4L (locS F S) (F.toLocal x) o).1,
      F.toGlobal (out4L (locS F S) (F.toLocal x) o).2) := by
  have hne : (pts S).Nonempty := ⟨x, hx⟩
  by_cases hcol : Col (pts S)
  · obtain ⟨tb, hpn⟩ := ru_pn F S x hcol
    refine ⟨tb, ?_⟩
    have hcolL : Col (pts (locS F S)) := by rw [ru_pts, ru_col F hdet]; exact hcol
    have hout : out4L (locS F S) (F.toLocal x) o = lumiN (locS F S) (F.toLocal x) o true := by
      unfold out4L; rw [ite_eq_left hcolL]
    unfold Out4
    rw [ite_eq_left hcol, hout, ru_lumiN F S x o hx tb hpn]
    exact Prod.ext rfl (Frame.toGlobal_toLocal F _)
  · refine ⟨true, ?_⟩
    have hcolL : ¬ Col (pts (locS F S)) := by rw [ru_pts, ru_col F hdet]; exact hcol
    have hex : ∃ d, ElectDest (pts (locS F S)) (F.toLocal x) d :=
      ru_electDest_exists _ (by rw [ru_pts]; exact hne.image _) _
    have hout : out4L (locS F S) (F.toLocal x) o = simOut (locS F S) (F.toLocal x) o hex.choose := by
      unfold out4L; rw [ite_eq_right hcolL, dite_eq_left hex]
    have hd := hex.choose_spec
    set d := hex.choose
    have hd' : ElectDest (pts S) x (F.toGlobal d) := by
      rw [← ru_electDest F hdet hne, Frame.toLocal_toGlobal, ← ru_pts F S]; exact hd
    unfold Out4
    rw [ite_eq_right hcol, hout]
    refine ⟨F.toGlobal d, hd', ?_⟩
    have h2 : simOut (locS F S) (F.toLocal x) o d =
        simOut (locS F S) (F.toLocal x) o (F.toLocal (F.toGlobal d)) := by
      rw [Frame.toLocal_toGlobal]
    rw [h2, ru_simOut]
    exact Prod.ext rfl (Frame.toGlobal_toLocal F _)

/-- ElectOneLDS always allows some destination. -/
theorem electDest_exists (A : Finset P) (hA : A.Nonempty) (x : P) : ∃ d, ElectDest A x d := by
  exact ru_electDest_exists A hA x

end MobilityMatters.Survey.Gathering.NakaiN
