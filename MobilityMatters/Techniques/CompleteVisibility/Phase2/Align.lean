module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight

@[expose] public section

/-!
# Phase 2, round 2: scouts move onto the parabolic arcs

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–340 | `phase2_align_of_decode` | PROVED (given a correct decoder, Phase2Decodes) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane


/-- The linear part of a frame `F`: it sends a vector `v` to `F.scale • F.R.mulVec v.ofLp`, i.e. it rotates `v` by the frame rotation `F.R` and then scales it by `F.scale`. No hypothesis on `F` is needed; the scaling and rotation are exactly those of the frame. -/
noncomputable def alignLin (F : Frame) : P →ₗ[ℝ] P where
  toFun v := WithLp.toLp 2 (F.scale • F.R.mulVec v.ofLp)
  map_add' v w := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_add, smul_add]
  map_smul' r v := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_smul, smul_smul, mul_comm]

/-- The local coordinates of a frame turn the difference of two points into the image under `alignLin` of their difference. -/
private theorem alignLocal_sub (F : Frame) (x y : P) :
    F.toLocal x - F.toLocal y = alignLin F (x - y) := by
  change alignLin F (x - F.origin) - alignLin F (y - F.origin) = _
  rw [← map_sub]
  congr 1
  abel

/-- Translating a point `x` by `z` before taking local coordinates equals taking local coordinates of `x` and adding `alignLin F z`. -/
private theorem alignLocal_add (F : Frame) (x z : P) :
    F.toLocal (x + z) = F.toLocal x + alignLin F z := by
  apply sub_eq_iff_eq_add'.mp
  rw [alignLocal_sub, add_sub_cancel_left]

/-- The linear part `alignLin F` of a frame scales inner products by the square of the frame scale (rotation preserves them). -/
private theorem alignInner (F : Frame) (x y : P) :
    inner ℝ (alignLin F x) (alignLin F y) = F.scale ^ 2 * inner ℝ x y := by
  simp only [alignLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_smul,
    real_inner_smul_left, real_inner_smul_right]
  have he : inner ℝ (WithLp.toLp 2 (F.R.mulVec x.ofLp) : P)
      (WithLp.toLp 2 (F.R.mulVec y.ofLp)) = inner ℝ x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change dotProduct (F.R.mulVec y.ofLp) (F.R.mulVec x.ofLp) = dotProduct y.ofLp x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, F.rot_rot_transpose]
  rw [he]
  ring

/-- The linear part `alignLin F` of a frame multiplies norms by the frame scale. -/
private theorem alignNorm (F : Frame) (x : P) :
    ‖alignLin F x‖ = F.scale * ‖x‖ := by
  have h := alignInner F x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (alignLin F x), mul_nonneg F.scale_pos.le (norm_nonneg x)]

/-- Passing to local coordinates of a frame multiplies distances by the frame scale. -/
private theorem alignDist (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  simp only [dist_eq_norm, alignLocal_sub, alignNorm]

/-- The foot parameter of `z` on the line through `a` and `b`: the scalar `t = alignParam a b z` defined by `inner ℝ (b - a) (z - a) / ‖b - a‖ ^ 2`. When `a ≠ b`, `a + t • (b - a)` is the orthogonal projection of `z` onto that line, so `t = 0` gives `a`, `t = 1` gives `b`, and values outside `[0, 1]` lie on the line beyond the segment `a`–`b`. The formula is used as written also when `a = b`, where the denominator is `0`. -/
noncomputable def alignParam (a b z : P) : ℝ :=
  inner ℝ (b - a) (z - a) / ‖b - a‖ ^ 2

/-- The foot of the perpendicular from `z` onto the line through `a` and `b`, defined as `a + alignParam a b z • (b - a)`. It is the point on the line through `a` and `b` at parameter `alignParam a b z`; when `a ≠ b` it is the orthogonal projection of `z` onto that line, and in particular `alignFoot a b z` lies on the line through `a` and `b`. -/
noncomputable def alignFoot (a b z : P) : P :=
  a + alignParam a b z • (b - a)

/-- The foot parameter of `z` on the line through `a` and `b` does not depend on the frame: it is the same computed in local coordinates. -/
private theorem alignParam_frame (F : Frame) (a b z : P) :
    alignParam (F.toLocal a) (F.toLocal b) (F.toLocal z) = alignParam a b z := by
  simp only [alignParam, alignLocal_sub, alignInner, alignNorm, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ F.scale_pos.ne')]

/-- The foot of the perpendicular from `z` onto the line through `a` and `b` commutes with taking local coordinates of a frame. -/
private theorem alignFoot_frame (F : Frame) (a b z : P) :
    alignFoot (F.toLocal a) (F.toLocal b) (F.toLocal z) = F.toLocal (alignFoot a b z) := by
  simp only [alignFoot, alignParam_frame, alignLocal_sub, alignLocal_add, map_smul]

/-- For distinct `a` and `b`, exchanging the two line points replaces the foot parameter `t` of `z` by `1 - t`. -/
private theorem alignParam_swap {a b : P} (hab : a ≠ b) (z : P) :
    alignParam b a z = 1 - alignParam a b z := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  unfold alignParam
  rw [show a - b = -(b - a) by abel, norm_neg, inner_neg_left,
    show z - b = (z - a) - (b - a) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp [hn]
  ring

/-- For distinct `a` and `b`, the foot of the perpendicular from `z` is the same point whichever order the two line points are given in. -/
private theorem alignFoot_swap {a b : P} (hab : a ≠ b) (z : P) :
    alignFoot b a z = alignFoot a b z := by
  unfold alignFoot
  rw [alignParam_swap hab, show a - b = -(b - a) by abel]
  module

open scoped Pointwise in
/-- The diameter of a set of points in local coordinates of a frame is the frame scale times the diameter of the set. -/
private theorem alignDiameter_frame (F : Frame) (C : Set P) :
    phase2Diameter (F.toLocal '' C) = F.scale * phase2Diameter C := by
  unfold phase2Diameter
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg F.scale_pos.le]
  congr 1
  ext d
  change (∃ a ∈ F.toLocal '' C, ∃ b ∈ F.toLocal '' C, d = dist a b) ↔ _
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨dist a b, ⟨a, ha, b, hb, rfl⟩, (alignDist F a b).symm⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (alignDist F a b).symm⟩

open scoped Pointwise in
/-- The clearance of a set of points in local coordinates of a frame is the frame scale times the clearance of the set. -/
private theorem alignClearance_frame (F : Frame) (C : Set P) :
    phase2Clearance (F.toLocal '' C) = F.scale * phase2Clearance C := by
  have hinj : Function.Injective F.toLocal := (show Function.LeftInverse F.toGlobal F.toLocal from F.toGlobal_toLocal).injective
  have hd (a b z : P) : phase2LineDist (F.toLocal a) (F.toLocal b) (F.toLocal z) =
      F.scale * phase2LineDist a b z := by
    change dist (F.toLocal z) (alignFoot (F.toLocal a) (F.toLocal b) (F.toLocal z)) = _
    rw [alignFoot_frame, alignDist]
    rfl
  unfold phase2Clearance
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg F.scale_pos.le]
  congr 1
  ext d
  change (0 < d ∧ ∃ a ∈ F.toLocal '' C, ∃ b ∈ F.toLocal '' C, ∃ z ∈ F.toLocal '' C,
    a ≠ b ∧ d = phase2LineDist a b z) ↔ _
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hp, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨z, hz, rfl⟩, hn, rfl⟩
    rw [hd] at hp
    exact ⟨_, ⟨(mul_pos_iff_of_pos_left F.scale_pos).mp hp, a, ha, b, hb, z, hz,
      fun e => hn (congrArg F.toLocal e), rfl⟩, (hd a b z).symm⟩
  · rintro ⟨_, ⟨hp, a, ha, b, hb, z, hz, hn, rfl⟩, rfl⟩
    exact ⟨mul_pos F.scale_pos hp, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩,
      _, ⟨z, hz, rfl⟩, fun e => hn (hinj e), (hd a b z).symm⟩

/-- The alignment target for a point `z` relative to the line through `a` and `b`, the corner set `C` and a corner point `c`. Starting from `alignFoot a b z`, it moves along `outward := alignFoot a b c - c`, the vector from `c` towards its foot on the line through `a` and `b`, by the scalar `weight / ‖outward‖`, where `weight := phase2Clearance C / (100 * phase2Diameter C ^ 2) * ‖b - a‖ ^ 2 * (t * (1 - t))` and `t := alignParam a b z`. When `outward ≠ 0` the displacement therefore has direction `outward / ‖outward‖` and length `weight`. -/
noncomputable def alignTarget (C : Set P) (a b z c : P) : P :=
  let t := alignParam a b z
  let outward := alignFoot a b c - c
  let weight := phase2Clearance C / (100 * phase2Diameter C ^ 2) * ‖b - a‖ ^ 2 * (t * (1 - t))
  alignFoot a b z + (weight / ‖outward‖) • outward

/-- For distinct `a` and `b`, the alignment target does not depend on the order in which the two edge endpoints are given. -/
private theorem alignTarget_swap {a b : P} (hab : a ≠ b) (C : Set P) (z c : P) :
    alignTarget C b a z c = alignTarget C a b z c := by
  simp only [alignTarget, alignParam_swap hab, alignFoot_swap hab]
  rw [show a - b = -(b - a) by abel, norm_neg]
  congr 2
  ring

/-- The alignment target commutes with a frame: computing it from the local-coordinate images of the corner set, edge endpoints, `z` and `c` gives the local coordinates of the target computed in global coordinates. -/
private theorem alignTarget_frame (F : Frame) (C : Set P) (a b z c : P) :
    alignTarget (F.toLocal '' C) (F.toLocal a) (F.toLocal b) (F.toLocal z) (F.toLocal c) =
      F.toLocal (alignTarget C a b z c) := by
  simp only [alignTarget, alignParam_frame, alignFoot_frame, alignClearance_frame,
    alignDiameter_frame, alignLocal_sub, alignNorm, alignLocal_add, map_smul]
  congr 2
  rw [mul_pow, mul_pow, show 100 * (F.scale ^ 2 * phase2Diameter C ^ 2) =
    F.scale ^ 2 * (100 * phase2Diameter C ^ 2) by ring, div_mul_eq_mul_div,
    div_mul_eq_mul_div]
  -- The common factor of the two squared lengths cancels.
  by_cases hD : phase2Diameter C = 0
  · simp [hD]
  by_cases hr : ‖alignFoot a b c - c‖ = 0
  · simp [hr]
  field_simp [F.scale_pos.ne', hD, hr]

/-- The inner product of two plane points is the sum of the products of their two coordinates. -/
private theorem alignInner_coords (x y : P) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- If `u` and `n` are orthogonal unit vectors of the plane, every vector `w` equals its component along `u` times `u` plus its component along `n` times `n`. -/
private theorem alignDecompose {u n : P} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : inner ℝ u n = 0) (w : P) :
    w = inner ℝ u w • u + inner ℝ n w • n := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnu : inner ℝ n u = 0 := by rwa [real_inner_comm]
  let r := w - (inner ℝ u w • u + inner ℝ n w • n)
  have hur : inner ℝ u r = 0 := by
    simp [r, inner_sub_right, inner_add_right, real_inner_smul_right, hu, hun]
  have hnr : inner ℝ n r = 0 := by
    simp [r, inner_sub_right, inner_add_right, real_inner_smul_right, hn, hnu]
  rw [alignInner_coords] at huu hnn hun hur hnr
  let det := u.ofLp 0 * n.ofLp 1 - u.ofLp 1 * n.ofLp 0
  have hd : det ^ 2 = 1 := by
    dsimp [det]
    linear_combination (n.ofLp 0 * n.ofLp 0 + n.ofLp 1 * n.ofLp 1) * huu +
      hnn - (u.ofLp 0 * n.ofLp 0 + u.ofLp 1 * n.ofLp 1) * hun
  have hd0 : det ≠ 0 := by
    intro he
    rw [he] at hd
    norm_num at hd
  have r0 : det * r.ofLp 0 = 0 := by
    dsimp [det]
    linear_combination n.ofLp 1 * hur - u.ofLp 1 * hnr
  have r1 : det * r.ofLp 1 = 0 := by
    dsimp [det]
    linear_combination u.ofLp 0 * hnr - n.ofLp 0 * hur
  apply sub_eq_zero.mp
  change r = 0
  apply WithLp.ofLp_injective
  funext j
  fin_cases j
  · exact (mul_eq_zero.mp r0).resolve_left hd0
  · exact (mul_eq_zero.mp r1).resolve_left hd0

/-- For a Phase 2 edge `e`, the foot parameter of `z` on its line is the along-coordinate of `z` divided by the edge length. -/
private theorem alignParam_edge {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) :
    alignParam (p e.a) (p e.b) z = e.along z / e.length := by
  have hd : p e.b - p e.a = e.length • e.u := by rw [e.stop, add_sub_cancel_left]
  unfold alignParam Phase2Edge.along
  rw [hd, real_inner_smul_left, norm_smul, Real.norm_of_nonneg e.length_pos.le, e.unit_u, mul_one]
  field_simp

/-- For a Phase 2 edge `e`, the foot of the perpendicular from `z` onto its line is `z` minus its height times the edge normal. -/
private theorem alignFoot_edge {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) :
    alignFoot (p e.a) (p e.b) z = z - e.height z • e.n := by
  have hd : p e.b - p e.a = e.length • e.u := by rw [e.stop, add_sub_cancel_left]
  rw [alignFoot, alignParam_edge, hd, smul_smul, div_mul_cancel₀ _ e.length_pos.ne']
  have he := alignDecompose e.unit_u e.unit_n e.orthogonal (z - p e.a)
  change z - p e.a = e.along z • e.u + e.height z • e.n at he
  calc
    p e.a + e.along z • e.u = p e.a + (z - p e.a) - e.height z • e.n := by
      rw [he]
      abel
    _ = z - e.height z • e.n := by abel

/-- For a non-corner scout `i` on its side edge, with the scout raised to its scout height above the edge, and any corner point `c` strictly below that edge (negative height), the alignment target is the scout arc point `D.arcPoint i`. -/
private theorem alignTarget_edge {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (i : Fin k) (hi : i ∉ D.corners) (c : P)
    (hc : (D.sideEdge i).height c < 0) :
    alignTarget D.cornerPoints (p (D.sideEdge i).a) (p (D.sideEdge i).b)
      (p i + D.scoutHeight i • (D.sideEdge i).n) c = D.arcPoint i := by
  let e := D.sideEdge i
  have hz := (D.side i hi).1
  change e.height (p i) = 0 at hz
  have hd : p e.b - p e.a = e.length • e.u := by rw [e.stop, add_sub_cancel_left]
  have ha : e.along (p i + D.scoutHeight i • e.n) = e.along (p i) := by
    unfold Phase2Edge.along
    rw [show p i + D.scoutHeight i • e.n - p e.a = (p i - p e.a) + D.scoutHeight i • e.n by abel]
    simp [inner_add_right, real_inner_smul_right, e.orthogonal]
  have hh : e.height (p i + D.scoutHeight i • e.n) = D.scoutHeight i := by
    change inner ℝ e.n (p i - p e.a) = 0 at hz
    unfold Phase2Edge.height
    rw [show p i + D.scoutHeight i • e.n - p e.a = (p i - p e.a) + D.scoutHeight i • e.n by abel]
    simp [inner_add_right, real_inner_smul_right, hz, e.unit_n]
  change alignTarget D.cornerPoints (p e.a) (p e.b) (p i + D.scoutHeight i • e.n) c = _
  have hc' : 0 < -e.height c := neg_pos.mpr hc
  have ho : alignFoot (p e.a) (p e.b) c - c = (-e.height c) • e.n := by
    rw [alignFoot_edge, neg_smul]
    abel
  unfold alignTarget Phase2Layout.arcPoint Phase2Layout.coeff
  change _ = p i + (_ * e.along (p i) * (e.length - e.along (p i))) • e.n
  rw [ho, alignFoot_edge e (p i + D.scoutHeight i • e.n)]
  simp only [alignParam_edge, ha, hh, add_sub_cancel_right,
    hd, norm_smul, Real.norm_of_nonneg e.length_pos.le, Real.norm_of_nonneg hc'.le,
    e.unit_u, e.unit_n, mul_one, smul_smul]
  rw [div_mul_cancel₀ _ hc'.ne']
  congr 2
  field_simp [e.length_pos.ne', D.diameter_pos.ne']

/-- For every scout index `i` of a Phase 2 layout, some corner point lies strictly below its side edge (negative height). -/
private theorem alignCorner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    ∃ c ∈ D.cornerPoints, (D.sideEdge i).height c < 0 := by
  let e := D.edgeAt i
  obtain ⟨f, g, hfg, _, _⟩ := D.incident (D.edges e).a (D.ends e).1
  have pick {s : Fin D.m} (hs : s ≠ e) : ∃ c ∈ D.cornerPoints, (D.sideEdge i).height c < 0 := by
    rcases D.unique_edge s e hs with ha | hb
    · exact ⟨_, ⟨_, (D.ends s).1, rfl⟩, ha⟩
    · exact ⟨_, ⟨_, (D.ends s).2, rfl⟩, hb⟩
  by_cases hf : f = e
  · exact pick (fun hg => hfg (hf.trans hg.symm))
  · exact pick hf

/-- If two sets of two points `{a, b}` and `{x, y}` are equal and `a ≠ b`, then `(a, b)` equals `(x, y)` or `(y, x)`. -/
private theorem alignEnds {a b x y : P} (h : ({a, b} : Set P) = {x, y}) (hne : a ≠ b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a = x ∨ a = y := by
    have hm : a ∈ ({a, b} : Set P) := by simp
    rw [h] at hm
    simpa using hm
  have hb : b = x ∨ b = y := by
    have hm : b ∈ ({a, b} : Set P) := by simp
    rw [h] at hm
    simpa using hm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · contradiction
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · contradiction

/-- The position and light for a robot at `z` relative to the line through `a` and `b` and the corner set `C`. If some `c ∈ C` has `alignFoot a b c ≠ c`, i.e. some corner of `C` lies off the line through `a` and `b`, it returns `(alignTarget C a b z c, 2)` for such a corner `c` chosen from the existence proof. Otherwise, when every corner of `C` lies on the line through `a` and `b` (including when `C` is empty), it returns `(z, 2)`, leaving the position unchanged. -/
noncomputable def alignAt (C : Set P) (a b z : P) : P × Fin 4 := by
  classical
  exact if hc : ∃ c ∈ C, alignFoot a b c ≠ c then
    (alignTarget C a b z hc.choose, 2)
  else (z, 2)

/-- The Phase 2 round 2 rule for a view `v`, given a decoder `decode`. It decodes `v` as a pair `(C, E)`. If `v.ownLight = some 2` and `E` is a two-point set `{a, b}` with `a ≠ b`, it returns `alignAt C a b v.own`, computed from the decoded corner set `C` and the two decoded endpoints `a` and `b` at the robot position `v.own`. If `v.ownLight = some 2` but `E` is not such a pair, it returns `(v.own, 2)`. In all other cases it returns `(v.own, v.ownLight.getD 0)`, keeping the position and the current light (defaulting to `0` when there is no light). -/
noncomputable def alignRule (decode : CView 4 → Set P × Set P) (v : CView 4) :
    P × Fin 4 := by
  classical
  let (C, E) := decode v
  exact if v.ownLight = some 2 then
    if hE : ∃ a b : P, a ≠ b ∧ E = {a, b} then
      alignAt C hE.choose hE.choose_spec.choose v.own
    else (v.own, 2)
  else (v.own, v.ownLight.getD 0)

/-- Evaluation of `alignRule`: if a view has own light `2`, decodes to corner set `C` and edge `{a, b}` with `a ≠ b`, some corner of `C` is off the line, and every such corner gives the alignment target `out`, then the rule outputs position `out` with light `2`. -/
private theorem alignRule_eval (decode : CView 4 → Set P × Set P) (v : CView 4)
    (C : Set P) (a b out : P) (hl : v.ownLight = some 2)
    (hd : decode v = (C, {a, b})) (ha : a ≠ b)
    (hc : ∃ c ∈ C, alignFoot a b c ≠ c)
    (ht : ∀ c ∈ C, alignFoot a b c ≠ c → alignTarget C a b v.own c = out) :
    alignRule decode v = (out, 2) := by
  classical
  simp only [alignRule, hd, hl, ite_eq_left]
  split
  next he =>
    obtain ⟨hn, hs⟩ := he.choose_spec.choose_spec
    rcases alignEnds hs.symm hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy, hx, alignAt, dite_eq_left hc]
      exact Prod.ext (ht _ hc.choose_spec.1 hc.choose_spec.2) rfl
    · have hc' : ∃ c ∈ C, alignFoot b a c ≠ c := by simpa only [alignFoot_swap ha] using hc
      rw [hy, hx, alignAt, dite_eq_left hc']
      rw [alignTarget_swap ha, ht _ hc'.choose_spec.1]
      simpa only [alignFoot_swap ha] using hc'.choose_spec.2
  next he => exact False.elim (he ⟨a, b, ha, rfl⟩)

/-- Round 2 of Phase 2 from any correct scout decoder. -/
theorem phase2_align_of_decode (decode : CView 4 → Set P × Set P) (h : Phase2Decodes decode) :
    ∃ rule, Phase2Realizes 2 rule := by
  classical
  refine ⟨alignRule decode, ?_⟩
  intro k p D F i
  by_cases hi : i ∈ D.corners
  · simp [alignRule, viewOf, Phase2Layout.state, hi, F.toGlobal_toLocal]
  by_cases hs : D.scout i
  · let e := D.sideEdge i
    let a := p e.a
    let b := p e.b
    have hab : a ≠ b := by
      intro he
      have he' : b - a = e.length • e.u := by
        change p e.b - p e.a = _
        rw [e.stop, add_sub_cancel_left]
      rw [he, sub_self, eq_comm, smul_eq_zero] at he'
      rcases he' with hzero | hzero
      · exact e.length_pos.ne' hzero
      · have hn := e.unit_u
        rw [hzero, norm_zero] at hn
        norm_num at hn
    have hinj : Function.Injective F.toLocal := (show Function.LeftInverse F.toGlobal F.toLocal from F.toGlobal_toLocal).injective
    let v := viewOf F (D.state 2) i
    have hv : v.own = F.toLocal (p i + D.scoutHeight i • e.n) := by
      simp [v, viewOf, Phase2Layout.state, hi, hs, e]
    have hl : v.ownLight = some 2 := by
      simp [v, viewOf, Phase2Layout.state, hi, hs]
    have hd : decode v = (F.toLocal '' D.cornerPoints, {F.toLocal a, F.toLocal b}) := h D F i hs
    have hheight (c : P) (hc : alignFoot (F.toLocal a) (F.toLocal b) (F.toLocal c) ≠ F.toLocal c) :
        e.height c ≠ 0 := by
      intro hz
      rw [alignFoot_frame, show alignFoot a b c = c by
        change alignFoot (p e.a) (p e.b) c = c
        rw [alignFoot_edge, hz, zero_smul, sub_zero]] at hc
      exact hc rfl
    have hcorner : ∃ c ∈ F.toLocal '' D.cornerPoints,
        alignFoot (F.toLocal a) (F.toLocal b) c ≠ c := by
      obtain ⟨c, hmem, hneg⟩ := alignCorner D i
      refine ⟨F.toLocal c, ⟨c, hmem, rfl⟩, ?_⟩
      rw [alignFoot_frame]
      intro he
      have hf : alignFoot (p e.a) (p e.b) c = c := hinj he
      rw [alignFoot_edge, sub_eq_self, smul_eq_zero] at hf
      rcases hf with hz | hz
      · exact hneg.ne hz
      · have hn := e.unit_n
        rw [hz, norm_zero] at hn
        norm_num at hn
    have ht : ∀ c ∈ F.toLocal '' D.cornerPoints,
        alignFoot (F.toLocal a) (F.toLocal b) c ≠ c →
        alignTarget (F.toLocal '' D.cornerPoints) (F.toLocal a) (F.toLocal b) v.own c =
          F.toLocal (D.arcPoint i) := by
      rintro c ⟨z, ⟨j, hj, rfl⟩, rfl⟩ hc
      rw [hv, alignTarget_frame]
      exact congrArg F.toLocal (alignTarget_edge D i hi _ (lt_of_le_of_ne
        (e.supports j) (hheight _ hc)))
    have hr := alignRule_eval decode v _ _ _ _ hl hd (fun h => hab (hinj h)) hcorner ht
    change (F.toGlobal (alignRule decode v).1, (alignRule decode v).2) = _
    simp [hr, F.toGlobal_toLocal, Phase2Layout.state, hi, hs]
  · simp [alignRule, viewOf, Phase2Layout.state, hi, hs, F.toGlobal_toLocal]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
