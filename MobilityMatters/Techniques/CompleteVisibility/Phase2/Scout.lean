module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-!
# Phase 2 of complete visibility: send the edge scouts in round 1

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_scout` | PROVED (parabolic construction) |

Proof (hub task #1960). The rule `scRule` reads only the opaque coloured view in the robot's
frame. A corner (own colour `0`) stays with colour `0`. A side robot finds its side line as the
supporting line through itself and a seen robot (`scNb`); it is a scout iff such a neighbour has
colour `0` (`sc_scout_iff`). A robot on an open edge sees every robot off its side line
(`sc_sees_off`: a robot strictly between would have positive barycentric coordinates in the
triangle of the edge's endpoints and the far robot, hence lie in the interior of the hull). The
height is computed in the frame (`scH`): the along-side coordinate from the neighbour direction
(up to sign), the depth by Pythagoras, so every term scales by the frame's scale
(`sc_X`, `sc_Y`, `sc_E`, `sc_H`), with translation, rotation and reflection cancelling. The
target is the unique point at that distance, normal to the side and on the outer side of every
seen robot (`sc_good_target`, `sc_good_unique`); the rule takes it by choice. Other robots stay
with colour `1`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
open MobilityMatters.Plane

/-- The linear part of a frame's map from global to local coordinates: rotation/reflection `R` followed by scaling by `scale`. -/
noncomputable def scLoc (F : Frame) : P →ₗ[ℝ] P where
  toFun u := WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp u))
  map_add' u w := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]

/-- `scLoc F` multiplies inner products by `F.scale ^ 2` (the rotation matrix is orthogonal). -/
theorem sc_inner (F : Frame) (x y : P) :
    inner ℝ (scLoc F x) (scLoc F y) = F.scale ^ 2 * inner ℝ x y := by
  simp only [scLoc, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, F.orthogonal,
    Matrix.vecMul_one]
  ring

/-- `scLoc F` multiplies norms by `F.scale`. -/
theorem sc_norm (F : Frame) (x : P) : ‖scLoc F x‖ = F.scale * ‖x‖ := by
  have h := sc_inner F x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hs := F.scale_pos
  have : ‖scLoc F x‖ = |F.scale * ‖x‖| := by
    rw [← Real.sqrt_sq (norm_nonneg (scLoc F x)), h, ← mul_pow, Real.sqrt_sq_eq_abs]
  rw [this, abs_of_nonneg (by positivity)]

/-- Any vector `w` equals its components along an orthonormal pair `u`, `n` in the plane: `w = ⟪u,w⟫ u + ⟪n,w⟫ n`. -/
theorem sc_decomp {u n : P} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : inner ℝ u n = 0) (w : P) :
    w = inner ℝ u w • u + inner ℝ n w • n := by
  have ho : Orthonormal ℝ ![u, n] := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hu, hn, h, real_inner_comm u n]
  let b := OrthonormalBasis.mk ho (by
    have hli := ho.linearIndependent
    have := hli.span_eq_top_of_card_eq_finrank' (by simp)
    rw [this])
  have := b.sum_repr' w
  simpa [Fin.sum_univ_two, b] using this.symm

/-- Pythagoras for an orthonormal pair `u`, `n`: `‖w‖² = ⟪u,w⟫² + ⟪n,w⟫²`. -/
theorem sc_normsq {u n : P} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : inner ℝ u n = 0) (w : P) :
    ‖w‖ ^ 2 = inner ℝ u w ^ 2 + inner ℝ n w ^ 2 := by
  have e := sc_decomp hu hn h w
  have hnu : inner ℝ n u = (0:ℝ) := by rw [real_inner_comm]; exact h
  generalize inner ℝ u w = a at e
  generalize inner ℝ n w = b at e
  rw [← real_inner_self_eq_norm_sq, e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h, hnu]
  rw [norm_smul, norm_smul, hu, hn, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
    sq_abs, sq_abs]
  ring

/-- The frame's `toLocal` turns a difference of global points into `scLoc F` of the difference (translation cancels). -/
theorem sc_toLocal_sub (F : Frame) (x y : P) :
    F.toLocal x - F.toLocal y = scLoc F (x - y) := by
  have h : F.toLocal x = F.toLocal y + scLoc F (x - y) := by
    apply WithLp.ofLp_injective
    simp only [Frame.toLocal, scLoc, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_sub, smul_sub]
    abel
  rw [h]
  abel

/-- `Frame.toLocal` is injective, since `toGlobal` is its left inverse. -/
theorem sc_toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- `scLoc F` is surjective: every local vector is the image of some global vector. -/
theorem sc_scLoc_surj (F : Frame) (m : P) : ∃ w, scLoc F w = m := by
  refine ⟨F.toGlobal (F.toLocal 0 + m), ?_⟩
  have := sc_toLocal_sub F (F.toGlobal (F.toLocal 0 + m)) 0
  rw [sub_zero, F.toLocal_toGlobal, add_sub_cancel_left] at this
  exact this.symm

open MobilityMatters.Assemble.Plane in
/-- A local point `z` lies in a robot's seen set iff it is the local image of the robot itself or of a robot it sees (opaque visibility) in the given coloured configuration. -/
theorem sc_mem_seen {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k) (z : P) :
    z ∈ (viewOf F x i).seen ↔
      ∃ j, (j = i ∨ SeesOpaque (fun j => (x j).1) i j) ∧ F.toLocal (x j).1 = z := by
  classical
  simp [viewOf, Common.Multiplicity.observe, sightPositions, sightRobots, visibleRobots,
    Visibility.Sees, SeesUnlimited]
  constructor
  · rintro (h | ⟨j, ⟨hj, -⟩, h⟩)
    · first | exact Or.inl h | exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩
  · rintro (h | ⟨j, hj, h⟩)
    · first | exact Or.inl h | exact Or.inl h.symm
    · by_cases hji : j = i
      · subst hji; first | exact Or.inl h | exact Or.inl h.symm
      · exact Or.inr ⟨j, ⟨hj, hji⟩, h⟩

open MobilityMatters.Assemble.Plane in
/-- Membership in the unlimited-visibility sight set under `SeesOpaque`: `j` is another robot that `i` sees. -/
theorem sc_mem_sightRobots {k : ℕ} (p : Fin k → P) (i j : Fin k) :
    j ∈ sightRobots Visibility.unlimited
      (fun c i j => SeesOpaque c i j) p i ↔
      j ≠ i ∧ SeesOpaque p i j := by
  classical
  unfold sightRobots visibleRobots
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, hne, -⟩, hs⟩
    exact ⟨hne, hs⟩
  · rintro ⟨hne, hs⟩
    exact ⟨⟨Finset.mem_univ _, hne, trivial⟩, hs⟩

open MobilityMatters.Assemble.Plane in
/-- Membership in the others' lights of a view: the robot's own local position and colour, or those of another robot it sees opaquely. -/
theorem sc_mem_others {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k)
    (w : P × Fin c) :
    w ∈ (viewOf F x i).othersLights ↔
      w = (F.toLocal (x i).1, (x i).2) ∨
        ∃ j, j ≠ i ∧ SeesOpaque (fun l => (x l).1) i j ∧
          (F.toLocal (x j).1, (x j).2) = w := by
  classical
  simp only [viewOf]
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons]
  unfold sightColoredRobots
  rw [Multiset.mem_map]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · obtain ⟨hne, hs⟩ := (sc_mem_sightRobots (fun l => (x l).1) i j).1 hj
      exact Or.inr ⟨j, hne, hs, h⟩
  · rintro (h | ⟨j, hne, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, (sc_mem_sightRobots (fun l => (x l).1) i j).2 ⟨hne, hs⟩, h⟩

/-! ## Edge coordinates -/


/-- Inner product of the edge direction `u` with `z - w` is the difference of along-side coordinates. -/
theorem sc_inner_u {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z w : P) :
    inner ℝ e.u (z - w) = e.along z - e.along w := by
  simp only [Phase2Edge.along]
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

/-- Inner product of the edge normal `n` with `z - w` is the difference of heights. -/
theorem sc_inner_n {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z w : P) :
    inner ℝ e.n (z - w) = e.height z - e.height w := by
  simp only [Phase2Edge.height]
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

/-- Decomposition of `z - w` in the edge frame: along-difference times `u` plus height-difference times `n`. -/
theorem sc_rel {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z w : P) :
    z - w = (e.along z - e.along w) • e.u + (e.height z - e.height w) • e.n := by
  rw [← sc_inner_u, ← sc_inner_n]
  exact sc_decomp e.unit_u e.unit_n e.orthogonal _

/-- The edge normal and direction are orthogonal, in the order `⟪n,u⟫ = 0`. -/
theorem sc_nu {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : inner ℝ e.n e.u = 0 := by
  rw [real_inner_comm]; exact e.orthogonal

/-- The edge's start robot has along-coordinate `0` and height `0`. -/
theorem sc_edge_a {k : ℕ} {p : Fin k → P}
    (e : Phase2Edge p) : e.along (p e.a) = 0 ∧ e.height (p e.a) = 0 := by
  simp [Phase2Edge.along, Phase2Edge.height]

/-- The edge's end robot has along-coordinate `length` and height `0`. -/
theorem sc_edge_b {k : ℕ} {p : Fin k → P}
    (e : Phase2Edge p) : e.along (p e.b) = e.length ∧ e.height (p e.b) = 0 := by
  simp only [Phase2Edge.along, Phase2Edge.height, e.stop, add_sub_cancel_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u, sc_nu]
  constructor <;> ring


/-! ## The view in round 1 -/


/-- Seen set in round 1: the robot itself or any robot it sees opaquely, in local coordinates. -/
theorem sc_seen1 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) (z : P) :
    z ∈ (viewOf F (D.state 1) i).seen ↔
      ∃ j, (j = i ∨ SeesOpaque p i j) ∧ F.toLocal (p j) = z :=
  sc_mem_seen F (D.state 1) i z

/-- Others' lights in round 1: corners carry colour `0`, all other robots colour `1`; the robot's own entry or those of robots it sees. -/
theorem sc_others1 {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) (i : Fin k) (w : P × Fin 4) :
    w ∈ (viewOf F (D.state 1) i).othersLights ↔
      w = (F.toLocal (p i), if i ∈ D.corners then 0 else 1) ∨
        ∃ j, j ≠ i ∧ SeesOpaque p i j ∧
          (F.toLocal (p j), if j ∈ D.corners then (0 : Fin 4) else 1) = w :=
  sc_mem_others F (D.state 1) i w

/-- The own position in a round-1 view is the local image of the robot's position (by definition). -/
theorem sc_own1 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) :
    (viewOf F (D.state 1) i).own = F.toLocal (p i) := rfl

/-- Positions of a phase-2 layout are pairwise distinct. -/
theorem sc_inj {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) : Function.Injective p := D.boundary.1.1.1

/-- A non-corner robot lies on its side edge's line, strictly between the edge's endpoints. -/
theorem sc_side {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) :
    (D.sideEdge i).height (p i) = 0 ∧ 0 < (D.sideEdge i).along (p i) ∧
      (D.sideEdge i).along (p i) < (D.sideEdge i).length := D.side i hi

/-- A point on the side line, relative to the side robot. -/
theorem sc_on_line {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) {i : Fin k} (hi : i ∉ D.corners) (z : P)
    (hz : (D.sideEdge i).height z = 0) :
    z - p i = ((D.sideEdge i).along z - (D.sideEdge i).along (p i)) • (D.sideEdge i).u := by
  rw [sc_rel (D.sideEdge i) z (p i), hz, (sc_side D hi).1, sub_zero, zero_smul, add_zero]

/-- **A side robot sees every robot off its side line.** -/
theorem sc_sees_off {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) {i : Fin k} (hi : i ∉ D.corners) (j : Fin k)
    (hj : (D.sideEdge i).height (p j) < 0) : SeesOpaque p i j := by
  intro m _ _ hm
  apply D.boundary.2 m
  set e := D.sideEdge i with he
  obtain ⟨h0, hα0, hαL⟩ := sc_side D hi
  rw [← he] at h0 hα0 hαL
  set α := e.along (p i) with hα
  set L := e.length with hLdef
  have hL : 0 < L := e.length_pos
  have hpi : p i = p e.a + α • e.u := by
    have := sc_on_line D hi (p e.a) (sc_edge_a e).2
    rw [← he, (sc_edge_a e).1, zero_sub, neg_smul] at this
    calc p i = p e.a - (p e.a - p i) := by abel
      _ = p e.a + α • e.u := by rw [this, sub_neg_eq_add]
  have hpb : p e.b = p e.a + L • e.u := e.stop
  obtain ⟨a, b, ha, hb, hab, hm'⟩ := hm
  have hne : p e.a ≠ p e.b := by
    intro h
    have := (sc_edge_b e).1
    rw [← h, (sc_edge_a e).1] at this
    linarith
  have hind : AffineIndependent ℝ ![p e.a, p e.b, p j] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have hmem := hcol.mem_affineSpan_of_mem_of_ne (p₃ := p j) (by simp) (by simp) (by simp) hne
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
    have : e.height (p j) = 0 := by
      rw [← hr, AffineMap.lineMap_apply, hpb]
      simp only [Phase2Edge.height, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
        add_sub_cancel_right, real_inner_smul_right, sc_nu]
      ring
    linarith
  have htop : affineSpan ℝ (Set.range ![p e.a, p e.b, p j]) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let B : AffineBasis (Fin 3) ℝ P := ⟨_, hind, htop⟩
  set c := a * (α / L) with hcdef
  let wt : Fin 3 → ℝ := ![a - c, c, b]
  have hsum : ∑ t, wt t = 1 := by
    rw [Fin.sum_univ_three]
    show a - c + c + b = 1
    linarith
  have hcL : c * L = a * α := by rw [hcdef]; field_simp
  have hcomb : Finset.univ.affineCombination ℝ B wt = p m := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three]
    show (a - c) • p e.a + c • p e.b + b • p j = p m
    rw [← hm', hpi, hpb]
    linear_combination (norm := module) hcL • e.u
  have hw0 : 0 < a - c := by
    have : c < a := by
      rw [hcdef]
      have : α / L < 1 := (div_lt_one hL).2 hαL
      nlinarith
    linarith
  have hw1 : 0 < c := by rw [hcdef]; positivity
  have hrange : Set.range B ⊆ Set.range p := by
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · exact ⟨e.a, rfl⟩
    · exact ⟨e.b, rfl⟩
    · exact ⟨j, rfl⟩
  refine interior_mono (convexHull_mono hrange) ?_
  rw [B.interior_convexHull]
  intro t
  rw [← hcomb, B.coord_apply_combination_of_mem (Finset.mem_univ t) hsum]
  fin_cases t
  · exact hw0
  · exact hw1
  · exact hb


/-! ## The neighbour test -/

/-- `a` is a seen robot on a supporting line through the robot: a neighbour on its side. -/
def scNb (v : CView 4) (a : P) : Prop :=
  a ∈ v.seen ∧ a ≠ v.own ∧ ∃ m : P, m ≠ 0 ∧ inner ℝ m (a - v.own) = 0 ∧
    ∀ q ∈ v.seen, inner ℝ m (q - v.own) ≤ 0

/-- The squared frame scale is positive. -/
theorem sc_s2 (F : Frame) : 0 < F.scale ^ 2 := by have := F.scale_pos; positivity

/-- For a side robot, every robot `near` it on its side is a neighbour (`scNb`) in its round-1 view. -/
theorem sc_nb_of_near {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    {j : Fin k} (h : D.near i j) : scNb (viewOf F (D.state 1) i) (F.toLocal (p j)) := by
  obtain ⟨hij, hj0, hs⟩ := h
  have h0 := (sc_side D hi).1
  refine ⟨(sc_seen1 D F i _).2 ⟨j, Or.inr hs, rfl⟩, ?_, scLoc F (D.sideEdge i).n,
    ?_, ?_, ?_⟩
  · intro h
    exact hij ((sc_inj D) (sc_toLocal_injective F h)).symm
  · intro h
    have := sc_norm F (D.sideEdge i).n
    rw [h, norm_zero, (D.sideEdge i).unit_n] at this
    linarith [F.scale_pos]
  · rw [sc_own1, sc_toLocal_sub, sc_inner, sc_inner_n, hj0, h0, sub_self, mul_zero]
  · intro q hq
    obtain ⟨l, -, rfl⟩ := (sc_seen1 D F i q).1 hq
    rw [sc_own1, sc_toLocal_sub, sc_inner, sc_inner_n, h0, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sc_s2 F).le ((D.sideEdge i).supports l)

/-- Conversely, every neighbour in a side robot's round-1 view is the local image of a `near` robot on its side. -/
theorem sc_near_of_nb {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    {a : P} (h : scNb (viewOf F (D.state 1) i) a) : ∃ j, F.toLocal (p j) = a ∧ D.near i j := by
  obtain ⟨ha, hao, m, hm0, hma, hq⟩ := h
  obtain ⟨j, hj, rfl⟩ := (sc_seen1 D F i a).1 ha
  have hji : j ≠ i := by rintro rfl; exact hao rfl
  obtain ⟨m', rfl⟩ := sc_scLoc_surj F m
  have hm'0 : m' ≠ 0 := by rintro rfl; exact hm0 (map_zero _)
  have hs2 := sc_s2 F
  have hall : ∀ l, inner ℝ m' (p l - p i) ≤ 0 := by
    intro l
    obtain ⟨l', hl', μ, hμ, hrel⟩ := exists_seen_ray p (sc_inj D) i l
    have := hq (F.toLocal (p l')) ((sc_seen1 D F i _).2 ⟨l', hl', rfl⟩)
    rw [sc_own1, sc_toLocal_sub, sc_inner] at this
    have h' : inner ℝ m' (p l' - p i) ≤ 0 := by
      by_contra hc
      have := mul_pos hs2 (lt_of_not_ge hc)
      linarith
    rw [hrel, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h'
  have hmj : inner ℝ m' (p j - p i) = 0 := by
    rw [sc_own1, sc_toLocal_sub, sc_inner] at hma
    exact (mul_eq_zero.1 hma).resolve_left hs2.ne'
  set e := D.sideEdge i with he
  obtain ⟨h0, hα0, hαL⟩ := sc_side D hi
  rw [← he] at h0 hα0 hαL
  have hA := sc_on_line D hi (p e.a) (sc_edge_a e).2
  have hB := sc_on_line D hi (p e.b) (sc_edge_b e).2
  rw [← he, (sc_edge_a e).1] at hA
  rw [← he, (sc_edge_b e).1] at hB
  have h1 := hall e.a
  have h2 := hall e.b
  rw [hA, real_inner_smul_right] at h1
  rw [hB, real_inner_smul_right] at h2
  have hmu : inner ℝ m' e.u = 0 := by
    rcases lt_trichotomy (inner ℝ m' e.u) 0 with hc | hc | hc
    · have := mul_pos_of_neg_of_neg (by linarith : 0 - e.along (p i) < 0) hc
      linarith
    · exact hc
    · have := mul_pos (by linarith : 0 < e.length - e.along (p i)) hc
      linarith
  have hdec := sc_decomp e.unit_u e.unit_n e.orthogonal m'
  rw [real_inner_comm, hmu, zero_smul, zero_add] at hdec
  have hc0 : inner ℝ e.n m' ≠ 0 := by
    intro hc; rw [hc, zero_smul] at hdec; exact hm'0 hdec
  rw [hdec, real_inner_smul_left, sc_inner_n, h0, sub_zero] at hmj
  have hj0 : e.height (p j) = 0 := (mul_eq_zero.1 hmj).resolve_left hc0
  exact ⟨j, rfl, Ne.symm hji, hj0, hj.resolve_left hji⟩

/-- The view shows a corner (colour `0`) as a neighbour on the side line. -/
def scScoutView (v : CView 4) : Prop := ∃ a, (a, (0 : Fin 4)) ∈ v.othersLights ∧ scNb v a

/-- For a non-corner robot, the view test `scScoutView` holds iff the robot is a scout of the layout. -/
theorem sc_scout_iff {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners) :
    scScoutView (viewOf F (D.state 1) i) ↔ D.scout i := by
  constructor
  · rintro ⟨a, ha, hnb⟩
    rcases (sc_others1 D F i _).1 ha with h | ⟨j, -, -, h⟩
    · exact absurd ((Prod.mk.inj h).1.trans (sc_own1 D F i).symm) hnb.2.1
    · obtain ⟨j', hj', hnear⟩ := sc_near_of_nb D F hi hnb
      have hjc : j ∈ D.corners := by
        by_contra hc
        have := (Prod.mk.inj h).2
        rw [ite_eq_right hc] at this
        exact absurd this (by decide)
      have : j' = j := sc_inj D (sc_toLocal_injective F (hj'.trans (Prod.mk.inj h).1.symm))
      subst this
      exact ⟨hi, j', hjc, hnear⟩
  · rintro ⟨-, j, hjc, hnear⟩
    refine ⟨F.toLocal (p j),
      (sc_others1 D F i _).2 (Or.inr ⟨j, Ne.symm hnear.1, hnear.2.2, ?_⟩),
      sc_nb_of_near D F hi hnear⟩
    rw [ite_eq_left hjc]

/-! ## The height, read in the frame -/

/-- Infimum of distances from the robot to its neighbours in the view. -/
noncomputable def scDmin (v : CView 4) : ℝ := sInf {d | ∃ a, scNb v a ∧ d = ‖a - v.own‖}

/-- The chosen neighbour direction in the view (neighbour picked by choice, minus own position). -/
noncomputable def scDir (v : CView 4) : P := Classical.epsilon (fun a => scNb v a) - v.own

/-- Along-side coordinate of `q` read in the view: projection on the neighbour direction (up to sign). -/
noncomputable def scX (v : CView 4) (q : P) : ℝ :=
  inner ℝ (scDir v) (q - v.own) / ‖scDir v‖

/-- Depth of `q` read in the view by Pythagoras from its distance and `scX`. -/
noncomputable def scY (v : CView 4) (q : P) : ℝ := Real.sqrt (‖q - v.own‖ ^ 2 - scX v q ^ 2)

open Classical in
/-- Sum over colour-1 neighbours `w` in the view of `|scX q - scX w| + |scX w|`. -/
noncomputable def scExtra (v : CView 4) (q : P) : ℝ :=
  ∑ w ∈ v.othersLights.filter (fun w => w.2 = 1 ∧ scNb v w.1),
    (|scX v q - scX v w.1| + |scX v w.1|)

/-- Scout height computed in the view: minimal neighbour distance times the infimum of `y / (2 (y + |x| + extra))` over seen robots at positive depth. -/
noncomputable def scH (v : CView 4) : ℝ :=
  scDmin v * sInf {r | ∃ q ∈ v.seen, 0 < scY v q ∧
    r = scY v q / (2 * (scY v q + |scX v q| + scExtra v q))}

/-- Global along-side coordinate of `j` relative to `i` in `i`'s side edge. -/
noncomputable def scXg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j : Fin k) : ℝ :=
  (D.sideEdge i).along (p j) - (D.sideEdge i).along (p i)

/-- Global depth of `j` below `i`'s side edge, i.e. minus its height. -/
noncomputable def scYg {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i j : Fin k) : ℝ := -(D.sideEdge i).height (p j)

open Classical in
/-- Global counterpart of `scExtra`: sum over non-corner near robots `l` of `|X_j - X_l| + |X_l|`. -/
noncomputable def scEg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j : Fin k) : ℝ :=
  ∑ l : Fin k,
    if D.near i l ∧ l ∉ D.corners then |scXg D i j - scXg D i l| + |scXg D i l| else 0

/-- `D.scoutHeight i` unfolds to the global formula with `scXg`, `scYg`, `scEg` (definitional). -/
theorem sc_scoutHeight {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    D.scoutHeight i = sInf {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} *
      sInf {r : ℝ | ∃ j, 0 < scYg D i j ∧
        r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))} := rfl

/-- `scEg` is nonnegative. -/
theorem sc_Eg_nonneg {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i j : Fin k) : 0 ≤ scEg D i j := by
  unfold scEg
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs <;> positivity

/-- The scout height is nonnegative. -/
theorem sc_scoutHeight_nonneg {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) : 0 ≤ D.scoutHeight i := by
  rw [sc_scoutHeight]
  refine mul_nonneg (Real.sInf_nonneg ?_) (Real.sInf_nonneg ?_)
  · rintro _ ⟨j, -, rfl⟩; exact dist_nonneg
  · rintro _ ⟨j, hj, rfl⟩
    have := sc_Eg_nonneg D i j
    positivity

/-- In a scout's view, the chosen neighbour direction is `σ • s • u` for a sign `σ`. -/
theorem sc_X {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (hv : scScoutView (viewOf F (D.state 1) i)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ l, scX (viewOf F (D.state 1) i) (F.toLocal (p l)) =
      σ * F.scale * scXg D i l := by
  set v := viewOf F (D.state 1) i with hvdef
  obtain ⟨a, -, hnb⟩ := hv
  have hspec : scNb v (Classical.epsilon (fun a => scNb v a)) := Classical.epsilon_spec ⟨a, hnb⟩
  obtain ⟨j0, hj0, hnear⟩ := sc_near_of_nb D F hi hspec
  set e := D.sideEdge i with he
  have hline := sc_on_line D hi (p j0) hnear.2.1
  set c := e.along (p j0) - e.along (p i) with hcdef
  have hc : c ≠ 0 := by
    intro h0
    rw [← he, h0, zero_smul, sub_eq_zero] at hline
    exact hnear.1 (sc_inj D hline).symm
  have hdir : scDir v = scLoc F (c • e.u) := by
    rw [scDir, ← hj0, sc_own1, sc_toLocal_sub, hline]
  have hs := F.scale_pos
  have hca : 0 < |c| := abs_pos.2 hc
  refine ⟨c / |c|, by rw [abs_div, abs_abs, div_self hca.ne'], fun l => ?_⟩
  rw [scX, hdir, sc_own1, sc_toLocal_sub, sc_inner, sc_norm, norm_smul, e.unit_u,
    real_inner_smul_left, sc_inner_u, Real.norm_eq_abs]
  simp only [scXg]
  rw [← he]
  field_simp

/-- Given the sign relation for `scX`, the view's depth `scY` equals `F.scale * scYg`. -/
theorem sc_Y {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (σ : ℝ) (hσ : |σ| = 1)
    (hX : ∀ l, scX (viewOf F (D.state 1) i) (F.toLocal (p l)) = σ * F.scale * scXg D i l)
    (l : Fin k) : scY (viewOf F (D.state 1) i) (F.toLocal (p l)) = F.scale * scYg D i l := by
  set e := D.sideEdge i with he
  have h0 : e.height (p i) = 0 := (sc_side D hi).1
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hn := sc_normsq e.unit_u e.unit_n e.orthogonal (p l - p i)
  rw [sc_inner_u, sc_inner_n, h0, sub_zero] at hn
  have hyl : 0 ≤ scYg D i l := neg_nonneg.2 ((D.sideEdge i).supports l)
  rw [scY, hX, sc_own1, sc_toLocal_sub, sc_norm]
  have : (F.scale * ‖p l - p i‖) ^ 2 - (σ * F.scale * scXg D i l) ^ 2 =
      (F.scale * scYg D i l) ^ 2 := by
    rw [mul_pow, hn]
    simp only [scXg, scYg]
    rw [← he]
    linear_combination (-(F.scale ^ 2 * (e.along (p l) - e.along (p i)) ^ 2)) * hσ2
  rw [this, Real.sqrt_sq (mul_nonneg F.scale_pos.le hyl)]

/-- Given the sign relation for `scX`, the view's `scExtra` equals `F.scale * scEg`. -/
theorem sc_E {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (σ : ℝ) (hσ : |σ| = 1)
    (hX : ∀ l, scX (viewOf F (D.state 1) i) (F.toLocal (p l)) = σ * F.scale * scXg D i l)
    (j : Fin k) :
    scExtra (viewOf F (D.state 1) i) (F.toLocal (p j)) = F.scale * scEg D i j := by
  classical
  set v := viewOf F (D.state 1) i with hvdef
  have hs := F.scale_pos
  have hfil : v.othersLights.filter (fun w => w.2 = 1 ∧ scNb v w.1) =
      (Finset.univ.filter (fun l => D.near i l ∧ l ∉ D.corners)).image
        (fun l => (F.toLocal (p l), (1 : Fin 4))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hw1, hnb⟩
      rcases (sc_others1 D F i w).1 hw with h | ⟨j, -, -, h⟩
      · exact absurd (by rw [h]; rfl) hnb.2.1
      · obtain ⟨j', hj', hnear⟩ := sc_near_of_nb D F hi hnb
        have hjc : j ∉ D.corners := by
          intro hc
          rw [← h, ite_eq_left hc] at hw1
          simp at hw1
        have : j' = j := sc_inj D (sc_toLocal_injective F (by rw [hj', ← h]))
        subst this
        refine ⟨j', ⟨hnear, hjc⟩, ?_⟩
        rw [← h, ite_eq_right hjc]
    · rintro ⟨l, ⟨hnear, hlc⟩, rfl⟩
      refine ⟨(sc_others1 D F i _).2 (Or.inr ⟨l, Ne.symm hnear.1, hnear.2.2, ?_⟩), rfl,
        sc_nb_of_near D F hi hnear⟩
      rw [ite_eq_right hlc]
  have hinj : ∀ l ∈ Finset.univ.filter (fun l => D.near i l ∧ l ∉ D.corners),
      ∀ l' ∈ Finset.univ.filter (fun l => D.near i l ∧ l ∉ D.corners),
      (F.toLocal (p l), (1 : Fin 4)) = (F.toLocal (p l'), (1 : Fin 4)) → l = l' :=
    fun l _ l' _ h => sc_inj D (sc_toLocal_injective F (Prod.mk.inj h).1)
  rw [scExtra, hfil, Finset.sum_image hinj, Finset.sum_filter, scEg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [hX, hX, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hs]
    ring
  · rw [mul_zero]

/-- The ratio `y / (2 (y + X + E))` is invariant when `y`, `X`, `E` are all scaled by `s > 0`. -/
theorem sc_ratio (s y X E : ℝ) (hs : 0 < s) :
    s * y / (2 * (s * y + s * X + s * E)) = y / (2 * (y + X + E)) := by
  rw [show 2 * (s * y + s * X + s * E) = s * (2 * (y + X + E)) by ring,
    mul_div_mul_left _ _ hs.ne']

open scoped Pointwise in
/-- For a scout, the height `scH` computed in the frame equals `F.scale` times the global scout height. -/
theorem sc_H {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (hv : scScoutView (viewOf F (D.state 1) i)) :
    scH (viewOf F (D.state 1) i) = F.scale * D.scoutHeight i := by
  obtain ⟨σ, hσ, hX⟩ := sc_X D F hi hv
  set v := viewOf F (D.state 1) i with hvdef
  have hs := F.scale_pos
  have hD : {d | ∃ a, scNb v a ∧ d = ‖a - v.own‖} =
      F.scale • {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} := by
    ext d
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨a, hnb, rfl⟩
      obtain ⟨j, rfl, hnear⟩ := sc_near_of_nb D F hi hnb
      refine ⟨dist (p i) (p j), ⟨j, hnear, rfl⟩, ?_⟩
      rw [sc_own1, sc_toLocal_sub, sc_norm, dist_comm, dist_eq_norm, smul_eq_mul]
    · rintro ⟨_, ⟨j, hnear, rfl⟩, rfl⟩
      refine ⟨F.toLocal (p j), sc_nb_of_near D F hi hnear, ?_⟩
      rw [sc_own1, sc_toLocal_sub, sc_norm, dist_comm, dist_eq_norm, smul_eq_mul]
  have hR : {r | ∃ q ∈ v.seen, 0 < scY v q ∧
      r = scY v q / (2 * (scY v q + |scX v q| + scExtra v q))} =
      {r : ℝ | ∃ j, 0 < scYg D i j ∧
        r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))} := by
    ext r
    constructor
    · rintro ⟨q, hq, hy, rfl⟩
      obtain ⟨l, -, rfl⟩ := (sc_seen1 D F i q).1 hq
      rw [sc_Y D F hi σ hσ hX, sc_E D F hi σ hσ hX, hX, abs_mul, abs_mul, hσ,
        abs_of_pos hs, one_mul] at *
      refine ⟨l, pos_of_mul_pos_right hy hs.le, ?_⟩
      exact sc_ratio _ _ _ _ hs
    · rintro ⟨j, hy, rfl⟩
      have hj : SeesOpaque p i j := sc_sees_off D hi j (by simp only [scYg] at hy; linarith)
      refine ⟨F.toLocal (p j), (sc_seen1 D F i _).2 ⟨j, Or.inr hj, rfl⟩, ?_, ?_⟩
      · rw [sc_Y D F hi σ hσ hX]; positivity
      · rw [sc_Y D F hi σ hσ hX, sc_E D F hi σ hσ hX, hX, abs_mul, abs_mul, hσ,
          abs_of_pos hs, one_mul, sc_ratio _ _ _ _ hs]
  rw [scH, scDmin, hD, hR, Real.sInf_smul_of_nonneg hs.le, sc_scoutHeight, smul_eq_mul, mul_assoc]

/-! ## The target -/

/-- `z` is a good target for the view: normal to every neighbour direction, on the outer side of every seen robot, at distance `scH` from the robot. -/
def scGood (v : CView 4) (z : P) : Prop :=
  (∀ a, scNb v a → inner ℝ (z - v.own) (a - v.own) = 0) ∧
  (∀ q ∈ v.seen, inner ℝ (z - v.own) (q - v.own) ≤ 0) ∧ ‖z - v.own‖ = scH v

/-- For a scout, the local image of `p i + scoutHeight • n` is a good target. -/
theorem sc_good_target {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (hv : scScoutView (viewOf F (D.state 1) i)) :
    scGood (viewOf F (D.state 1) i)
      (F.toLocal (p i + D.scoutHeight i • (D.sideEdge i).n)) := by
  have hH := sc_scoutHeight_nonneg D i
  have h0 := (sc_side D hi).1
  have hz : F.toLocal (p i + D.scoutHeight i • (D.sideEdge i).n) -
      (viewOf F (D.state 1) i).own = scLoc F (D.scoutHeight i • (D.sideEdge i).n) := by
    rw [sc_own1, sc_toLocal_sub, add_sub_cancel_left]
  refine ⟨fun a hnb => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨j, rfl, hnear⟩ := sc_near_of_nb D F hi hnb
    rw [hz, sc_own1, sc_toLocal_sub, sc_inner, real_inner_smul_left, sc_inner_n, hnear.2.1, h0]
    ring
  · obtain ⟨l, -, rfl⟩ := (sc_seen1 D F i q).1 hq
    rw [hz, sc_own1, sc_toLocal_sub, sc_inner, real_inner_smul_left, sc_inner_n, h0, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sc_s2 F).le
      (mul_nonpos_of_nonneg_of_nonpos hH ((D.sideEdge i).supports l))
  · rw [hz, sc_norm, norm_smul, (D.sideEdge i).unit_n, Real.norm_eq_abs, abs_of_nonneg hH,
      mul_one, sc_H D F hi hv]

/-- For a scout, the good target is unique: any `z` with `scGood` equals the local image of `p i + scoutHeight • n`. -/
theorem sc_good_unique {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : i ∉ D.corners)
    (hsc : D.scout i) (z : P) (hz : scGood (viewOf F (D.state 1) i) z) :
    z = F.toLocal (p i + D.scoutHeight i • (D.sideEdge i).n) := by
  have hv := (sc_scout_iff D F hi).2 hsc
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hs := F.scale_pos
  have hs2 := sc_s2 F
  set e := D.sideEdge i with he
  have h0 := (sc_side D hi).1
  rw [← he] at h0
  obtain ⟨w, rfl⟩ : ∃ w, F.toLocal w = z := ⟨F.toGlobal z, F.toLocal_toGlobal z⟩
  set d := w - p i with hd
  have hzd : F.toLocal w - (viewOf F (D.state 1) i).own = scLoc F d := by
    rw [sc_own1, sc_toLocal_sub]
  obtain ⟨-, j, -, hnear⟩ := hsc
  -- `d` is normal to the side
  have hdj := hz1 _ (sc_nb_of_near D F hi hnear)
  rw [hzd, sc_own1, sc_toLocal_sub, sc_inner] at hdj
  have hdj' := (mul_eq_zero.1 hdj).resolve_left hs2.ne'
  have hline := sc_on_line D hi (p j) hnear.2.1
  rw [← he] at hline
  have hc : e.along (p j) - e.along (p i) ≠ 0 := by
    intro h0'
    rw [h0', zero_smul, sub_eq_zero] at hline
    exact hnear.1 (sc_inj D hline).symm
  rw [hline, real_inner_smul_right] at hdj'
  have hdu : inner ℝ e.u d = 0 := by
    rw [real_inner_comm]; exact (mul_eq_zero.1 hdj').resolve_left hc
  have hdec := sc_decomp e.unit_u e.unit_n e.orthogonal d
  rw [hdu, zero_smul, zero_add] at hdec
  set t := inner ℝ e.n d with ht
  -- its length
  rw [hzd, sc_norm, sc_H D F hi hv, hdec, norm_smul, e.unit_n, mul_one, Real.norm_eq_abs] at hz3
  have habs : |t| = D.scoutHeight i := mul_left_cancel₀ hs.ne' hz3
  have hw : w = p i + t • e.n := by rw [← hdec, hd]; abel
  by_cases hH : D.scoutHeight i = 0
  · rw [hH, abs_eq_zero] at habs
    rw [hw, habs, hH]
  · -- an off-side robot fixes the sign
    have hne : {r : ℝ | ∃ j, 0 < scYg D i j ∧
        r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))}.Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      apply hH
      rw [sc_scoutHeight, hE, Real.sInf_empty, mul_zero]
    obtain ⟨_, l, hl, -⟩ := hne
    have hlo : e.height (p l) < 0 := neg_pos.1 hl
    have hq := hz2 _ ((sc_seen1 D F i _).2 ⟨l, Or.inr (sc_sees_off D hi l hlo), rfl⟩)
    rw [hzd, sc_own1, sc_toLocal_sub, sc_inner, hdec, real_inner_smul_left, sc_inner_n, h0,
      sub_zero] at hq
    have ht0 : 0 ≤ t := by
      by_contra hneg
      have := mul_pos hs2 (mul_pos_of_neg_of_neg (lt_of_not_ge hneg) hlo)
      linarith
    rw [abs_of_nonneg ht0] at habs
    rw [hw, habs]


/-! ## The rule -/

open Classical in
/-- The round-1 rule: corners stay with colour `0`; a side robot whose view shows a corner
neighbour on its side line moves out by the scout height and takes colour `2`; the others
stay with colour `1`. -/
noncomputable def scRule (v : CView 4) : P × Fin 4 :=
  if v.ownLight = some 0 then (v.own, 0)
  else if scScoutView v then (Classical.epsilon (scGood v), 2)
  else (v.own, 1)

/-- Phase 2 round 1 is realised by a rule: corners keep colour `0`, scouts move out by the scout height and take colour `2`, other side robots keep colour `1`. -/
theorem phase2_scout : ∃ rule, Phase2Realizes 1 rule := by
  refine ⟨scRule, ?_⟩
  intro k p D F i
  show (F.toGlobal (scRule (viewOf F (D.state 1) i)).1, (scRule (viewOf F (D.state 1) i)).2) =
    D.state (1 + 1) i
  have hown : (viewOf F (D.state 1) i).own = F.toLocal (p i) := rfl
  have hlight : (viewOf F (D.state 1) i).ownLight =
      some (if i ∈ D.corners then (0 : Fin 4) else 1) := rfl
  by_cases hc : i ∈ D.corners
  · have h2 : D.state (1 + 1) i = (p i, 0) := by simp [Phase2Layout.state, hc]
    have hl : (viewOf F (D.state 1) i).ownLight = some 0 := by rw [hlight, ite_eq_left hc]
    rw [h2, scRule, ite_eq_left hl, hown, F.toGlobal_toLocal]
  · have hl : ¬ (viewOf F (D.state 1) i).ownLight = some 0 := by
      rw [hlight, ite_eq_right hc]; decide
    by_cases hs : D.scout i
    · have h2 : D.state (1 + 1) i = (p i + D.scoutHeight i • (D.sideEdge i).n, 2) := by
        simp [Phase2Layout.state, hc, hs]
      have hv := (sc_scout_iff D F hc).2 hs
      have hz := Classical.epsilon_spec ⟨_, sc_good_target D F hc hv⟩
      rw [h2, scRule, ite_eq_right hl, ite_eq_left hv, sc_good_unique D F hc hs _ hz,
        F.toGlobal_toLocal]
    · have h2 : D.state (1 + 1) i = (p i, 1) := by simp [Phase2Layout.state, hc, hs]
      have hv : ¬ scScoutView (viewOf F (D.state 1) i) := fun h => hs ((sc_scout_iff D F hc).1 h)
      rw [h2, scRule, ite_eq_right hl, ite_eq_right hv, hown, F.toGlobal_toLocal]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
