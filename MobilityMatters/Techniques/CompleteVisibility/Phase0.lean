module

public import MobilityMatters.Techniques.CompleteVisibility.Clocked
public import MobilityMatters.Techniques.CompleteVisibility.Sight

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): Phase0

Stub. Phase 0 ([Sharma2016Complete] p. 334): from distinct positions (k >= 3) to a non-collinear configuration.

| Source | Lean | Status |
|---|---|---|
| [Sharma2016Complete] p. 334, Phase 0: a collinear start becomes non-collinear in one round | `phase0_exists` | PROVED |

Proof (hub task #1943): one colour, one round (`ph0Algo`). A robot whose view (itself and the
robots in its sight) is collinear and which lies strictly between two robots it sees moves to
`own + J (b - a)` (`J` the local quarter turn, `a`, `b` the two seen robots); every other robot
stays. Frames are similarities (`ph0GlobAff`, `ph0_inner_globLin`), so in global coordinates the
move is non-zero and perpendicular to the line through `a`, `b`. A non-collinear start: every
view is non-collinear (`Sight.collinear_iff_sight`), nobody moves. A collinear start on the line
`p₀ + t • v`: the robots of least and greatest `t` stay, every displacement is perpendicular to
`v` (so the parameters `t`, hence the positions, stay distinct), and a third robot, strictly
between the two ends, sees a robot on each side (`exists_sees_on_segment`) and leaves the line.
The step works for any frames, reflections and scales included, re-chosen every round.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- The inner product of the plane in coordinates. -/
theorem ph0_inner_coord (x y : P) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The linear part of `Frame.toLocal`. -/
noncomputable def ph0LocLin (F : Frame) : P →ₗ[ℝ] P where
  toFun u := WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp u))
  map_add' u w := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]

/-- The linear part of `Frame.toGlobal`. -/
noncomputable def ph0GlobLin (F : Frame) : P →ₗ[ℝ] P where
  toFun u := WithLp.toLp 2 (F.scale⁻¹ • F.R.transpose.mulVec (WithLp.ofLp u))
  map_add' u w := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]

/-- Translating a global point by `u` translates its local image by the linear part `ph0LocLin F u`. -/
theorem ph0_toLocal_add (F : Frame) (x u : P) :
    F.toLocal (x + u) = F.toLocal x + ph0LocLin F u := by
  apply WithLp.ofLp_injective
  simp only [Frame.toLocal, ph0LocLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub, smul_add, smul_sub]
  abel

/-- Translating a local point by `u` translates its global image by the linear part `ph0GlobLin F u`. -/
theorem ph0_toGlobal_add (F : Frame) (x u : P) :
    F.toGlobal (x + u) = F.toGlobal x + ph0GlobLin F u := by
  apply WithLp.ofLp_injective
  simp only [Frame.toGlobal, ph0GlobLin, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
  abel

/-- `Frame.toLocal` as an affine map. -/
noncomputable def ph0LocAff (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := ph0LocLin F
  map_vadd' p u := by
    rw [vadd_eq_add, vadd_eq_add, add_comm u p, ph0_toLocal_add, add_comm]

/-- `Frame.toGlobal` as an affine map. -/
noncomputable def ph0GlobAff (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toGlobal
  linear := ph0GlobLin F
  map_vadd' p u := by
    rw [vadd_eq_add, vadd_eq_add, add_comm u p, ph0_toGlobal_add, add_comm]

/-- The affine map `ph0LocAff F` agrees with `Frame.toLocal` pointwise (true by `rfl`). -/
theorem ph0LocAff_apply (F : Frame) (x : P) : ph0LocAff F x = F.toLocal x := rfl

/-- The affine map `ph0GlobAff F` agrees with `Frame.toGlobal` pointwise (true by `rfl`). -/
theorem ph0GlobAff_apply (F : Frame) (x : P) : ph0GlobAff F x = F.toGlobal x := rfl

/-- The linear part of a frame scales inner products by `scale⁻¹ ^ 2`. -/
theorem ph0_inner_globLin (F : Frame) (u w : P) :
    inner ℝ (ph0GlobLin F u) (ph0GlobLin F w) = F.scale⁻¹ ^ 2 * inner ℝ u w := by
  have hO := Frame.rot_mul_transpose F
  have e00 := congrFun (congrFun hO 0) 0
  have e01 := congrFun (congrFun hO 0) 1
  have e11 := congrFun (congrFun hO 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  rw [ph0_inner_coord, ph0_inner_coord]
  simp only [ph0GlobLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, smul_eq_mul]
  linear_combination F.scale⁻¹ ^ 2 * (u.ofLp 0 * w.ofLp 0 * e00 +
    (u.ofLp 0 * w.ofLp 1 + u.ofLp 1 * w.ofLp 0) * e01 + u.ofLp 1 * w.ofLp 1 * e11)

/-- The linear part of a frame maps a non-zero vector to a non-zero vector: it scales squared norms by `scale⁻¹ ^ 2 ≠ 0` (`ph0_inner_globLin`). -/
theorem ph0_globLin_ne_zero (F : Frame) {u : P} (hu : u ≠ 0) : ph0GlobLin F u ≠ 0 := by
  intro h
  have e := ph0_inner_globLin F u u
  rw [h, inner_zero_left] at e
  have hs : F.scale⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero F.scale_pos.ne')
  have : inner ℝ u u = 0 := by
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact absurd h1 hs
    · exact h1
  exact hu (inner_self_eq_zero.1 this)

/-- The quarter turn of the plane. -/
noncomputable def ph0Perp (u : P) : P := WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0]

/-- The quarter turn of `u` is orthogonal to `u`. -/
theorem ph0_inner_perp (u : P) : inner ℝ (ph0Perp u) u = 0 := by
  rw [ph0_inner_coord]
  simp [ph0Perp]
  ring

/-- The quarter turn of a non-zero vector is non-zero (it has the same squared norm as the vector). -/
theorem ph0_perp_ne_zero {u : P} (hu : u ≠ 0) : ph0Perp u ≠ 0 := by
  intro h
  have e : inner ℝ (ph0Perp u) (ph0Perp u) = inner ℝ u u := by
    rw [ph0_inner_coord, ph0_inner_coord]
    simp [ph0Perp]
    ring
  rw [h, inner_zero_left] at e
  exact hu (inner_self_eq_zero.1 e.symm)

/-- An affine map of the plane keeps collinear sets collinear. -/
theorem ph0_collinear_image (f : P →ᵃ[ℝ] P) {s : Set P} (h : Collinear ℝ s) :
    Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp [collinear_empty]
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp0).1 h
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp0)).2 ⟨f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [AffineMap.map_vadd, LinearMap.map_smul]⟩

/-- A set of points is collinear iff its image under `Frame.toLocal` is collinear. One direction applies `ph0_collinear_image` to `toLocal`, the other to its inverse `toGlobal`. -/
theorem ph0_collinear_toLocal_iff (F : Frame) (s : Set P) :
    Collinear ℝ (F.toLocal '' s) ↔ Collinear ℝ s := by
  constructor
  · intro h
    have h2 := ph0_collinear_image (ph0GlobAff F) h
    rwa [Set.image_image, show (fun x => ph0GlobAff F (F.toLocal x)) = id from
      funext fun x => Frame.toGlobal_toLocal F x, Set.image_id] at h2
  · exact ph0_collinear_image (ph0LocAff F)

/-- What a robot sees: its own position and the robots in its sight, in its frame. -/
theorem ph0_mem_seen {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k) (z : P) :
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

/-- As a set, the robots seen in the view of robot `i` (in its frame `F`) are the `Frame.toLocal` image of the global positions of `i` itself and of the robots it sees (`SeesOpaque`). -/
theorem ph0_seen_coe {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k) :
    ((viewOf F x i).seen : Set P) =
      F.toLocal '' ((fun j => (x j).1) '' {l | l = i ∨ SeesOpaque (fun j => (x j).1) i l}) := by
  ext z
  rw [Finset.mem_coe, ph0_mem_seen]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩

/-- The Phase 0 condition: the view is collinear and the robot is strictly between two
robots it sees. -/
def ph0Cond (v : CView 1) : Prop :=
  Collinear ℝ (v.seen : Set P) ∧ ∃ a ∈ v.seen, ∃ b ∈ v.seen, a ≠ b ∧ v.own ∈ openSegment ℝ a b

open Classical in
/-- The Phase 0 rule (local destination). -/
noncomputable def ph0Rule (v : CView 1) : P :=
  if h : ph0Cond v then v.own + ph0Perp (h.2.choose_spec.2.choose - h.2.choose) else v.own

/-- If the Phase 0 condition holds, there are two distinct seen points `a`, `b` with the own position strictly between them, and the rule's destination is `own + ph0Perp (b - a)`. -/
theorem ph0Rule_of_cond (v : CView 1) (h : ph0Cond v) :
    ∃ a ∈ v.seen, ∃ b ∈ v.seen, a ≠ b ∧ v.own ∈ openSegment ℝ a b ∧
      ph0Rule v = v.own + ph0Perp (b - a) := by
  refine ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.choose,
    h.2.choose_spec.2.choose_spec.1, h.2.choose_spec.2.choose_spec.2.1,
    h.2.choose_spec.2.choose_spec.2.2, ?_⟩
  simp [ph0Rule, h]

/-- If the Phase 0 condition fails, the rule keeps the robot at its own position. -/
theorem ph0Rule_of_not (v : CView 1) (h : ¬ ph0Cond v) : ph0Rule v = v.own := by
  simp [ph0Rule, h]

/-- The Phase 0 algorithm: one colour, one round. -/
noncomputable def ph0Algo : ClockedAlgo where
  c := 1
  T := 1
  init := 0
  step _ v := (ph0Rule v, 0)

/-- A robot whose Phase 0 condition fails does not move: the global image of its local destination is its current position `(x i).1`. -/
theorem ph0_stay {k : ℕ} (F : Frame) (x : Fin k → P × Fin 1) (i : Fin k)
    (h : ¬ ph0Cond (viewOf F x i)) : F.toGlobal (ph0Rule (viewOf F x i)) = (x i).1 := by
  rw [ph0Rule_of_not _ h]
  exact Frame.toGlobal_toLocal F (x i).1

/-- If the Phase 0 condition holds for robot `i`, there are robots `ja`, `jb` at distinct positions with `i` strictly between them, and the global displacement of `i` is non-zero and orthogonal to `(x jb).1 - (x ja).1`. This holds for any frame `F`, scale and reflection included. -/
theorem ph0_move {k : ℕ} (F : Frame) (x : Fin k → P × Fin 1) (i : Fin k)
    (h : ph0Cond (viewOf F x i)) :
    ∃ ja jb, (x ja).1 ≠ (x jb).1 ∧ (x i).1 ∈ openSegment ℝ (x ja).1 (x jb).1 ∧
      F.toGlobal (ph0Rule (viewOf F x i)) - (x i).1 ≠ 0 ∧
      inner ℝ (F.toGlobal (ph0Rule (viewOf F x i)) - (x i).1) ((x jb).1 - (x ja).1) = 0 := by
  obtain ⟨a, ha, b, hb, hab, hseg, hr⟩ := ph0Rule_of_cond _ h
  obtain ⟨ja, -, rfl⟩ := (ph0_mem_seen F x i a).1 ha
  obtain ⟨jb, -, rfl⟩ := (ph0_mem_seen F x i b).1 hb
  have hown : (viewOf F x i).own = F.toLocal (x i).1 := rfl
  rw [hown] at hseg hr
  have hne : F.toLocal (x jb).1 - F.toLocal (x ja).1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hdiff : (x jb).1 - (x ja).1 =
      ph0GlobLin F (F.toLocal (x jb).1 - F.toLocal (x ja).1) := by
    have e := ph0_toGlobal_add F (F.toLocal (x ja).1)
      (F.toLocal (x jb).1 - F.toLocal (x ja).1)
    rw [add_sub_cancel, Frame.toGlobal_toLocal, Frame.toGlobal_toLocal] at e
    exact sub_eq_of_eq_add' e
  have hmove : F.toGlobal (ph0Rule (viewOf F x i)) - (x i).1 =
      ph0GlobLin F (ph0Perp (F.toLocal (x jb).1 - F.toLocal (x ja).1)) := by
    rw [hr, ph0_toGlobal_add, Frame.toGlobal_toLocal, add_sub_cancel_left]
  refine ⟨ja, jb, fun e => hab (by rw [e]), ?_, ?_, ?_⟩
  · have hm := Set.mem_image_of_mem (ph0GlobAff F) hseg
    rw [image_openSegment] at hm
    simpa only [ph0GlobAff_apply, Frame.toGlobal_toLocal] using hm
  · rw [hmove]; exact ph0_globLin_ne_zero F (ph0_perp_ne_zero hne)
  · rw [hmove, hdiff, ph0_inner_globLin, ph0_inner_perp, mul_zero]

/-- Points of a line `t • v + p₀` on a segment have their parameters on the segment. -/
theorem ph0_param_comb {v p0 : P} (hv : v ≠ 0) {ta tb tc α β : ℝ} (hαβ : α + β = 1)
    (h : α • (ta • v + p0) + β • (tb • v + p0) = tc • v + p0) : tc = α * ta + β * tb := by
  have e : α • (ta • v + p0) + β • (tb • v + p0) = (α * ta + β * tb) • v + (α + β) • p0 := by
    module
  rw [e, hαβ, one_smul] at h
  exact (smul_left_injective ℝ hv (add_right_cancel h)).symm

/-- If `ta < tc < tb`, the point `tc • v + p0` lies in the open segment between `ta • v + p0` and `tb • v + p0`. -/
theorem ph0_openSegment_of_lt {v p0 : P} {ta tb tc : ℝ} (h1 : ta < tc) (h2 : tc < tb) :
    tc • v + p0 ∈ openSegment ℝ (ta • v + p0) (tb • v + p0) := by
  have hd : 0 < tb - ta := by linarith
  have e1 : (tb - tc) / (tb - ta) + (tc - ta) / (tb - ta) = 1 := by field_simp; ring
  have e2 : (tb - tc) / (tb - ta) * ta + (tc - ta) / (tb - ta) * tb = tc := by
    field_simp; ring
  show ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • (ta • v + p0) + b • (tb • v + p0) = tc • v + p0
  refine ⟨(tb - tc) / (tb - ta), (tc - ta) / (tb - ta), div_pos (by linarith) hd,
    div_pos (by linarith) hd, e1, ?_⟩
  calc ((tb - tc) / (tb - ta)) • (ta • v + p0) + ((tc - ta) / (tb - ta)) • (tb • v + p0)
      = ((tb - tc) / (tb - ta) * ta + (tc - ta) / (tb - ta) * tb) • v +
        ((tb - tc) / (tb - ta) + (tc - ta) / (tb - ta)) • p0 := by module
    _ = tc • v + p0 := by rw [e1, e2, one_smul]

/-- A strict convex combination of two different reals exceeds every common lower bound. -/
theorem ph0_strict {α β a b c m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hc : c = α * a + β * b) (hab : a ≠ b) (ha : m ≤ a) (hb : m ≤ b) : m < c := by
  have e : c - m = α * (a - m) + β * (b - m) := by rw [hc]; linear_combination m * hαβ
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := mul_pos hβ (show 0 < b - m by linarith)
    have h2 := mul_nonneg hα.le (sub_nonneg.2 ha)
    linarith
  · have h1 := mul_pos hα (show 0 < a - m by linarith)
    have h2 := mul_nonneg hβ.le (sub_nonneg.2 hb)
    linarith

/-- Phase 0 ([Sharma2016Complete] p. 334): the one-colour, one-round algorithm `ph0Algo` is correct for start `StartOk` and goal `Spread`. From distinct positions (`k ≥ 3`) the robots end at distinct positions that are not collinear. Non-collinear starts stay put; in a collinear start the two end robots stay, all moves are perpendicular to the line, and a third robot strictly between the ends leaves the line. -/
theorem phase0_exists : ∃ A : ClockedAlgo, A.Correct StartOk Spread := by
  refine ⟨ph0Algo, ?_⟩
  intro k r _ hstart
  obtain ⟨hinj, hk⟩ := hstart
  set pos : Fin k → P := fun i => (r.conf 0 i).1 with hpos
  have hq : ∀ i, (r.conf 1 i).1 =
      (r.frames 0 i).toGlobal (ph0Rule (viewOf (r.frames 0 i) (r.conf 0) i)) :=
    fun i => congrArg Prod.fst (r.follows 0 (show 0 < ph0Algo.T from Nat.one_pos) i)
  show Spread k fun i => (r.conf 1 i).1
  by_cases hc : Collinear ℝ (Set.range pos)
  swap
  · -- nobody moves
    have hstay : (fun i => (r.conf 1 i).1) = pos := by
      funext i
      rw [hq i]
      apply ph0_stay
      intro hcond
      apply hc
      have h1 : Collinear ℝ (((viewOf (r.frames 0 i) (r.conf 0) i).seen : Set P)) := hcond.1
      rw [ph0_seen_coe, ph0_collinear_toLocal_iff] at h1
      exact (collinear_iff_sight pos hinj i).2 h1
    rw [hstay]
    exact ⟨⟨hinj, hk⟩, hc⟩
  -- the collinear start
  have i0 : Fin k := ⟨0, by omega⟩
  have i1 : Fin k := ⟨1, by omega⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_range_self i0)).1 hc
  choose t ht using fun j => hv (pos j) (Set.mem_range_self j)
  simp only [vadd_eq_add] at ht
  have hv0 : v ≠ 0 := by
    rintro rfl
    have e0 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
      hinj (by rw [ht ⟨0, by omega⟩, ht ⟨1, by omega⟩]; simp)
    exact absurd (congrArg Fin.val e0) (by simp)
  have tinj : Function.Injective t := fun a b e => hinj (by rw [ht a, ht b, e])
  have hsub : ∀ a b, pos b - pos a = (t b - t a) • v := fun a b => by
    rw [ht a, ht b]; module
  have hnv : 0 < inner ℝ v v := real_inner_self_pos.2 hv0
  -- parameters of a robot strictly inside a segment of two robots
  have hopen : ∀ a b c, pos a ≠ pos b → pos c ∈ openSegment ℝ (pos a) (pos b) →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ t c = α * t a + β * t b ∧ t a ≠ t b := by
    intro a b c hab ⟨α, β, hα, hβ, hαβ, hcomb⟩
    rw [ht a, ht b, ht c] at hcomb
    exact ⟨α, β, hα, hβ, hαβ, ph0_param_comb hv0 hαβ hcomb,
      fun e => hab (by rw [ht a, ht b, e])⟩
  -- every displacement is perpendicular to the line
  have hperp : ∀ i, inner ℝ ((r.conf 1 i).1 - pos i) v = 0 := by
    intro i
    by_cases hcond : ph0Cond (viewOf (r.frames 0 i) (r.conf 0) i)
    · obtain ⟨ja, jb, hab, -, -, hin⟩ := ph0_move (r.frames 0 i) (r.conf 0) i hcond
      rw [← hq i] at hin
      change inner ℝ ((r.conf 1 i).1 - pos i) (pos jb - pos ja) = 0 at hin
      rw [hsub, inner_smul_right] at hin
      have htne : t jb - t ja ≠ 0 :=
        sub_ne_zero.2 (fun e => hab (by rw [show (r.conf 0 ja).1 = pos ja from rfl,
          show (r.conf 0 jb).1 = pos jb from rfl, ht ja, ht jb, e]))
      exact (mul_eq_zero.1 hin).resolve_left htne
    · rw [hq i, ph0_stay _ _ _ hcond, sub_self, inner_zero_left]
  -- the two ends
  obtain ⟨imin, -, hmin⟩ := Finset.univ.exists_min_image t ⟨i0, Finset.mem_univ _⟩
  obtain ⟨imax, -, hmax⟩ := Finset.univ.exists_max_image t ⟨i0, Finset.mem_univ _⟩
  have hend : ∀ i, (∀ j, t i ≤ t j) ∨ (∀ j, t j ≤ t i) → (r.conf 1 i).1 = pos i := by
    intro i hi
    rw [hq i]
    apply ph0_stay
    intro hcond
    obtain ⟨ja, jb, hab, hseg, -, -⟩ := ph0_move (r.frames 0 i) (r.conf 0) i hcond
    obtain ⟨α, β, hα, hβ, hαβ, hti, hne⟩ := hopen ja jb i hab hseg
    rcases hi with hi | hi
    · exact lt_irrefl _ (ph0_strict hα hβ hαβ hti hne (hi ja) (hi jb))
    · exact lt_irrefl _ (ph0_strict hα hβ hαβ (show -t i = α * -t ja + β * -t jb by
        rw [hti]; ring) (fun e => hne (neg_inj.1 e)) (neg_le_neg (hi ja)) (neg_le_neg (hi jb)))
  have hqmin : (r.conf 1 imin).1 = pos imin :=
    hend imin (Or.inl fun j => hmin j (Finset.mem_univ j))
  have hqmax : (r.conf 1 imax).1 = pos imax :=
    hend imax (Or.inr fun j => hmax j (Finset.mem_univ j))
  -- a third robot
  obtain ⟨m, hm1, hm2⟩ : ∃ m, m ≠ imin ∧ m ≠ imax := by
    by_contra hcon
    push Not at hcon
    have hsub2 : (Finset.univ : Finset (Fin k)) ⊆ {imin, imax} := by
      intro j _
      by_cases hj : j = imin
      · simp [hj]
      · simp [hcon j hj]
    have := (Finset.card_le_card hsub2).trans Finset.card_le_two
    simp at this
    omega
  have htm1 : t imin < t m :=
    lt_of_le_of_ne (hmin m (Finset.mem_univ m)) (fun e => hm1 (tinj e).symm)
  have htm2 : t m < t imax :=
    lt_of_le_of_ne (hmax m (Finset.mem_univ m)) (fun e => hm2 (tinj e))
  -- the third robot moves
  have hcondm : ph0Cond (viewOf (r.frames 0 m) (r.conf 0) m) := by
    refine ⟨?_, ?_⟩
    · show Collinear ℝ (((viewOf (r.frames 0 m) (r.conf 0) m).seen : Set P))
      rw [ph0_seen_coe, ph0_collinear_toLocal_iff]
      exact hc.subset (Set.image_subset_range _ _)
    obtain ⟨j, hjm, hjs, hjseg⟩ := exists_sees_on_segment pos hinj m imin hm1
    obtain ⟨l, hlm, hls, hlseg⟩ := exists_sees_on_segment pos hinj m imax hm2
    have htj : t j < t m := by
      obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hjseg
      rw [ht m, ht imin, ht j] at hcomb
      have e := ph0_param_comb hv0 hαβ hcomb
      have e3 : α * t m + β * t m = t m := by rw [← add_mul, hαβ, one_mul]
      have e4 := mul_nonneg hβ (sub_nonneg.2 htm1.le)
      exact lt_of_le_of_ne (by linarith) (fun e' => hjm (tinj e'))
    have htl : t m < t l := by
      obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hlseg
      rw [ht m, ht imax, ht l] at hcomb
      have e := ph0_param_comb hv0 hαβ hcomb
      have e3 : α * t m + β * t m = t m := by rw [← add_mul, hαβ, one_mul]
      have e4 := mul_nonneg hβ (sub_nonneg.2 htm2.le)
      exact lt_of_le_of_ne (by linarith) (fun e' => hlm (tinj e'.symm))
    have hseg : pos m ∈ openSegment ℝ (pos j) (pos l) := by
      rw [ht m, ht j, ht l]; exact ph0_openSegment_of_lt htj htl
    have hjl : pos j ≠ pos l := fun e => by
      have := tinj (show t j = t l by
        have h2 := hsub l j; rw [e, sub_self] at h2
        exact (sub_eq_zero.1 ((smul_eq_zero.1 h2.symm).resolve_right hv0)))
      rw [this] at htj; linarith
    refine ⟨(r.frames 0 m).toLocal (pos j), (ph0_mem_seen _ _ m _).2 ⟨j, Or.inr hjs, rfl⟩,
      (r.frames 0 m).toLocal (pos l), (ph0_mem_seen _ _ m _).2 ⟨l, Or.inr hls, rfl⟩,
      fun e => hjl (by
        have := congrArg (r.frames 0 m).toGlobal e
        rwa [Frame.toGlobal_toLocal, Frame.toGlobal_toLocal] at this), ?_⟩
    have hm := Set.mem_image_of_mem (ph0LocAff (r.frames 0 m)) hseg
    rw [image_openSegment] at hm
    show (r.frames 0 m).toLocal (pos m) ∈ _
    simpa only [ph0LocAff_apply] using hm
  obtain ⟨-, -, -, -, hmne, -⟩ := ph0_move (r.frames 0 m) (r.conf 0) m hcondm
  rw [← hq m] at hmne
  change (r.conf 1 m).1 - pos m ≠ 0 at hmne
  -- conclusion
  have hpar : ∀ i, inner ℝ ((r.conf 1 i).1 - pos i0) v = t i * inner ℝ v v := by
    intro i
    have e : (r.conf 1 i).1 - pos i0 = ((r.conf 1 i).1 - pos i) + (pos i - pos i0) := by abel
    rw [e, inner_add_left, hperp i, hsub, inner_smul_left]
    simp [show t i0 = 0 from by
      have := hsub i0 i0
      rw [sub_self] at this
      have h0 := ht i0
      have : t i0 • v = 0 := by
        have h' : pos i0 = t i0 • v + pos i0 := h0
        exact (add_eq_right.1 h'.symm)
      exact (smul_eq_zero.1 this).resolve_right hv0]
  refine ⟨⟨fun a b e => tinj ?_, hk⟩, ?_⟩
  · have e1 := hpar a
    have e2 := hpar b
    simp only at e
    rw [e] at e1
    rw [e1] at e2
    exact mul_right_cancel₀ hnv.ne' e2
  · intro hcol
    obtain ⟨u, hu⟩ := (collinear_iff_of_mem (Set.mem_range_self (f := fun i => (r.conf 1 i).1) imin)).1 hcol
    obtain ⟨r1, hr1⟩ := hu _ (Set.mem_range_self imax)
    obtain ⟨r2, hr2⟩ := hu _ (Set.mem_range_self m)
    simp only [vadd_eq_add] at hr1 hr2
    set w := (r.conf 1 m).1 - pos m with hw
    have hwv : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hperp m
    have hr1ne : r1 ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add, hqmin, hqmax] at hr1
      have := tinj (congrArg t (hinj hr1))
      have := hinj hr1
      rw [this] at htm2; linarith
    have hu0 : inner ℝ u w = 0 := by
      have e : inner ℝ (pos imax - pos imin) w = 0 := by
        rw [hsub, inner_smul_left, hwv]; simp
      rw [← hqmax, hr1, hqmin, add_sub_cancel_right, inner_smul_left] at e
      simpa [hr1ne] using e
    have e : inner ℝ ((r.conf 1 m).1 - pos imin) w = inner ℝ w w := by
      have e' : (r.conf 1 m).1 - pos imin = w + (pos m - pos imin) := by rw [hw]; abel
      rw [e', inner_add_left, hsub, inner_smul_left, hwv]; simp
    rw [hr2, ← hqmin, add_sub_cancel_right, inner_smul_left, hu0] at e
    have e' : inner ℝ w w = 0 := by rw [← e]; ring
    exact hmne (inner_self_eq_zero.1 e')

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
