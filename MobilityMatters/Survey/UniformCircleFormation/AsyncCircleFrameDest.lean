module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFramePoly

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Algorithm UCF commutes with every similarity frame

Source: [Flocchini2017Uniform] (arXiv version), §4.2 pp. 32-37 and Remark 4.1.13 p. 26.
Subtask of #748 (part A of #732).

Every procedure of Algorithm UCF (Central, Half-disk, Co-radial, Cautious Move, Move All to SEC,
Valid and Waiting, Valid and Ready) and hence `genDest` commutes with every frame, provided the
walker, finish and critical-point rules do (`WalkerEquivariant`, `FinishEquivariant`,
`CritEquivariant`): `genDest (F S) (F x) = F '' genDest S x` for `x ∈ S`.

Proof outline: every test of `genStep` is frame-invariant (parts A1-A3); a principal direction `v`
corresponds to `det R • (F v - F 0)`, whose principal rays are the images of the rays of sign
`det R * s` (cross signs are kept, dot signs flip with a reflection); the transposed critical
points of a cautious move are affine combinations, so they and the midpoints commute with `F`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2 procedures Central, Half-disk, Co-radial | `centralDest_frame`, `halfDiskDest_frame`, `coRadialDest_frame` | PROVED |
| §4.2.1 Cautious Move | `cautiousDest_frame` | PROVED |
| §4.2 Algorithm UCF | `genDest_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Helpers -/

/-- Multiplying both sides by the positive frame scale keeps a non-strict inequality: `F.scale * a ≤
F.scale * b ↔ a ≤ b`. Used to transport distance comparisons through `frame_dist`. -/
theorem fd_le (F : Frame) {a b : ℝ} : F.scale * a ≤ F.scale * b ↔ a ≤ b :=
  ⟨fun h => le_of_mul_le_mul_left h F.scale_pos, fun h => mul_le_mul_of_nonneg_left h F.scale_pos.le⟩

/-- Multiplying both sides by the positive frame scale keeps a strict inequality: `F.scale * a <
F.scale * b ↔ a < b`. -/
theorem fd_lt (F : Frame) {a b : ℝ} : F.scale * a < F.scale * b ↔ a < b :=
  ⟨fun h => lt_of_mul_lt_mul_left h F.scale_pos.le, fun h => mul_lt_mul_of_pos_left h F.scale_pos⟩

/-- For `0 < a`, the product `a * b` is positive exactly when `b` is. -/
theorem fd_mpos {a b : ℝ} (ha : 0 < a) : 0 < a * b ↔ 0 < b :=
  ⟨fun h => by by_contra hb; push Not at hb; nlinarith, fun h => mul_pos ha h⟩

/-- For `0 < a`, the product `a * b` is negative exactly when `b` is. -/
theorem fd_mneg {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by by_contra hb; push Not at hb; nlinarith, fun h => mul_neg_of_pos_of_neg ha h⟩

/-- For `0 < a`, the product `a * b` is nonnegative exactly when `b` is. -/
theorem fd_mnn {a b : ℝ} (ha : 0 < a) : 0 ≤ a * b ↔ 0 ≤ b :=
  ⟨fun h => by by_contra hb; push Not at hb; nlinarith, fun h => mul_nonneg ha.le h⟩

/-- Since a frame is injective, `F y` lies in the image `F '' A` exactly when `y ∈ A`. -/
theorem fd_mem_img (F : Frame) {A : Set P} {y : P} : F.toLocal y ∈ F.toLocal '' A ↔ y ∈ A :=
  ⟨fun ⟨_, hz, e⟩ => frame_injective F e ▸ hz, fun h => ⟨y, h, rfl⟩⟩

/-- A set `A'` equals the image `F '' A` as soon as `F y ∈ A' ↔ y ∈ A` for every point `y`; the
standard way below to prove that a destination set commutes with a frame. -/
theorem fd_image_ext (F : Frame) {A' A : Set P} (h : ∀ y, F.toLocal y ∈ A' ↔ y ∈ A) :
    A' = F.toLocal '' A := by
  ext y'
  rw [← F.toLocal_toGlobal y', h, fd_mem_img]

/-- Filtering commutes with the frame image: if the predicate `p'` holds at `F y` exactly when `p`
holds at `y`, then filtering `A.image F` by `p'` gives the image of `A` filtered by `p`. -/
theorem fd_filter_image (F : Frame) (A : Finset P) (p p' : P → Prop) [DecidablePred p]
    [DecidablePred p'] (h : ∀ y, p' (F.toLocal y) ↔ p y) :
    (A.image F.toLocal).filter p' = (A.filter p).image F.toLocal := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hq⟩
    exact ⟨a, ⟨ha, (h a).1 hq⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (h a).2 hp⟩

/-- `orStay` commutes with a frame: the fallback "stay at `x`" of an empty destination set is mapped
to staying at `F x`. -/
theorem fd_orStay (F : Frame) (A : Set P) (x : P) :
    orStay (F.toLocal '' A) (F.toLocal x) = F.toLocal '' orStay A x := by
  unfold orStay
  by_cases h : A.Nonempty
  · rw [ite_eq_left (Set.image_nonempty.2 h : (F.toLocal '' A).Nonempty), ite_eq_left h]
  · have h' : ¬ (F.toLocal '' A).Nonempty := fun h' => h (Set.image_nonempty.1 h')
    rw [ite_eq_right h', ite_eq_right h, Set.image_singleton]

/-- The determinant of a frame's orthogonal matrix squares to one (it is `1` or `-1`). -/
theorem fd_det_sq (F : Frame) : F.R.det * F.R.det = 1 := by
  rcases frame_det F with h | h <;> rw [h] <;> norm_num

/-- The cross product is linear in its first argument under scalar multiplication: `cross (a • u) w
= a * cross u w`. -/
theorem fd_cross_smul (a : ℝ) (u w : P) : cross (a • u) w = a * cross u w := by
  simp only [cross, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The dot product is linear in its first argument under scalar multiplication: `dot (a • u) w = a
* dot u w`. -/
theorem fd_dot_smul (a : ℝ) (u w : P) : dot (a • u) w = a * dot u w := by
  simp only [dot, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Cross products against the transported direction `det R • (F v - F 0)` are the original cross
products scaled by `F.scale ^ 2`; the factor `det R` cancels the sign change of a reflection. -/
theorem fd_cross_v (F : Frame) (v z c : P) :
    cross (F.R.det • (F.toLocal v - F.toLocal 0)) (F.toLocal z - F.toLocal c) =
      F.scale ^ 2 * cross v (z - c) := by
  rw [fd_cross_smul, frame_cross, sub_zero]
  linear_combination (F.scale ^ 2 * cross v (z - c)) * fd_det_sq F

/-- Dot products against the transported direction `det R • (F v - F 0)` are the original dot
products scaled by `det R * F.scale ^ 2`; a reflection flips their sign. -/
theorem fd_dot_v (F : Frame) (v z c : P) :
    dot (F.R.det • (F.toLocal v - F.toLocal 0)) (F.toLocal z - F.toLocal c) =
      F.R.det * F.scale ^ 2 * dot v (z - c) := by
  rw [fd_dot_smul, frame_dot, sub_zero]; ring

/-- A point `z` is on the line through `c` with direction `v` exactly when `F z` is on the line
through `F c` with the transported direction `det R • (F v - F 0)`. -/
theorem fd_cross_zero (F : Frame) (v z c : P) :
    cross (F.R.det • (F.toLocal v - F.toLocal 0)) (F.toLocal z - F.toLocal c) = 0 ↔
      cross v (z - c) = 0 := by
  rw [fd_cross_v]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (pow_pos F.scale_pos 2).ne',
    fun h => by rw [h, mul_zero]⟩

/-- The ray-side test `0 < s * dot (…)` against the transported direction holds exactly when the
original test holds with the sign `det R * s`. -/
theorem fd_raypred (F : Frame) (s : ℝ) (v z c : P) :
    0 < s * dot (F.R.det • (F.toLocal v - F.toLocal 0)) (F.toLocal z - F.toLocal c) ↔
      0 < F.R.det * s * dot v (z - c) := by
  rw [fd_dot_v, show s * (F.R.det * F.scale ^ 2 * dot v (z - c)) =
    F.scale ^ 2 * (F.R.det * s * dot v (z - c)) by ring]
  exact fd_mpos (pow_pos F.scale_pos 2)

/-- Re-indexing a choice of sign `s ∈ {1, -1}` by `det R * s`: if `A s ↔ B (det R * s)` for every
`s`, then some sign satisfies `A` exactly when some sign satisfies `B`. -/
theorem fd_ex_sign (F : Frame) {A B : ℝ → Prop} (h : ∀ s, A s ↔ B (F.R.det * s)) :
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A s) ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ B s := by
  have hsg : ∀ s : ℝ, (s = 1 ∨ s = -1) → (F.R.det * s = 1 ∨ F.R.det * s = -1) := by
    intro s hs
    rcases hs with rfl | rfl <;> rcases frame_det F with hd | hd <;> rw [hd] <;> norm_num
  constructor
  · rintro ⟨s, hs, hp⟩
    exact ⟨_, hsg s hs, (h s).1 hp⟩
  · rintro ⟨s, hs, hq⟩
    refine ⟨F.R.det * s, hsg s hs, (h _).2 ?_⟩
    rwa [← mul_assoc, fd_det_sq F, one_mul]

/-- The turn points `turnPts` (points on SEC/3 at angle `γ` from `x`) commute with a frame, for a
nonempty set `S`. -/
theorem fd_turn (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) (γ : ℝ) :
    turnPts (S.image F.toLocal) (F.toLocal x) γ = F.toLocal '' turnPts S x γ :=
  fd_image_ext F fun y => by
    simp only [turnPts, Set.mem_ofPred_eq, onSEC3_frame F hS, theta_frame F hS]

/-- `ClosestIn` (being the point of `A` closest to the SED centre) is kept by a frame, for a
nonempty set `S`. -/
theorem fd_closestIn (F : Frame) {S : Finset P} (hS : S.Nonempty) (A : Finset P) (x : P) :
    ClosestIn (S.image F.toLocal) (A.image F.toLocal) (F.toLocal x) ↔ ClosestIn S A x := by
  unfold ClosestIn
  simp only [(frame_injective F).mem_finset_image, Finset.forall_mem_image, center_frame F hS,
    frame_dist, fd_le F]

/-- The points of `S` on the principal ray of sign `s` of the transported direction are the images
of the points on the ray of sign `det R * s` of `v`, for a nonempty set `S`. -/
theorem fd_ray (F : Frame) {S : Finset P} (hS : S.Nonempty) (v : P) (s : ℝ) :
    rayPts (S.image F.toLocal) (F.R.det • (F.toLocal v - F.toLocal 0)) s =
      (rayPts S v (F.R.det * s)).image F.toLocal := by
  classical
  unfold rayPts
  rw [center_frame F hS]
  exact fd_filter_image F S _ _ fun z => by simp only [fd_cross_zero F, fd_raypred F]

/-- The Half-disk moves `halfDiskMoves` along a principal direction `v` commute with a frame once
`v` is replaced by `det R • (F v - F 0)`; the three cases (A, B and the default) are matched one by
one. -/
theorem fd_moves (F : Frame) {S : Finset P} (hS : S.Nonempty) (v x : P) :
    halfDiskMoves (S.image F.toLocal) (F.R.det • (F.toLocal v - F.toLocal 0)) (F.toLocal x) =
      F.toLocal '' halfDiskMoves S v x := by
  have hA : HalfCaseA (S.image F.toLocal) (F.R.det • (F.toLocal v - F.toLocal 0)) ↔
      HalfCaseA S v := by
    unfold HalfCaseA
    apply and_congr
    · simp only [Finset.forall_mem_image, center_frame F hS, fd_cross_zero F]
    · exact fd_ex_sign F fun s => by
        rw [fd_ray F hS, Finset.card_image_of_injective _ (frame_injective F)]
  have hB : HalfCaseB (S.image F.toLocal) (F.R.det • (F.toLocal v - F.toLocal 0)) ↔
      HalfCaseB S v := by
    unfold HalfCaseB
    exact fd_ex_sign F fun s => by
      simp only [fd_ray F hS, Finset.forall_mem_image, inSED3_frame F hS]
  apply fd_image_ext
  intro y
  unfold halfDiskMoves
  by_cases h1 : HalfCaseA S v
  · rw [ite_eq_left (hA.2 h1), ite_eq_left h1]
    simp only [Set.mem_ofPred_eq]
    refine fd_ex_sign F fun s => ?_
    rw [inSED3_frame F hS]
    simp only [fd_ray F hS, Finset.card_image_of_injective _ (frame_injective F), mul_neg,
      fd_closestIn F hS, fd_turn F hS, fd_mem_img F, antiFoot_frame F hS,
      (frame_injective F).eq_iff]
  rw [ite_eq_right (mt hA.1 h1), ite_eq_right h1]
  by_cases h2 : HalfCaseB S v
  · rw [ite_eq_left (hB.2 h2), ite_eq_left h2]
    simp only [Set.mem_ofPred_eq]
    refine fd_ex_sign F fun s => ?_
    simp only [fd_ray F hS, Finset.forall_mem_image, Finset.exists_mem_image, inSED3_frame F hS,
      onSEC_frame F hS, (frame_injective F).ne_iff, theta_frame F hS, center_frame F hS,
      frame_dist, fd_le F, antiFoot_frame F hS, (frame_injective F).eq_iff]
  rw [ite_eq_right (mt hB.1 h2), ite_eq_right h2]
  simp only [Set.mem_ofPred_eq]
  refine fd_ex_sign F fun s => ?_
  simp only [fd_ray F hS, fd_closestIn F hS, fd_turn F hS, fd_mem_img F, center_frame F hS,
    fd_cross_v F, Finset.forall_mem_image, fd_mpos (pow_pos F.scale_pos 2),
    fd_mneg (pow_pos F.scale_pos 2), fd_mnn (pow_pos F.scale_pos 2)]

/-- `ClosestCoRadial` (being the co-radial point closest to the SED centre) is kept by a frame, for
a nonempty set `S`. -/
theorem fd_ccr (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    ClosestCoRadial (S.image F.toLocal) (F.toLocal x) ↔ ClosestCoRadial S x := by
  unfold ClosestCoRadial
  simp only [isCoRadialPt_frame F hS, Finset.forall_mem_image, center_frame F hS,
    coRadialWith_frame F hS, frame_dist, fd_lt F]

/-- The smallest angular gap `minGap` between points of `S` is unchanged by a frame, for a nonempty
set `S`. -/
theorem fd_minGap (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    minGap (S.image F.toLocal) = minGap S := by
  have h : ((S.image F.toLocal ×ˢ S.image F.toLocal).image fun q : P × P =>
      theta (S.image F.toLocal) q.1 q.2) = (S ×ˢ S).image fun q : P × P => theta S q.1 q.2 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, (theta_frame F hS a b).symm⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨F.toLocal a, F.toLocal b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, theta_frame F hS a b⟩
  simp only [minGap, h]

/-- `OnRay c x y` is kept by a frame: `F y` lies on the ray from `F c` through `F x` exactly when
`y` lies on the ray from `c` through `x`. -/
theorem fd_onRay (F : Frame) (c x y : P) :
    OnRay (F.toLocal c) (F.toLocal x) (F.toLocal y) ↔ OnRay c x y := by
  unfold OnRay
  simp only [← frame_lineMap, (frame_injective F).eq_iff]

/-- The transposition of a critical point `q` onto the ray from `c` through `x` at distance `dist q
c` commutes with a frame (the scale cancels in the ratio of distances). -/
theorem fd_transp (F : Frame) (c x q : P) :
    F.toLocal c + (dist (F.toLocal q) (F.toLocal c) / dist (F.toLocal x) (F.toLocal c)) •
      (F.toLocal x - F.toLocal c) = F.toLocal (c + (dist q c / dist x c) • (x - c)) := by
  rw [frame_lineMap, frame_dist, frame_dist, mul_div_mul_left _ _ F.scale_pos.ne']

/-- The set of midpoints of pairs from `A` commutes with a frame. -/
theorem fd_mid (F : Frame) (A : Finset P) :
    Finset.image₂ (midpoint ℝ) (A.image F.toLocal) (A.image F.toLocal) =
      (Finset.image₂ (midpoint ℝ) A A).image F.toLocal := by
  ext q
  simp only [Finset.mem_image₂, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨midpoint ℝ a b, ⟨a, ha, b, hb, rfl⟩, frame_midpoint F a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨F.toLocal a, ⟨a, ha, rfl⟩, F.toLocal b, ⟨b, hb, rfl⟩, (frame_midpoint F a b).symm⟩

/-- The critical points `pathCritical` on the path of a cautious move from `x` towards `d` commute
with a frame, for a nonempty set `S`. -/
theorem fd_path (F : Frame) {S : Finset P} (hS : S.Nonempty) (C : Finset P) (d x : P) :
    pathCritical (S.image F.toLocal) (C.image F.toLocal) (F.toLocal d) (F.toLocal x) =
      (pathCritical S C d x).image F.toLocal := by
  classical
  have hT : (C.image F.toLocal).image (fun q => F.toLocal (center S) +
      (dist q (F.toLocal (center S)) / dist (F.toLocal x) (F.toLocal (center S))) •
        (F.toLocal x - F.toLocal (center S))) =
      (C.image fun q => center S + (dist q (center S) / dist x (center S)) • (x - center S)).image
        F.toLocal := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext q
    exact fd_transp F _ _ _
  simp only [pathCritical, center_frame F hS]
  rw [hT, ← Finset.image_union, ← Finset.image_insert,
    fd_filter_image F _ (OnRay (center S) x) (OnRay (F.toLocal (center S)) (F.toLocal x))
      (fun y => fd_onRay F _ _ y), fd_mid F, Finset.image_union]

/-- The cautious-move candidates (the destination `d` and the critical points of the path that are
strictly closer to `d` than `x`) commute with a frame, for a nonempty set `S`. -/
theorem fd_cand (F : Frame) {S : Finset P} (hS : S.Nonempty) (C : Finset P) (d x : P) :
    ((insert (F.toLocal d) (pathCritical (S.image F.toLocal) (C.image F.toLocal) (F.toLocal d)
      (F.toLocal x))).filter fun q => dist q (F.toLocal d) < dist (F.toLocal x) (F.toLocal d)) =
      ((insert d (pathCritical S C d x)).filter fun q => dist q d < dist x d).image F.toLocal := by
  classical
  rw [fd_path F hS, ← Finset.image_insert]
  exact fd_filter_image F _ _ _ fun y => by simp only [frame_dist, fd_lt F]

/-- The choice of the candidate in `K` nearest to `x` (or `d` when there is none) commutes with a
frame; this is the last step of a cautious move. -/
theorem fd_sel (F : Frame) (K : Finset P) (d x : P) :
    (if (K.image F.toLocal).Nonempty then
      {q | q ∈ K.image F.toLocal ∧ ∀ q' ∈ K.image F.toLocal,
        dist (F.toLocal x) q ≤ dist (F.toLocal x) q'} else {F.toLocal d}) =
      F.toLocal '' (if K.Nonempty then {q | q ∈ K ∧ ∀ q' ∈ K, dist x q ≤ dist x q'} else {d}) := by
  by_cases hK : K.Nonempty
  · rw [ite_eq_left (Finset.image_nonempty.2 hK : (K.image F.toLocal).Nonempty), ite_eq_left hK]
    apply fd_image_ext
    intro q
    simp only [Set.mem_ofPred_eq, (frame_injective F).mem_finset_image, Finset.forall_mem_image,
      frame_dist, fd_le F]
  · have hK' : ¬ (K.image F.toLocal).Nonempty := fun h => hK (Finset.image_nonempty.1 h)
    rw [ite_eq_right hK', ite_eq_right hK, Set.image_singleton]

/-! ## The procedures -/

/-- Procedure Central commutes with every frame: `centralDest (F S) (F x) = F '' centralDest S x`
for a nonempty set `S` ([Flocchini2017Uniform] §4.2). -/
theorem centralDest_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    centralDest (S.image F.toLocal) (F.toLocal x) = F.toLocal '' centralDest S x := by
  unfold centralDest
  rw [center_frame F hS]
  by_cases hx : x = center S
  · rw [ite_eq_left (congrArg F.toLocal hx), ite_eq_left hx]
    apply fd_image_ext
    intro y
    simp only [Set.mem_ofPred_eq, onSEC3_frame F hS, Finset.forall_mem_image,
      (frame_injective F).ne_iff, frame_sameRay]
  · rw [ite_eq_right (fun h => hx (frame_injective F h)), ite_eq_right hx, Set.image_singleton]

/-- Procedure Half-disk commutes with every frame: `halfDiskDest (F S) (F x) = F '' halfDiskDest S
x` for a nonempty set `S`. A principal direction `v'` of the image set is written as `det R • (F v -
F 0)` for a principal direction `v` of `S` ([Flocchini2017Uniform] §4.2). -/
theorem halfDiskDest_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    halfDiskDest (S.image F.toLocal) (F.toLocal x) = F.toLocal '' halfDiskDest S x := by
  apply fd_image_ext
  intro y
  simp only [halfDiskDest, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v', hv', hy⟩
    obtain ⟨v, rfl⟩ : ∃ v, F.R.det • (F.toLocal v - F.toLocal 0) = v' :=
      ⟨F.toGlobal (F.toLocal 0 + F.R.det • v'), by
        rw [F.toLocal_toGlobal, add_sub_cancel_left, smul_smul, fd_det_sq F, one_smul]⟩
    rw [fd_moves F hS, fd_mem_img] at hy
    exact ⟨v, (isPrincipalDir_frame F hS v).1 hv', hy⟩
  · rintro ⟨v, hv, hy⟩
    exact ⟨_, (isPrincipalDir_frame F hS v).2 hv, by rw [fd_moves F hS, fd_mem_img]; exact hy⟩

/-- Procedure Co-radial commutes with every frame: `coRadialDest (F S) (F x) = F '' coRadialDest S
x` for a nonempty set `S` ([Flocchini2017Uniform] §4.2). -/
theorem coRadialDest_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (x : P) :
    coRadialDest (S.image F.toLocal) (F.toLocal x) = F.toLocal '' coRadialDest S x := by
  have e1 : (∃ y ∈ S.image F.toLocal, ¬ IsCoRadialPt (S.image F.toLocal) y ∧
      InInt3 (S.image F.toLocal) y) ↔ ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y := by
    simp only [Finset.exists_mem_image, isCoRadialPt_frame F hS, inInt3_frame F hS]
  have e2 : (∃ y ∈ S.image F.toLocal, ClosestCoRadial (S.image F.toLocal) y ∧
      ¬ InSED3 (S.image F.toLocal) y) ↔ ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y := by
    simp only [Finset.exists_mem_image, fd_ccr F hS, inSED3_frame F hS]
  have e3 := fd_ccr F hS x
  have e4 : (¬ IsCoRadialPt (S.image F.toLocal) (F.toLocal x) ∧
      InInt3 (S.image F.toLocal) (F.toLocal x)) ↔ (¬ IsCoRadialPt S x ∧ InInt3 S x) := by
    rw [isCoRadialPt_frame F hS, inInt3_frame F hS]
  have e5 : (ClosestCoRadial (S.image F.toLocal) (F.toLocal x) ∧
      ¬ InSED3 (S.image F.toLocal) (F.toLocal x)) ↔ (ClosestCoRadial S x ∧ ¬ InSED3 S x) := by
    rw [fd_ccr F hS, inSED3_frame F hS]
  unfold coRadialDest
  by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
  · rw [ite_eq_left (e1.2 h1), ite_eq_left h1]
    by_cases h4 : ¬ IsCoRadialPt S x ∧ InInt3 S x
    · rw [ite_eq_left (e4.2 h4), ite_eq_left h4, antiFoot_frame F hS, Set.image_singleton]
    · rw [ite_eq_right (mt e4.1 h4), ite_eq_right h4, Set.image_singleton]
  rw [ite_eq_right (mt e1.1 h1), ite_eq_right h1]
  by_cases h2 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
  · rw [ite_eq_left (e2.2 h2), ite_eq_left h2]
    by_cases h5 : ClosestCoRadial S x ∧ ¬ InSED3 S x
    · rw [ite_eq_left (e5.2 h5), ite_eq_left h5, antiFoot_frame F hS, Set.image_singleton]
    · rw [ite_eq_right (mt e5.1 h5), ite_eq_right h5, Set.image_singleton]
  rw [ite_eq_right (mt e2.1 h2), ite_eq_right h2]
  by_cases h3 : ClosestCoRadial S x
  · rw [ite_eq_left (e3.2 h3), ite_eq_left h3, fd_minGap F hS, fd_turn F hS]
  · rw [ite_eq_right (mt e3.1 h3), ite_eq_right h3, Set.image_singleton]

/-- Procedure Cautious Move commutes with every frame: moving the robots `M` towards SEC (`toSEC =
true`) or towards SEC/3, past the critical points `C`, gives `cautiousDest (F S) (F M) (F C) toSEC
(F x) = F '' cautiousDest S M C toSEC x` for a nonempty set `S` ([Flocchini2017Uniform] §4.2.1). -/
theorem cautiousDest_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M C : Finset P)
    (toSEC : Bool) (x : P) :
    cautiousDest (S.image F.toLocal) (M.image F.toLocal) (C.image F.toLocal) toSEC
      (F.toLocal x) = F.toLocal '' cautiousDest S M C toSEC x := by
  by_cases hM : x ∈ M
  · have hM' : F.toLocal x ∈ M.image F.toLocal := Finset.mem_image_of_mem _ hM
    cases toSEC
    · simp only [cautiousDest, hM, hM', Bool.false_eq_true, ↓reduceIte]
      rw [center_frame F hS, antiFoot_frame F hS, fd_cand F hS]
      by_cases hc : ∀ y ∈ M, dist y (center S) ≤ dist x (center S)
      · have hc' : ∀ y ∈ M.image F.toLocal,
            dist y (F.toLocal (center S)) ≤ dist (F.toLocal x) (F.toLocal (center S)) := by
          simpa only [Finset.forall_mem_image, frame_dist, fd_le F] using hc
        rw [ite_eq_left hc', ite_eq_left hc, fd_sel F]
      · have hc' : ¬ ∀ y ∈ M.image F.toLocal,
            dist y (F.toLocal (center S)) ≤ dist (F.toLocal x) (F.toLocal (center S)) := by
          simpa only [Finset.forall_mem_image, frame_dist, fd_le F] using hc
        rw [ite_eq_right hc', ite_eq_right hc, Set.image_singleton]
    · simp only [cautiousDest, hM, hM', ↓reduceIte]
      rw [center_frame F hS, foot_frame F hS, fd_cand F hS]
      by_cases hc : ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      · have hc' : ∀ y ∈ M.image F.toLocal,
            dist (F.toLocal x) (F.toLocal (center S)) ≤ dist y (F.toLocal (center S)) := by
          simpa only [Finset.forall_mem_image, frame_dist, fd_le F] using hc
        rw [ite_eq_left hc', ite_eq_left hc, fd_sel F]
      · have hc' : ¬ ∀ y ∈ M.image F.toLocal,
            dist (F.toLocal x) (F.toLocal (center S)) ≤ dist y (F.toLocal (center S)) := by
          simpa only [Finset.forall_mem_image, frame_dist, fd_le F] using hc
        rw [ite_eq_right hc', ite_eq_right hc, Set.image_singleton]
  · have hM' : F.toLocal x ∉ M.image F.toLocal := by
      rwa [(frame_injective F).mem_finset_image]
    simp only [cautiousDest, hM, hM', ↓reduceIte, Set.image_singleton]

/-! ## Move All to SEC, Valid and Waiting, Valid and Ready -/

/-- Procedure Move All to SEC commutes with every frame, for a nonempty non-Co-radial set `S` and a
critical-point rule `Cr` that commutes with frames (`CritEquivariant`). -/
theorem fd_moveAll {Cr : CritRule} (hC : CritEquivariant Cr) (F : Frame) {S : Finset P}
    (hS : S.Nonempty) (hCo : ¬ IsCoRadial S) (x : P) :
    moveAllToSEC Cr (S.image F.toLocal) (F.toLocal x) = F.toLocal '' moveAllToSEC Cr S x := by
  have e : (∃ y ∈ S.image F.toLocal, InInt3 (S.image F.toLocal) y) ↔ ∃ y ∈ S, InInt3 S y := by
    simp only [Finset.exists_mem_image, inInt3_frame F hS]
  unfold moveAllToSEC
  by_cases h : ∃ y ∈ S, InInt3 S y
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
    by_cases h' : InInt3 S x
    · rw [ite_eq_left ((inInt3_frame F hS x).2 h'), ite_eq_left h', antiFoot_frame F hS,
        Set.image_singleton]
    · rw [ite_eq_right (mt (inInt3_frame F hS x).1 h'), ite_eq_right h', Set.image_singleton]
  · rw [ite_eq_right (mt e.1 h), ite_eq_right h, hC F S, selectC_frame F hS hCo, cautiousDest_frame F hS]

/-- Procedure Valid and Waiting (walkers to SEC/3, then Move All to SEC) commutes with every frame,
for a nonempty, non-Co-radial, Valid set `S` and walker and critical-point rules that commute with
frames. -/
theorem fd_waiting {W : WalkerRule} {Cr : CritRule} (hW : WalkerEquivariant W)
    (hC : CritEquivariant Cr) (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hCo : ¬ IsCoRadial S) (hV : IsValid S) (x : P) :
    waitingDest W Cr (S.image F.toLocal) (F.toLocal x) = F.toLocal '' waitingDest W Cr S x := by
  have e : intPts (S.image F.toLocal) ⊆ W (S.image F.toLocal) ↔ intPts S ⊆ W S := by
    rw [hW F S hV, intPts_frame F hS, Finset.image_subset_image_iff (frame_injective F)]
  unfold waitingDest walkersToSEC3
  by_cases h : intPts S ⊆ W S
  · rw [ite_eq_left (e.2 h), ite_eq_left h, hW F S hV, hC F S, cautiousDest_frame F hS]
  · rw [ite_eq_right (mt e.1 h), ite_eq_right h, fd_moveAll hC F hS hCo]

/-- Procedure Valid and Ready (robots in SED/3 out, internal robots to their finish lines, then
Valid and Waiting) commutes with every frame, for a robot `x ∈ S` of a nonempty, non-Co-radial,
Valid and Ready set `S`, when the walker, finish and critical-point rules commute with frames. -/
theorem fd_ready {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} (hW : WalkerEquivariant W)
    (hF : FinishEquivariant Fs) (hC : CritEquivariant Cr) (F : Frame) {S : Finset P}
    (hS : S.Nonempty) (hCo : ¬ IsCoRadial S) (hV : IsValid S) (hR : IsReady S) {x : P}
    (hx : x ∈ S) :
    readyDest W Fs Cr (S.image F.toLocal) (F.toLocal x) = F.toLocal '' readyDest W Fs Cr S x := by
  have hFs : ∀ y ∈ S, Fs (S.image F.toLocal) (F.toLocal y) = F.toLocal (Fs S y) :=
    fun y hy => hF F S y hV hR hy
  have hofl : ∀ y ∈ S,
      OnFinishLine Fs (S.image F.toLocal) (F.toLocal y) ↔ OnFinishLine Fs S y := by
    intro y hy
    unfold OnFinishLine
    rw [center_frame F hS, hFs y hy, frame_sameRay]
  have e1 : (∃ y ∈ S.image F.toLocal, InInt3 (S.image F.toLocal) y) ↔ ∃ y ∈ S, InInt3 S y := by
    simp only [Finset.exists_mem_image, inInt3_frame F hS]
  have e2 : (∃ y ∈ intPts (S.image F.toLocal), ¬ OnFinishLine Fs (S.image F.toLocal) y) ↔
      ∃ y ∈ intPts S, ¬ OnFinishLine Fs S y := by
    rw [intPts_frame F hS, Finset.exists_mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, fun h' => h ((hofl y (fc_int_mem hy).1).2 h')⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, fun h' => h ((hofl y (fc_int_mem hy).1).1 h')⟩⟩
  have hT : finishTarget Fs (S.image F.toLocal) (F.toLocal x) =
      F.toLocal (finishTarget Fs S x) := by
    unfold finishTarget
    rw [hFs x hx, antiFoot_frame F hS]
  have e3 : (F.toLocal x ∈ intPts (S.image F.toLocal) ∧
      ReachesFinish Fs (S.image F.toLocal) (F.toLocal x)) ↔
      (x ∈ intPts S ∧ ReachesFinish Fs S x) := by
    rw [intPts_frame F hS, (frame_injective F).mem_finset_image]
    apply and_congr Iff.rfl
    unfold ReachesFinish
    rw [hT, frame_segment, center_frame F hS]
    simp only [Set.forall_mem_image, Finset.forall_mem_image, (frame_injective F).ne_iff,
      frame_sameRay]
  unfold readyDest
  by_cases h1 : ∃ y ∈ S, InInt3 S y
  · rw [ite_eq_left (e1.2 h1), ite_eq_left h1]
    by_cases h' : InInt3 S x
    · rw [ite_eq_left ((inInt3_frame F hS x).2 h'), ite_eq_left h', antiFoot_frame F hS,
        Set.image_singleton]
    · rw [ite_eq_right (mt (inInt3_frame F hS x).1 h'), ite_eq_right h', Set.image_singleton]
  rw [ite_eq_right (mt e1.1 h1), ite_eq_right h1]
  by_cases h2 : ∃ y ∈ intPts S, ¬ OnFinishLine Fs S y
  · rw [ite_eq_left (e2.2 h2), ite_eq_left h2]
    by_cases h3 : x ∈ intPts S ∧ ReachesFinish Fs S x
    · rw [ite_eq_left (e3.2 h3), ite_eq_left h3, hT, Set.image_singleton]
    · rw [ite_eq_right (mt e3.1 h3), ite_eq_right h3, Set.image_singleton]
  rw [ite_eq_right (mt e2.1 h2), ite_eq_right h2, fd_waiting hW hC F hS hCo hV]

/-! ## Algorithm UCF -/

/-- Algorithm UCF commutes with every similarity frame: for `x ∈ S`, `genDest (F S) (F x) = F ''
genDest S x`, provided the walker, finish and critical-point rules commute with frames. Each test of
`genStep` (Regular, Pre-regular, Central, Half-disk, Co-radial, Valid and Ready, Valid and Waiting)
is frame-invariant and each procedure commutes with the frame ([Flocchini2017Uniform] §4.2, Remark
4.1.13). -/
theorem genDest_frame {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hW : WalkerEquivariant W) (hF : FinishEquivariant Fs) (hC : CritEquivariant Cr)
    (F : Frame) {S : Finset P} {x : P} (hx : x ∈ S) :
    genDest W Fs Cr (S.image F.toLocal) (F.toLocal x) = F.toLocal '' genDest W Fs Cr S x := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have hstep : genStep W Fs Cr (S.image F.toLocal) (F.toLocal x) =
      F.toLocal '' genStep W Fs Cr S x := by
    unfold genStep
    by_cases h1 : IsRegular S
    · rw [ite_eq_left ((isRegular_frame F S).2 h1), ite_eq_left h1, Set.image_singleton]
    rw [ite_eq_right (mt (isRegular_frame F S).1 h1), ite_eq_right h1]
    by_cases h2 : IsPreRegular S
    · rw [ite_eq_left ((isPreRegular_frame F S).2 h2), ite_eq_left h2, matchDest_frame F hx]
    rw [ite_eq_right (mt (isPreRegular_frame F S).1 h2), ite_eq_right h2]
    by_cases h3 : IsCentral S
    · rw [ite_eq_left ((isCentral_frame F hS).2 h3), ite_eq_left h3, centralDest_frame F hS]
    rw [ite_eq_right (mt (isCentral_frame F hS).1 h3), ite_eq_right h3]
    by_cases h4 : IsHalfDisk S
    · rw [ite_eq_left ((isHalfDisk_frame F hS).2 h4), ite_eq_left h4, halfDiskDest_frame F hS]
    rw [ite_eq_right (mt (isHalfDisk_frame F hS).1 h4), ite_eq_right h4]
    by_cases h5 : IsCoRadial S
    · rw [ite_eq_left ((isCoRadial_frame F hS).2 h5), ite_eq_left h5, coRadialDest_frame F hS]
    rw [ite_eq_right (mt (isCoRadial_frame F hS).1 h5), ite_eq_right h5]
    have eR : (IsValid (S.image F.toLocal) ∧ IsReady (S.image F.toLocal)) ↔
        (IsValid S ∧ IsReady S) := and_congr (isValid_frame F hS) (isReady_frame F hS h5)
    by_cases h6 : IsValid S ∧ IsReady S
    · rw [ite_eq_left (eR.2 h6), ite_eq_left h6, fd_ready hW hF hC F hS h5 h6.1 h6.2 hx]
    rw [ite_eq_right (mt eR.1 h6), ite_eq_right h6]
    have eW : (IsValid (S.image F.toLocal) ∧ IsWaiting (S.image F.toLocal)) ↔
        (IsValid S ∧ IsWaiting S) := and_congr (isValid_frame F hS) (isWaiting_frame F hS h5)
    by_cases h7 : IsValid S ∧ IsWaiting S
    · rw [ite_eq_left (eW.2 h7), ite_eq_left h7, fd_waiting hW hC F hS h5 h7.1]
    rw [ite_eq_right (mt eW.1 h7), ite_eq_right h7, fd_moveAll hC F hS h5]
  unfold genDest
  rw [hstep, fd_orStay]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

