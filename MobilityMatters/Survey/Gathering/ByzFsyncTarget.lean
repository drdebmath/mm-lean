module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Byzantine FSYNC gathering: the robust target (definitions and equivariance)

Subtask of hub task #444 (`gathering/byzantine_fsync`, [Agmon2006Fault] FSYNC, at most one
Byzantine robot).  The program of every robot goes to `byzTarget` of the multiset of positions it
sees (strong multiplicity, its own frame).  This file holds the definitions and the frame
equivariance of the target; `ByzFsyncNonempty.lean` and `ByzFsyncSafe.lean` hold the geometry
used by the row proof (`Rows/ByzantineFsync.lean`).

* `safeSet m` is the **Thales set** (points that see every pair of robots at a non-acute angle)
  for three robots, and the **robust hull** (the intersection of the convex hulls of the
  multiset with one robot removed) for any other number of robots;
* `byzTarget m` is the point of `safeSet m` nearest to the centroid of `m`.

[Agmon2006Fault], §5, pp. 76–81, provides the gathering context.

| statement | Lean name | status |
|---|---|---|
| a robot computing the target in its frame aims at the global target | `byzTarget_equivariant` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.ByzFsyncTarget

open MobilityMatters.Plane

noncomputable section

open Classical

/-- The centroid of a multiset of points (junk `0` for the empty multiset). -/
def centroidM (m : Multiset P) : P := ((m.card : ℝ)⁻¹) • m.sum

/-- The point of `K` nearest to `c`, when `K` has a nearest point to `c`; `c` otherwise. -/
def nearestIn (K : Set P) (c : P) : P :=
  if h : ∃ g ∈ K, ∀ y ∈ K, dist c g ≤ dist c y then Classical.choose h else c

/-- **The Thales set** of a multiset: the points that see every pair of robots (two
distinct elements of the multiset, possibly at the same point) at a non-acute angle,
`⟪a - g, b - g⟫ ≤ 0`; the intersection of the closed discs on the diameters `[a, b]`. -/
def thalesSet (m : Multiset P) : Set P :=
  {g | ∀ a ∈ m, ∀ b ∈ m.erase a, inner ℝ (a - g) (b - g) ≤ 0}

/-- **The robust hull** of a multiset: the points in the convex hull of the multiset with any
one robot removed. -/
def robustHull (m : Multiset P) : Set P :=
  ⋂ a ∈ m, convexHull ℝ {x | x ∈ m.erase a}

/-- The safe set: the Thales set for three robots, the robust hull otherwise. -/
def safeSet (m : Multiset P) : Set P :=
  if m.card = 3 then thalesSet m else robustHull m

/-- **The target** of every robot: the point of the safe set nearest to the centroid. -/
def byzTarget (m : Multiset P) : P := nearestIn (safeSet m) (centroidM m)

def localLinear (F : Frame) : P →ₗ[ℝ] P := F.scale • F.R.toEuclideanLin

private theorem local_eq (F : Frame) (x : P) :
    F.toLocal x = localLinear F (x - F.origin) := rfl

private theorem local_sub (F : Frame) (x y : P) :
    F.toLocal x - F.toLocal y = localLinear F (x - y) := by
  simp only [local_eq, ← map_sub]
  congr 1
  abel

def localAffine (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := localLinear F
  map_vadd' p v := by
    change F.toLocal (v + p) = localLinear F v + F.toLocal p
    simp only [local_eq, ← map_add]
    rw [add_sub_assoc]

private theorem local_injective (F : Frame) : Function.Injective F.toLocal :=
  (show Function.LeftInverse F.toGlobal F.toLocal from F.toGlobal_toLocal).injective

private theorem rotation_inner (F : Frame) (x y : P) :
    inner ℝ (F.R.toEuclideanLin x) (F.R.toEuclideanLin y) = inner ℝ x y := by
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Real.inner_apply]
  change dotProduct (F.R.mulVec x.ofLp) (F.R.mulVec y.ofLp) = dotProduct x.ofLp y.ofLp
  rw [← Matrix.dotProduct_transpose_mulVec, F.rot_rot_transpose, dotProduct_comm]

private theorem local_inner (F : Frame) (a b g : P) :
    inner ℝ (F.toLocal a - F.toLocal g) (F.toLocal b - F.toLocal g) =
      F.scale ^ 2 * inner ℝ (a - g) (b - g) := by
  simp only [local_sub, localLinear, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, rotation_inner, pow_two, mul_assoc]

private theorem local_dist (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  simp only [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg F.scale_pos.le (norm_nonneg _))).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (x - y)]
  exact local_inner F x x y

private theorem local_sum (F : Frame) (m : Multiset P) :
    (m.map F.toLocal).sum = localLinear F m.sum - (m.card : ℝ) • localLinear F F.origin := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, local_eq F a, map_sub, map_add, add_smul, one_smul, ih]
    abel

private theorem local_centroid (F : Frame) (m : Multiset P) (hm : m ≠ 0) :
    centroidM (m.map F.toLocal) = F.toLocal (centroidM m) := by
  have hc : (m.card : ℝ) ≠ 0 := by exact_mod_cast (Multiset.card_pos.mpr hm).ne'
  simp only [centroidM, Multiset.card_map, local_sum, local_eq, map_sub, map_smul, smul_sub,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem local_thales_mem (F : Frame) (m : Multiset P) (g : P) :
    F.toLocal g ∈ thalesSet (m.map F.toLocal) ↔ g ∈ thalesSet m := by
  have hinner (a b : P) :
      inner ℝ (F.toLocal a - F.toLocal g) (F.toLocal b - F.toLocal g) ≤ 0 ↔
        inner ℝ (a - g) (b - g) ≤ 0 := by
    rw [local_inner]
    conv_lhs => rw [← mul_zero (F.scale ^ 2)]
    exact mul_le_mul_iff_right₀ (pow_pos F.scale_pos 2)
  constructor
  · intro h a ha b hb
    apply (hinner a b).mp
    apply h (F.toLocal a) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩) (F.toLocal b)
    rw [← Multiset.map_erase _ (local_injective F)]
    exact Multiset.mem_map.mpr ⟨b, hb, rfl⟩
  · intro h aLocal haLocal bLocal hbLocal
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp haLocal
    rw [← Multiset.map_erase _ (local_injective F)] at hbLocal
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hbLocal
    exact (hinner a b).mpr (h a ha b hb)

private theorem local_erase_hull_mem (F : Frame) (m : Multiset P) (a g : P) :
    F.toLocal g ∈ convexHull ℝ {x | x ∈ (m.map F.toLocal).erase (F.toLocal a)} ↔
      g ∈ convexHull ℝ {x | x ∈ m.erase a} := by
  have hs : {x | x ∈ (m.map F.toLocal).erase (F.toLocal a)} =
      F.toLocal '' {x | x ∈ m.erase a} := by
    rw [← Multiset.map_erase _ (local_injective F)]
    ext x
    exact Multiset.mem_map
  have hh := (localAffine F).image_convexHull {x | x ∈ m.erase a}
  change F.toLocal '' convexHull ℝ {x | x ∈ m.erase a} =
    convexHull ℝ (F.toLocal '' {x | x ∈ m.erase a}) at hh
  rw [hs, ← hh]
  exact ⟨fun ⟨x, hx, heq⟩ => (local_injective F heq) ▸ hx, fun hg => ⟨g, hg, rfl⟩⟩

private theorem local_robust_mem (F : Frame) (m : Multiset P) (g : P) :
    F.toLocal g ∈ robustHull (m.map F.toLocal) ↔ g ∈ robustHull m := by
  simp only [robustHull, Set.mem_iInter]
  constructor
  · intro h a ha
    exact (local_erase_hull_mem F m a g).mp (h _ (Multiset.mem_map.mpr ⟨a, ha, rfl⟩))
  · intro h aLocal haLocal
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp haLocal
    exact (local_erase_hull_mem F m a g).mpr (h a ha)

private theorem local_safe_mem (F : Frame) (m : Multiset P) (g : P) :
    F.toLocal g ∈ safeSet (m.map F.toLocal) ↔ g ∈ safeSet m := by
  by_cases h : m.card = 3
  · simpa only [safeSet, Multiset.card_map, ite_eq_left h] using local_thales_mem F m g
  · simpa only [safeSet, Multiset.card_map, ite_eq_right h] using local_robust_mem F m g

private theorem thales_disc (a b g : P) :
    inner ℝ (a - g) (b - g) ≤ 0 ↔
      g ∈ Metric.closedBall (midpoint a b) (‖a - b‖ / 2) := by
  have hmid : midpoint a b - g = (1 / 2 : ℝ) • ((a - g) + (b - g)) := by
    unfold Plane.midpoint
    module
  have hab : a - b = (a - g) - (b - g) := by abel
  rw [Metric.mem_closedBall, dist_comm g, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖a - b‖ / 2),
    hmid, hab, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, norm_add_sq_real]
  simp only [div_pow, norm_sub_sq_real (a - g) (b - g)]
  constructor <;> intro h <;> linarith

private theorem convex_safe (m : Multiset P) : Convex ℝ (safeSet m) := by
  unfold safeSet
  split
  · have h : thalesSet m =
        ⋂ a ∈ m, ⋂ b ∈ m.erase a, Metric.closedBall (midpoint a b) (‖a - b‖ / 2) := by
      ext g
      simp only [thalesSet, Set.mem_ofPred_eq, Set.mem_iInter, ← thales_disc]
    rw [h]
    exact convex_iInter fun a => convex_iInter fun _ => convex_iInter fun b =>
      convex_iInter fun _ => convex_closedBall (midpoint a b) (‖a - b‖ / 2)
  · exact convex_iInter fun _ => convex_iInter fun _ => convex_convexHull ℝ _

private theorem nearest_unique {K : Set P} (hK : Convex ℝ K) {c x y : P}
    (hx : x ∈ K ∧ ∀ z ∈ K, dist c x ≤ dist c z)
    (hy : y ∈ K ∧ ∀ z ∈ K, dist c y ≤ dist c z) : x = y := by
  by_contra hxy
  have hmid : midpoint x y ∈ K := by
    unfold Plane.midpoint
    rw [smul_add]
    exact hK hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have heq : ‖c - x‖ = ‖c - y‖ := by
    simpa only [dist_eq_norm] using le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hne : c - x ≠ c - y := fun h => hxy (sub_right_injective h)
  have hlt := (norm_midpoint_lt_iff heq).mpr hne
  have hdiff : c - midpoint x y = (1 / 2 : ℝ) • ((c - x) + (c - y)) := by
    unfold Plane.midpoint
    module
  rw [← hdiff, ← dist_eq_norm, ← dist_eq_norm] at hlt
  exact (not_lt_of_ge (hx.2 _ hmid)) hlt

private theorem local_nearest (F : Frame) (m : Multiset P) (c : P) :
    nearestIn (safeSet (m.map F.toLocal)) (F.toLocal c) =
      F.toLocal (nearestIn (safeSet m) c) := by
  let K := safeSet m
  let K' := safeSet (m.map F.toLocal)
  have hdist (x y : P) :
      dist (F.toLocal c) (F.toLocal x) ≤ dist (F.toLocal c) (F.toLocal y) ↔
        dist c x ≤ dist c y := by
    rw [local_dist, local_dist, mul_le_mul_iff_right₀ F.scale_pos]
  have hnear (g : P) :
      (F.toLocal g ∈ K' ∧ ∀ y ∈ K', dist (F.toLocal c) (F.toLocal g) ≤ dist (F.toLocal c) y) ↔
        (g ∈ K ∧ ∀ y ∈ K, dist c g ≤ dist c y) := by
    constructor
    · intro h
      refine ⟨(local_safe_mem F m g).mp h.1, fun y hy => ?_⟩
      exact (hdist g y).mp (h.2 _ ((local_safe_mem F m y).mpr hy))
    · intro h
      refine ⟨(local_safe_mem F m g).mpr h.1, fun y hy => ?_⟩
      rw [← F.toLocal_toGlobal y] at hy ⊢
      exact (hdist g (F.toGlobal y)).mpr (h.2 _ ((local_safe_mem F m _).mp hy))
  have hexists :
      (∃ g ∈ K', ∀ y ∈ K', dist (F.toLocal c) g ≤ dist (F.toLocal c) y) ↔
        (∃ g ∈ K, ∀ y ∈ K, dist c g ≤ dist c y) := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨F.toGlobal g, (hnear _).mp (by simpa only [F.toLocal_toGlobal] using hg)⟩
    · rintro ⟨g, hg⟩
      exact ⟨F.toLocal g, (hnear g).mpr hg⟩
  change nearestIn K' (F.toLocal c) = F.toLocal (nearestIn K c)
  by_cases h : ∃ g ∈ K, ∀ y ∈ K, dist c g ≤ dist c y
  · have h' := hexists.mpr h
    simp only [nearestIn, dite_eq_left h', dite_eq_left h]
    exact nearest_unique (convex_safe _) (Classical.choose_spec h')
      ((hnear _).mpr (Classical.choose_spec h))
  · simp only [nearestIn, dite_eq_right h, dite_eq_right (mt hexists.mp h)]

/-- **Equivariance**: a robot that computes the target in its own frame aims at the global
target, for every frame (every similarity, reflections included). -/
theorem byzTarget_equivariant (F : Frame) (m : Multiset P) (hm : m ≠ 0) :
    F.toGlobal (byzTarget (m.map F.toLocal)) = byzTarget m := by
  rw [byzTarget, byzTarget, local_centroid F m hm, local_nearest, F.toGlobal_toLocal]

end

end MobilityMatters.Survey.Gathering.ByzFsyncTarget
