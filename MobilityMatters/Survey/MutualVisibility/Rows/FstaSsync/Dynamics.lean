module

public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.PairSafety

@[expose] public section

/-!
# Geometric dynamics of the perpendicular rule (trajectory reaches terminating mutual visibility)

Hub task #1908 (subtask of #1860).  Pure plane geometry: a fair sequence of
`PerpendicularRound`s from an injective start meets `GoalTerminating`.  The proof follows the
design approved in the notes of #1860: the nearest robot on every ray is visible
(`opaque_rays_represented`), rounds keep the robots apart (`pair_displacement_bound`), never
create collinear triples (`perpendicular_round_collinear_subset`), destroy one whenever a robot
moves (`perpendicular_round_breaks_triple`), and fairness makes the count reach zero
(`perpendicular_trajectory_terminates`).

| Source | Lean declaration | Status |
| --- | --- | --- |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `opaque_rays_represented` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `collinear_triples_nonempty_iff` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `sees_of_no_collinear_triples` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicular_round_preserves_orientation` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicular_round_collinear_subset` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicular_round_breaks_triple` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicular_trajectory_terminates` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `perpendicular_trajectory_goal` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- Two points `x y : P` of the Euclidean plane are equal when their coordinates at `0` and `1` agree. -/
theorem pt_ext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k; fin_cases k <;> simp [h0, h1]

/-- If `z` lies on the affine line through `x` and `y`, at `z = x + θ • (y - x)` for some `θ : ℝ`, then the vectors `y - x` and `z - x` are parallel, so their `moveCross` is `0`. -/
theorem cross_zero_of_eq {x y z : P} {θ : ℝ} (hz : z = x + θ • (y - x)) :
    moveCross (y - x) (z - x) = 0 := by
  subst hz; simp [moveCross]; ring

/-- If `z` lies on the affine line through `x` and `y`, at `z = x + θ • (y - x)` for some `θ : ℝ`, then the vectors from `z` to `x` and from `z` to `y` are parallel, so `moveCross (x - z) (y - z) = 0`. -/
theorem cross_zero_of_eq' {x y z : P} {θ : ℝ} (hz : z = x + θ • (y - x)) :
    moveCross (x - z) (y - z) = 0 := by
  subst hz; simp [moveCross]; ring

/-- A point `z` in the open segment between `x` and `y` is a strict convex combination of them: for some `θ : ℝ` with `0 < θ` and `θ < 1`, `z = x + θ • (y - x)`. -/
theorem mem_openSegment_param {x y z : P} (h : z ∈ openSegment ℝ x y) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ z = x + θ • (y - x) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, rfl⟩

/-- Conversely, a strict convex combination `z = x + θ • (y - x)` with `0 < θ` and `θ < 1` lies in the open segment between `x` and `y`. -/
theorem openSegment_of_param {x y z : P} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hz : z = x + θ • (y - x)) : z ∈ openSegment ℝ x y := by
  rw [openSegment_eq_image']
  exact ⟨θ, ⟨h0, h1⟩, hz.symm⟩

/-- Three distinct collinear points: one lies strictly between the other two. -/
theorem collinear_middle {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : moveCross (q - p) (r - p) = 0) :
    p ∈ openSegment ℝ q r ∨ q ∈ openSegment ℝ p r ∨ r ∈ openSegment ℝ p q := by
  set u0 := q 0 - p 0
  set u1 := q 1 - p 1
  have hu : 0 < u0 ^ 2 + u1 ^ 2 := by
    by_contra hle
    have h0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have h1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    exact hpq (pt_ext (by simp [u0] at h0; linarith) (by simp [u1] at h1; linarith))
  have hc : u0 * (r 1 - p 1) - u1 * (r 0 - p 0) = 0 := by simpa [moveCross] using h
  set μ := ((r 0 - p 0) * u0 + (r 1 - p 1) * u1) / (u0 ^ 2 + u1 ^ 2) with hμ
  have hr0 : r 0 = p 0 + μ * u0 := by
    rw [hμ]; field_simp; linear_combination (-u1) * hc
  have hr1 : r 1 = p 1 + μ * u1 := by
    rw [hμ]; field_simp; linear_combination u0 * hc
  have hrμ : r = p + μ • (q - p) := pt_ext (by simp [hr0, u0]) (by simp [hr1, u1])
  have hμ0 : μ ≠ 0 := by
    intro h0; apply hpr; rw [hrμ, h0]; simp
  have hμ1 : μ ≠ 1 := by
    intro h1; apply hqr; rw [hrμ, h1]; simp
  rcases lt_or_gt_of_ne hμ0 with hneg | hpos
  · left
    refine openSegment_of_param (θ := 1 / (1 - μ)) (by apply div_pos <;> linarith)
      (by rw [div_lt_one (by linarith)]; linarith) ?_
    have hne : (1 - μ) ≠ 0 := by intro h; linarith
    refine pt_ext ?_ ?_
    · simp [hr0, u0]; field_simp; ring
    · simp [hr1, u1]; field_simp; ring
  · rcases lt_or_gt_of_ne hμ1 with hlt | hgt
    · right; right
      exact openSegment_of_param hpos hlt hrμ
    · right; left
      refine openSegment_of_param (θ := 1 / μ) (by positivity)
        (by rw [div_lt_one (by linarith)]; linarith) ?_
      refine pt_ext ?_ ?_
      · simp [hr0, u0]; field_simp; ring
      · simp [hr1, u1]; field_simp; ring

/-- The first robot on each occupied ray is visible to the observer. -/
theorem opaque_rays_represented {n : ℕ} {c : Config n} (hc : Function.Injective c) :
    RaysRepresented c := by
  intro i j hij
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun l => l ≠ i ∧ c l ∈ segment ℝ (c i) (c j))
  have hjS : j ∈ S := by simp [S, hij.symm, right_mem_segment]
  obtain ⟨l, hlS, hmin⟩ := Finset.exists_min_image S (fun l => dist (c l) (c i)) ⟨j, hjS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hlS
  obtain ⟨hli, hlseg⟩ := hlS
  rw [segment_eq_image'] at hlseg
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hlseg
  have hpos : 0 < dist (c l) (c i) := dist_pos.mpr (hc.ne hli)
  have hs0' : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hs; simp at hs; rw [hs] at hpos; simp at hpos
  refine ⟨c l, ⟨l, ?_, rfl⟩, s, hs0', hs1, hs.symm⟩
  intro m hmi hml hm
  obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_param hm
  have hmseg : c m ∈ segment ℝ (c i) (c j) := by
    have hsub : segment ℝ (c i) (c l) ⊆ segment ℝ (c i) (c j) :=
      (convex_segment (c i) (c j)).segment_subset (left_mem_segment ℝ _ _)
        (by rw [segment_eq_image']; exact ⟨s, ⟨hs0, hs1⟩, hs⟩)
    exact hsub (openSegment_subset_segment ℝ _ _ hm)
  have hmS : m ∈ S := by simp [S, hmi, hmseg]
  have hle := hmin m hmS
  have hdm : dist (c m) (c i) = r * dist (c l) (c i) := by
    rw [hr, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
      dist_eq_norm]
  rw [hdm] at hle
  nlinarith

/-- A collinear triple exists exactly when some observer sees an opposite pair. -/
theorem collinear_triples_nonempty_iff {n : ℕ} {c : Config n}
    (hc : Function.Injective c) :
    (CollinearTriples c).Nonempty ↔ ∃ i, CanMove (opaqueViewPoints c i) (c i) := by
  have hrays := opaque_rays_represented hc
  constructor
  · rintro ⟨⟨i, j, k⟩, hij, hik, hjk, hx⟩
    simp only at hij hik hjk hx
    have hmid : ∀ m x y : Fin n, m ≠ x → m ≠ y → x ≠ y → c m ∈ openSegment ℝ (c x) (c y) →
        ∃ i, CanMove (opaqueViewPoints c i) (c i) := by
      intro m x y hmx hmy hxy hm
      obtain ⟨θ, hθ0, hθ1, hθ⟩ := mem_openSegment_param hm
      obtain ⟨a, ha, s, hs0, hs1, has⟩ := hrays m x hmx
      obtain ⟨b, hb, t, ht0, ht1, hbt⟩ := hrays m y hmy
      refine ⟨m, a, ha, b, hb, ?_, ?_⟩
      · intro hab
        apply hc.ne hxy
        have e0 := congrArg (fun z : P => z 0) hab
        have e1 := congrArg (fun z : P => z 1) hab
        simp only [has, hbt, hθ] at e0 e1
        simp at e0 e1
        have hS : 0 < s * θ + t * (1 - θ) := by nlinarith
        refine pt_ext ?_ ?_
        · have : (s * θ + t * (1 - θ)) * (c y 0 - c x 0) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h <;> [linarith; linarith]
        · have : (s * θ + t * (1 - θ)) * (c y 1 - c x 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h <;> [linarith; linarith]
      · have hS : 0 < s * θ + t * (1 - θ) := by nlinarith
        refine openSegment_of_param (θ := s * θ / (s * θ + t * (1 - θ)))
          (by positivity) (by rw [div_lt_one hS]; nlinarith) ?_
        have hφ : s * θ / (s * θ + t * (1 - θ)) * (s * θ + t * (1 - θ)) = s * θ :=
          div_mul_cancel₀ _ hS.ne'
        refine pt_ext ?_ ?_
        · rw [has, hbt, hθ]; simp; linear_combination (c x 0 - c y 0) * hφ
        · rw [has, hbt, hθ]; simp; linear_combination (c x 1 - c y 1) * hφ
    rcases collinear_middle (hc.ne hij) (hc.ne hik) (hc.ne hjk) hx with h | h | h
    · exact hmid i j k hij hik hjk h
    · exact hmid j i k (Ne.symm hij) hjk hik h
    · exact hmid k i j (Ne.symm hik) (Ne.symm hjk) hij h
  · rintro ⟨i, a, ⟨ja, -, rfl⟩, b, ⟨jb, -, rfl⟩, hab, hi⟩
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := mem_openSegment_param hi
    refine ⟨(i, ja, jb), ?_, ?_, fun h => hab (congrArg c h), cross_zero_of_eq' hθ⟩
    · intro h
      simp only at h
      rw [← h] at hab hθ
      apply hab
      have e0 := congrArg (fun z : P => z 0) hθ
      have e1 := congrArg (fun z : P => z 1) hθ
      simp at e0 e1
      refine pt_ext ?_ ?_
      · rcases e0 with h | h <;> [linarith; linarith]
      · rcases e1 with h | h <;> [linarith; linarith]
    · intro h
      simp only at h
      rw [← h] at hab hθ
      apply hab
      have e0 := congrArg (fun z : P => z 0) hθ
      have e1 := congrArg (fun z : P => z 1) hθ
      simp at e0 e1
      refine pt_ext ?_ ?_
      · rcases mul_eq_zero.1 (show (1 - θ) * (c i 0 - c ja 0) = 0 by linarith) with h | h <;>
          [linarith; linarith]
      · rcases mul_eq_zero.1 (show (1 - θ) * (c i 1 - c ja 1) = 0 by linarith) with h | h <;>
          [linarith; linarith]

/-- Distinct robots without collinear triples see each other. -/
theorem sees_of_no_collinear_triples {n : ℕ} {c : Config n}
    (_hc : Function.Injective c) (h : CollinearTriples c = ∅) :
    ∀ i j, i ≠ j → SeesOpaque c i j := by
  intro i j hij l hli hlj hl
  obtain ⟨θ, -, -, hθ⟩ := mem_openSegment_param hl
  have hx : (i, j, l) ∈ CollinearTriples c :=
    ⟨hij, Ne.symm hli, Ne.symm hlj, cross_zero_of_eq hθ⟩
  rw [h] at hx
  exact hx

/-- `moveCross` distributes over addition in each argument: the cross product of sums expands into the four cross products of the summands. -/
lemma tri_cross_add (x y z w : P) :
    moveCross (x + y) (z + w) = moveCross x z + moveCross x w + moveCross y z + moveCross y w := by
  unfold moveCross; simp only [PiLp.add_apply]; ring

/-- `moveCross` is bilinear: scaling its first argument by `s` and its second by `t` scales the cross product by `s * t`. -/
lemma tri_cross_smul (s t : ℝ) (x y : P) :
    moveCross (s • x) (t • y) = s * t * moveCross x y := by
  unfold moveCross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- The squared Euclidean norm of a point `x : P` is the sum of the squares of its coordinates at `0` and `1`. -/
lemma tri_norm_sq (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The two-dimensional cross product is bounded by the product of the norms: `|moveCross x y| ≤ ‖x‖ * ‖y‖`, the triangle bound for the signed area. -/
lemma tri_cross_abs_le (x y : P) : |moveCross x y| ≤ ‖x‖ * ‖y‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, tri_norm_sq, tri_norm_sq]
  unfold moveCross
  nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1)]

/-- A nonzero cross product `moveCross (c j - c i) (c k - c i)` at the observer `i` forces `i ≠ j` and `i ≠ k`: if `i` coincided with `j` or `k`, one of the vectors would be `0` and the cross product would vanish. -/
lemma tri_ne_of_cross {n : ℕ} {c : Config n} {i j k : Fin n}
    (h : moveCross (c j - c i) (c k - c i) ≠ 0) : i ≠ j ∧ i ≠ k := by
  constructor
  · rintro rfl; apply h; unfold moveCross; simp
  · rintro rfl; apply h; unfold moveCross; simp

/-- In a `PerpendicularRound` from `c` to `d` with active set `A`, given `RaysRepresented c` and a non-collinear triple at `i`, the displacement `‖d i - c i‖` of robot `i` is at most `|moveCross (c j - c i) (c k - c i)| / (32 * ‖c j - c i‖)` and at most `|moveCross (c j - c i) (c k - c i)| / (32 * ‖c k - c i‖)`. If `i ∉ A`, then `d i = c i` and both bounds hold trivially. -/
lemma tri_vertex {n : ℕ} {A : Set (Fin n)} {c d : Config n} (hrays : RaysRepresented c)
    (hr : PerpendicularRound A c d) (i j k : Fin n)
    (h : moveCross (c j - c i) (c k - c i) ≠ 0) :
    ‖d i - c i‖ * 32 * ‖c j - c i‖ ≤ |moveCross (c j - c i) (c k - c i)| ∧
    ‖d i - c i‖ * 32 * ‖c k - c i‖ ≤ |moveCross (c j - c i) (c k - c i)| := by
  by_cases hi : i ∈ A
  · obtain ⟨hij, hik⟩ := tri_ne_of_cross h
    obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hrays i j hij
    obtain ⟨b, hb, t, ht, ht1, rfl⟩ := hrays i k hik
    have hcr := tri_cross_smul s t (c j - c i) (c k - c i)
    have key := (hr.1 i hi).2.2.2 _ ha _ hb (by
      rw [add_sub_cancel_left, add_sub_cancel_left, hcr]
      exact mul_ne_zero (mul_ne_zero hs.ne' ht.ne') h)
    simp only [dist_eq_norm, add_sub_cancel_left, hcr, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hs, abs_of_pos ht] at key
    set X := |moveCross (c j - c i) (c k - c i)|
    set δ := ‖d i - c i‖
    have hδ : 0 ≤ δ := norm_nonneg _
    have hX : 0 ≤ X := abs_nonneg _
    have m1 := le_max_left (s * ‖c j - c i‖) (t * ‖c k - c i‖)
    have m2 := le_max_right (s * ‖c j - c i‖) (t * ‖c k - c i‖)
    constructor
    · have : s * (δ * 32 * ‖c j - c i‖) ≤ s * X := by
        nlinarith [mul_le_mul_of_nonneg_left m1 (by positivity : (0:ℝ) ≤ δ * 32),
          mul_le_mul_of_nonneg_left ht1 (by positivity : (0:ℝ) ≤ s * X)]
      exact le_of_mul_le_mul_left this hs
    · have : t * (δ * 32 * ‖c k - c i‖) ≤ t * X := by
        nlinarith [mul_le_mul_of_nonneg_left m2 (by positivity : (0:ℝ) ≤ δ * 32),
          mul_le_mul_of_nonneg_left hs1 (by positivity : (0:ℝ) ≤ t * X)]
      exact le_of_mul_le_mul_left this ht
  · rw [hr.2 i hi, sub_self, norm_zero]
    constructor <;> simp

/-- If `X ≠ 0` and the perturbation `a + b + c` is strictly smaller in absolute value than `|X|`, then `X + a + b + c` has the same sign as `X`, so `0 < X * (X + a + b + c)`. -/
lemma tri_final (X a b c : ℝ) (h : X ≠ 0) (hs : |a + b + c| < |X|) :
    0 < X * (X + a + b + c) := by
  have := abs_lt.mp hs
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [abs_of_neg hneg] at this
    exact mul_pos_of_neg_of_neg hneg (by linarith [this.2])
  · rw [abs_of_pos hpos] at this
    exact mul_pos hpos (by linarith [this.1])

set_option maxHeartbeats 400000 in
/-- A nonzero signed area keeps its sign through a round. -/
theorem perpendicular_round_preserves_orientation {n : ℕ}
    {A : Set (Fin n)} {c d : Config n} (hrays : RaysRepresented c)
    (hr : PerpendicularRound A c d) (i j k : Fin n)
    (h : moveCross (c j - c i) (c k - c i) ≠ 0) :
    0 < moveCross (c j - c i) (c k - c i) *
      moveCross (d j - d i) (d k - d i) := by
  have hj' : moveCross (c k - c j) (c i - c j) = moveCross (c j - c i) (c k - c i) := by
    unfold moveCross; simp only [PiLp.sub_apply]; ring
  have hk' : moveCross (c i - c k) (c j - c k) = moveCross (c j - c i) (c k - c i) := by
    unfold moveCross; simp only [PiLp.sub_apply]; ring
  obtain ⟨vi1, vi2⟩ := tri_vertex hrays hr i j k h
  obtain ⟨vj1, vj2⟩ := tri_vertex hrays hr j k i (by rw [hj']; exact h)
  obtain ⟨vk1, vk2⟩ := tri_vertex hrays hr k i j (by rw [hk']; exact h)
  rw [hj'] at vj1 vj2
  rw [hk'] at vk1 vk2
  set X := moveCross (c j - c i) (c k - c i) with hXdef
  set u := c j - c i
  set v := c k - c i
  set e1 := (d j - c j) - (d i - c i)
  set e2 := (d k - c k) - (d i - c i)
  have hdj : d j - d i = u + e1 := by simp only [u, e1]; abel
  have hdk : d k - d i = v + e2 := by simp only [v, e2]; abel
  rw [hdj, hdk, tri_cross_add]
  set δi := ‖d i - c i‖
  set δj := ‖d j - c j‖
  set δk := ‖d k - c k‖
  set Lj := ‖u‖
  set Lk := ‖v‖
  have hci : ‖c i - c j‖ = Lj := norm_sub_rev _ _
  have hck : ‖c i - c k‖ = Lk := norm_sub_rev _ _
  have hjk : ‖c j - c k‖ = ‖c k - c j‖ := norm_sub_rev _ _
  rw [hci] at vj2
  rw [hck] at vk1
  rw [hjk] at vk2
  set M := ‖c k - c j‖
  have hw : c k - c j = v - u := by simp only [u, v]; abel
  have t1 : M ≤ Lj + Lk := by
    have h' := norm_sub_le v u; rw [← hw] at h'; change M ≤ Lk + Lj at h'; linarith
  have t2 : Lk ≤ M + Lj := by
    have h' := norm_add_le (c k - c j) u
    have : (c k - c j) + u = v := by simp only [u, v]; abel
    rw [this] at h'; change Lk ≤ M + Lj at h'; linarith
  have t3 : Lj ≤ M + Lk := by
    have h' := norm_sub_le v (c k - c j)
    have : v - (c k - c j) = u := by simp only [u, v]; abel
    rw [this] at h'; change Lj ≤ Lk + M at h'; linarith
  have he1 : ‖e1‖ ≤ δj + δi := norm_sub_le _ _
  have he2 : ‖e2‖ ≤ δk + δi := norm_sub_le _ _
  have c1 : |moveCross u e2| ≤ Lj * ‖e2‖ := tri_cross_abs_le u e2
  have c2 : |moveCross e1 v| ≤ ‖e1‖ * Lk := tri_cross_abs_le e1 v
  have c3 := tri_cross_abs_le e1 e2
  have c0 : |X| ≤ Lj * Lk := tri_cross_abs_le u v
  have hδi : 0 ≤ δi := norm_nonneg _
  have hδj : 0 ≤ δj := norm_nonneg _
  have hδk : 0 ≤ δk := norm_nonneg _
  have hLj : 0 ≤ Lj := norm_nonneg _
  have hLk : 0 ≤ Lk := norm_nonneg _
  have hM : 0 ≤ M := norm_nonneg _
  have hXp : 0 < |X| := abs_pos.mpr h
  have hLjp : 0 < Lj := by
    rcases hLj.lt_or_eq with h' | h'
    · exact h'
    · exfalso; have := c0; rw [← h', zero_mul] at this; linarith
  have hLkp : 0 < Lk := by
    rcases hLk.lt_or_eq with h' | h'
    · exact h'
    · exfalso; have := c0; rw [← h', mul_zero] at this; linarith
  -- bound 1
  have b1 : |moveCross u e2| ≤ 3 * |X| / 32 := by
    have : Lj * ‖e2‖ ≤ Lj * (δk + δi) := mul_le_mul_of_nonneg_left he2 hLj
    nlinarith [mul_le_mul_of_nonneg_left t3 hδk]
  have b2 : |moveCross e1 v| ≤ 3 * |X| / 32 := by
    have : ‖e1‖ * Lk ≤ (δj + δi) * Lk := mul_le_mul_of_nonneg_right he1 hLk
    nlinarith [mul_le_mul_of_nonneg_left t2 hδj]
  have b3 : |moveCross e1 e2| ≤ |X| / 256 := by
    have ha : (δj + δi) * Lj ≤ |X| / 16 := by
      nlinarith [mul_le_mul_of_nonneg_left t3 hδj]
    have hb : (δk + δi) * Lk ≤ |X| / 16 := by
      nlinarith [mul_le_mul_of_nonneg_left t2 hδk]
    have hab : ((δj + δi) * (δk + δi)) * (Lj * Lk) ≤ |X| / 256 * (Lj * Lk) := by
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      have f := mul_le_mul_of_nonneg_left c0 (abs_nonneg X)
      calc ((δj + δi) * (δk + δi)) * (Lj * Lk) = (δj + δi) * Lj * ((δk + δi) * Lk) := by ring
        _ ≤ |X| / 16 * (|X| / 16) := hm
        _ = |X| * |X| / 256 := by ring
        _ ≤ |X| * (Lj * Lk) / 256 := by linarith
        _ = |X| / 256 * (Lj * Lk) := by ring
    have hab' := le_of_mul_le_mul_right hab (mul_pos hLjp hLkp)
    have : ‖e1‖ * ‖e2‖ ≤ (δj + δi) * (δk + δi) :=
      mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
    linarith
  have hsum : |moveCross u e2 + moveCross e1 v + moveCross e1 e2| < |X| := by
    calc _ ≤ |moveCross u e2 + moveCross e1 v| + |moveCross e1 e2| := abs_add_le _ _
      _ ≤ |moveCross u e2| + |moveCross e1 v| + |moveCross e1 e2| := by
          gcongr; exact abs_add_le _ _
      _ < |X| := by linarith
  exact tri_final X _ _ _ h hsum

/-- No collinear triple is created by a perpendicular round. -/
theorem perpendicular_round_collinear_subset {n : ℕ} {A : Set (Fin n)}
    {c d : Config n} (hrays : RaysRepresented c) (hr : PerpendicularRound A c d) :
    CollinearTriples d ⊆ CollinearTriples c := by
  rintro ⟨i, j, k⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_contra hne
  have := perpendicular_round_preserves_orientation hrays hr i j k hne
  simp only at h4
  rw [h4, mul_zero] at this
  exact lt_irrefl _ this

lemma rp_dist_sq_coord (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma rp_openSegment_coord {a b p : P} (h : p ∈ openSegment ℝ a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ p 0 = α * a 0 + β * b 0 ∧
      p 1 = α * a 1 + β * b 1 := by
  obtain ⟨α, β, ha, hb, hab, h⟩ := h
  refine ⟨α, β, ha, hb, hab, ?_, ?_⟩ <;> rw [← h] <;> simp

lemma rp_real_core (w0 w1 x0 y0 x1 y1 x2 y2 p1 q1 p2 q2 : ℝ)
    (hM : 0 < w0 ^ 2 + w1 ^ 2) (h1 : p1 ^ 2 + q1 ^ 2 ≤ w0 ^ 2 + w1 ^ 2)
    (h2 : p2 ^ 2 + q2 ^ 2 ≤ w0 ^ 2 + w1 ^ 2)
    (hu1 : x1 * w0 + y1 * w1 = x0 * w0 + y0 * w1) (hu2 : x2 * w0 + y2 * w1 = x0 * w0 + y0 * w1)
    (hv1 : -x1 * w1 + y1 * w0 < -x0 * w1 + y0 * w0)
    (hv2 : -x0 * w1 + y0 * w0 < -x2 * w1 + y2 * w0)
    (hb1 : p1 ^ 2 + q1 ^ 2 ≤ ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) / 1024)
    (hb2 : p2 ^ 2 + q2 ^ 2 ≤ ((x0 - x2) ^ 2 + (y0 - y2) ^ 2) / 1024)
    (hcol : ((x1 + p1) - (x0 + w0)) * ((y2 + q2) - (y0 + w1)) -
      ((y1 + q1) - (y0 + w1)) * ((x2 + p2) - (x0 + w0)) = 0) :
    p2 = w0 ∧ q2 = w1 := by
  have hD2 : 0 < (-x2 * w1 + y2 * w0) - (-x0 * w1 + y0 * w0) := by linarith
  have hD1 : 0 < (-x0 * w1 + y0 * w0) - (-x1 * w1 + y1 * w0) := by linarith
  have hid2 : (w0 ^ 2 + w1 ^ 2) * ((x0 - x2) ^ 2 + (y0 - y2) ^ 2) =
      ((x2 * w0 + y2 * w1) - (x0 * w0 + y0 * w1)) ^ 2 +
        ((-x2 * w1 + y2 * w0) - (-x0 * w1 + y0 * w0)) ^ 2 := by ring
  have hid1 : (w0 ^ 2 + w1 ^ 2) * ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) =
      ((x1 * w0 + y1 * w1) - (x0 * w0 + y0 * w1)) ^ 2 +
        ((-x1 * w1 + y1 * w0) - (-x0 * w1 + y0 * w0)) ^ 2 := by ring
  rw [hu2, sub_self] at hid2
  rw [hu1, sub_self] at hid1
  have hV2 : (-p2 * w1 + q2 * w0) ^ 2 ≤
      ((-x2 * w1 + y2 * w0) - (-x0 * w1 + y0 * w0)) ^ 2 / 1024 := by
    have e : (-p2 * w1 + q2 * w0) ^ 2 + (p2 * w0 + q2 * w1) ^ 2 =
        (w0 ^ 2 + w1 ^ 2) * (p2 ^ 2 + q2 ^ 2) := by ring
    have k := mul_le_mul_of_nonneg_left hb2 hM.le
    have k2 : (w0 ^ 2 + w1 ^ 2) * (((x0 - x2) ^ 2 + (y0 - y2) ^ 2) / 1024) =
        (w0 ^ 2 + w1 ^ 2) * ((x0 - x2) ^ 2 + (y0 - y2) ^ 2) / 1024 := by ring
    linarith [sq_nonneg (p2 * w0 + q2 * w1)]
  have hV1 : (-p1 * w1 + q1 * w0) ^ 2 ≤
      ((-x0 * w1 + y0 * w0) - (-x1 * w1 + y1 * w0)) ^ 2 / 1024 := by
    have e : (-p1 * w1 + q1 * w0) ^ 2 + (p1 * w0 + q1 * w1) ^ 2 =
        (w0 ^ 2 + w1 ^ 2) * (p1 ^ 2 + q1 ^ 2) := by ring
    have k := mul_le_mul_of_nonneg_left hb1 hM.le
    have k2 : (w0 ^ 2 + w1 ^ 2) * (((x0 - x1) ^ 2 + (y0 - y1) ^ 2) / 1024) =
        (w0 ^ 2 + w1 ^ 2) * ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) / 1024 := by ring
    have k3 : ((-x1 * w1 + y1 * w0) - (-x0 * w1 + y0 * w0)) ^ 2 =
        ((-x0 * w1 + y0 * w0) - (-x1 * w1 + y1 * w0)) ^ 2 := by ring
    linarith [sq_nonneg (p1 * w0 + q1 * w1)]
  set D1 := (-x0 * w1 + y0 * w0) - (-x1 * w1 + y1 * w0) with hD1def
  set D2 := (-x2 * w1 + y2 * w0) - (-x0 * w1 + y0 * w0) with hD2def
  set s1 := -D1 + (-p1 * w1 + q1 * w0) with hs1def
  set s2 := D2 + (-p2 * w1 + q2 * w0) with hs2def
  set a1 := p1 * w0 + q1 * w1 - (w0 ^ 2 + w1 ^ 2) with ha1def
  set a2 := p2 * w0 + q2 * w1 - (w0 ^ 2 + w1 ^ 2) with ha2def
  have hD1sq := mul_pos hD1 hD1
  have hD2sq := mul_pos hD2 hD2
  have hs1 : s1 < 0 := by
    rw [hs1def]
    by_contra hcon
    have k := mul_nonneg (by linarith : 0 ≤ (-p1 * w1 + q1 * w0) - D1)
      (by linarith : 0 ≤ (-p1 * w1 + q1 * w0) + D1)
    have e : ((-p1 * w1 + q1 * w0) - D1) * ((-p1 * w1 + q1 * w0) + D1) =
      (-p1 * w1 + q1 * w0) ^ 2 - D1 * D1 := by ring
    have e2 : D1 ^ 2 = D1 * D1 := by ring
    linarith
  have hs2 : 0 < s2 := by
    rw [hs2def]
    by_contra hcon
    have k := mul_nonneg (by linarith : 0 ≤ -(-p2 * w1 + q2 * w0) - D2)
      (by linarith : 0 ≤ -(-p2 * w1 + q2 * w0) + D2)
    have e : (-(-p2 * w1 + q2 * w0) - D2) * (-(-p2 * w1 + q2 * w0) + D2) =
      (-p2 * w1 + q2 * w0) ^ 2 - D2 * D2 := by ring
    have e2 : D2 ^ 2 = D2 * D2 := by ring
    linarith
  have ha1 : a1 ≤ 0 := by
    have e : (p1 - w0) ^ 2 + (q1 - w1) ^ 2 = (p1 ^ 2 + q1 ^ 2) - 2 * a1 - (w0 ^ 2 + w1 ^ 2) := by
      rw [ha1def]; ring
    linarith [sq_nonneg (p1 - w0), sq_nonneg (q1 - w1)]
  have ha2 : a2 ≤ 0 := by
    have e : (p2 - w0) ^ 2 + (q2 - w1) ^ 2 = (p2 ^ 2 + q2 ^ 2) - 2 * a2 - (w0 ^ 2 + w1 ^ 2) := by
      rw [ha2def]; ring
    linarith [sq_nonneg (p2 - w0), sq_nonneg (q2 - w1)]
  have hUX : (x1 + p1 - (x0 + w0)) * w0 + (y1 + q1 - (y0 + w1)) * w1 = a1 := by
    rw [ha1def]; linear_combination hu1
  have hUY : (x2 + p2 - (x0 + w0)) * w0 + (y2 + q2 - (y0 + w1)) * w1 = a2 := by
    rw [ha2def]; linear_combination hu2
  have hVX : -(x1 + p1 - (x0 + w0)) * w1 + (y1 + q1 - (y0 + w1)) * w0 = s1 := by
    rw [hs1def, hD1def]; ring
  have hVY : -(x2 + p2 - (x0 + w0)) * w1 + (y2 + q2 - (y0 + w1)) * w0 = s2 := by
    rw [hs2def, hD2def]; ring
  have hkey : a1 * s2 - s1 * a2 = 0 := by
    rw [← hUX, ← hUY, ← hVX, ← hVY]
    linear_combination (w0 ^ 2 + w1 ^ 2) * hcol
  have hp : s1 * a2 = 0 := by
    have k1 : s2 * a1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs2.le ha1
    have k2 := mul_nonneg_of_nonpos_of_nonpos hs1.le ha2
    have k3 : a1 * s2 = s2 * a1 := mul_comm _ _
    linarith
  have ha2z : a2 = 0 := (mul_eq_zero.mp hp).resolve_left hs1.ne
  have e : (p2 - w0) ^ 2 + (q2 - w1) ^ 2 = (p2 ^ 2 + q2 ^ 2) - 2 * a2 - (w0 ^ 2 + w1 ^ 2) := by
    rw [ha2def]; ring
  have hz : (p2 - w0) ^ 2 + (q2 - w1) ^ 2 = 0 := by
    have := sq_nonneg (p2 - w0); have := sq_nonneg (q2 - w1); linarith
  have hz1 : (p2 - w0) ^ 2 = 0 := by
    have := sq_nonneg (p2 - w0); have := sq_nonneg (q2 - w1); linarith
  have hz2 : (q2 - w1) ^ 2 = 0 := by
    have := sq_nonneg (p2 - w0); have := sq_nonneg (q2 - w1); linarith
  exact ⟨by linarith [pow_eq_zero_iff (n := 2) (a := p2 - w0) two_ne_zero |>.mp hz1],
    by linarith [pow_eq_zero_iff (n := 2) (a := q2 - w1) two_ne_zero |>.mp hz2]⟩

lemma rp_core {n : ℕ} {c d : Config n} (hb : PairDisplacementBound c d) (w0 w1 : ℝ)
    (hM : 0 < w0 ^ 2 + w1 ^ 2)
    (hmax : ∀ i, (d i 0 - c i 0) ^ 2 + (d i 1 - c i 1) ^ 2 ≤ w0 ^ 2 + w1 ^ 2)
    {r0 j1 j2 : Fin n}
    (hr0x : d r0 0 - c r0 0 = w0) (hr0y : d r0 1 - c r0 1 = w1)
    (hu1 : c j1 0 * w0 + c j1 1 * w1 = c r0 0 * w0 + c r0 1 * w1)
    (hu2 : c j2 0 * w0 + c j2 1 * w1 = c r0 0 * w0 + c r0 1 * w1)
    (hv1 : -c j1 0 * w1 + c j1 1 * w0 < -c r0 0 * w1 + c r0 1 * w0)
    (hv2 : -c r0 0 * w1 + c r0 1 * w0 < -c j2 0 * w1 + c j2 1 * w0)
    (hopt : ∀ i, d i 0 - c i 0 = w0 → d i 1 - c i 1 = w1 →
       c i 0 * w0 + c i 1 * w1 = c r0 0 * w0 + c r0 1 * w1 →
       -c i 0 * w1 + c i 1 * w0 ≤ -c r0 0 * w1 + c r0 1 * w0) :
    ∃ x ∈ CollinearTriples c, x ∉ CollinearTriples d := by
  have sqb : ∀ i j, i ≠ j → (d i 0 - c i 0) ^ 2 + (d i 1 - c i 1) ^ 2 ≤
      ((c j 0 - c i 0) ^ 2 + (c j 1 - c i 1) ^ 2) / 1024 := by
    intro i j hij
    have h := pow_le_pow_left₀ dist_nonneg (hb i j hij) 2
    rw [div_pow, rp_dist_sq_coord, rp_dist_sq_coord] at h
    norm_num at h ⊢
    linarith
  have h01 : r0 ≠ j1 := by rintro rfl; linarith
  have h02 : r0 ≠ j2 := by rintro rfl; linarith
  have h12 : j1 ≠ j2 := by rintro rfl; linarith
  refine ⟨(r0, j1, j2), ⟨h01, h02, h12, ?_⟩, ?_⟩
  · show moveCross (c j1 - c r0) (c j2 - c r0) = 0
    simp only [moveCross, PiLp.sub_apply]
    have e : (w0 ^ 2 + w1 ^ 2) * ((c j1 0 - c r0 0) * (c j2 1 - c r0 1) -
        (c j1 1 - c r0 1) * (c j2 0 - c r0 0)) = 0 := by
      linear_combination (-(c j2 0 - c r0 0) * w1 + (c j2 1 - c r0 1) * w0) * hu1 -
        (-(c j1 0 - c r0 0) * w1 + (c j1 1 - c r0 1) * w0) * hu2
    exact (mul_eq_zero.mp e).resolve_left hM.ne'
  · rintro ⟨-, -, -, hx⟩
    change moveCross (d j1 - d r0) (d j2 - d r0) = 0 at hx
    simp only [moveCross, PiLp.sub_apply] at hx
    obtain ⟨hp2, hq2⟩ := rp_real_core w0 w1 (c r0 0) (c r0 1) (c j1 0) (c j1 1) (c j2 0) (c j2 1)
      (d j1 0 - c j1 0) (d j1 1 - c j1 1) (d j2 0 - c j2 0) (d j2 1 - c j2 1) hM
      (hmax j1) (hmax j2) hu1 hu2 hv1 hv2 (sqb j1 r0 h01.symm) (sqb j2 r0 h02.symm)
      (by subst hr0x hr0y; linear_combination hx)
    exact absurd (hopt j2 hp2 hq2 hu2) (not_le.2 hv2)

/-- Every round in which a robot moves destroys some previously collinear triple. -/
theorem perpendicular_round_breaks_triple {n : ℕ} {A : Set (Fin n)} {c d : Config n}
    (_hc : Function.Injective c) (hb : PairDisplacementBound c d)
    (hr : PerpendicularRound A c d) (hmove : d ≠ c) :
    ∃ x ∈ CollinearTriples c, x ∉ CollinearTriples d := by
  classical
  have hex : ∃ i, d i ≠ c i := by
    by_contra h
    exact hmove (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image Finset.univ
    (fun i => (d i 0 - c i 0) ^ 2 + (d i 1 - c i 1) ^ 2) ⟨i0, Finset.mem_univ _⟩
  obtain ⟨w0, hw0⟩ : ∃ w0, d r 0 - c r 0 = w0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1, d r 1 - c r 1 = w1 := ⟨_, rfl⟩
  have hmax : ∀ i, (d i 0 - c i 0) ^ 2 + (d i 1 - c i 1) ^ 2 ≤ w0 ^ 2 + w1 ^ 2 := by
    intro i; rw [← hw0, ← hw1]; exact hr_max i (Finset.mem_univ _)
  have hM : 0 < w0 ^ 2 + w1 ^ 2 := by
    have h1 := dist_pos.mpr hi0
    have h2 := rp_dist_sq_coord (d i0) (c i0)
    have h3 := hmax i0
    nlinarith
  obtain ⟨r0, hr0S, hr0max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun i => d i 0 - c i 0 = w0 ∧ d i 1 - c i 1 = w1 ∧
      c i 0 * w0 + c i 1 * w1 = c r 0 * w0 + c r 1 * w1))
    (fun i => -c i 0 * w1 + c i 1 * w0) ⟨r, by simp [hw0, hw1]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr0S hr0max
  obtain ⟨hx0, hy0, hu0⟩ := hr0S
  have hmv : d r0 ≠ c r0 := by
    intro h
    rw [h, sub_self] at hx0 hy0
    subst hx0 hy0
    norm_num at hM
  have hr0A : r0 ∈ A := by
    by_contra h
    exact hmv (hr.2 r0 h)
  obtain ⟨a, ha, b, hb', hab, hseg, hperp⟩ := (hr.1 r0 hr0A).2.1 hmv
  obtain ⟨jp, -, rfl⟩ := ha
  obtain ⟨jq, -, rfl⟩ := hb'
  obtain ⟨α, β, hα, hβ, hαβ, hs0, hs1⟩ := rp_openSegment_coord hseg
  simp only [moveDot, PiLp.sub_apply] at hperp
  have hperp' : w0 * (c jq 0 - c jp 0) + w1 * (c jq 1 - c jp 1) = 0 := by
    linear_combination hperp - (c jq 0 - c jp 0) * hx0 - (c jq 1 - c jp 1) * hy0
  have hUp : c jp 0 * w0 + c jp 1 * w1 = c r0 0 * w0 + c r0 1 * w1 := by
    linear_combination (-w0) * hs0 - w1 * hs1 - (c jp 0 * w0 + c jp 1 * w1) * hαβ - β * hperp'
  have hUq : c jq 0 * w0 + c jq 1 * w1 = c r0 0 * w0 + c r0 1 * w1 := by
    linear_combination hUp + hperp'
  have hVp : -c r0 0 * w1 + c r0 1 * w0 =
      α * (-c jp 0 * w1 + c jp 1 * w0) + β * (-c jq 0 * w1 + c jq 1 * w0) := by
    rw [hs0, hs1]; ring
  have hopt : ∀ i, d i 0 - c i 0 = w0 → d i 1 - c i 1 = w1 →
      c i 0 * w0 + c i 1 * w1 = c r0 0 * w0 + c r0 1 * w1 →
      -c i 0 * w1 + c i 1 * w0 ≤ -c r0 0 * w1 + c r0 1 * w0 :=
    fun i h1 h2 h3 => hr0max i ⟨h1, h2, h3.trans hu0⟩
  have hne : -c jp 0 * w1 + c jp 1 * w0 ≠ -c jq 0 * w1 + c jq 1 * w0 := by
    intro hv
    have h1 := dist_pos.mpr hab
    have h2 := rp_dist_sq_coord (c jp) (c jq)
    have e : (w0 ^ 2 + w1 ^ 2) * ((c jp 0 - c jq 0) ^ 2 + (c jp 1 - c jq 1) ^ 2) =
        ((c jp 0 * w0 + c jp 1 * w1) - (c jq 0 * w0 + c jq 1 * w1)) ^ 2 +
        ((-c jp 0 * w1 + c jp 1 * w0) - (-c jq 0 * w1 + c jq 1 * w0)) ^ 2 := by ring
    rw [hv, hUp, hUq, sub_self, sub_self] at e
    have : 0 < (w0 ^ 2 + w1 ^ 2) * ((c jp 0 - c jq 0) ^ 2 + (c jp 1 - c jq 1) ^ 2) :=
      mul_pos hM (by nlinarith)
    linarith
  have hVp1 : (-c r0 0 * w1 + c r0 1 * w0) - (-c jp 0 * w1 + c jp 1 * w0) = β * ((-c jq 0 * w1 + c jq 1 * w0) - (-c jp 0 * w1 + c jp 1 * w0)) := by
    linear_combination hVp + (-c jp 0 * w1 + c jp 1 * w0) * hαβ
  have hVq1 : (-c r0 0 * w1 + c r0 1 * w0) - (-c jq 0 * w1 + c jq 1 * w0) = α * ((-c jp 0 * w1 + c jp 1 * w0) - (-c jq 0 * w1 + c jq 1 * w0)) := by
    linear_combination hVp + (-c jq 0 * w1 + c jq 1 * w0) * hαβ
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have k1 := mul_pos hβ (sub_pos.2 hlt)
    have k2 := mul_neg_of_pos_of_neg hα (sub_neg.2 hlt)
    exact rp_core hb w0 w1 hM hmax hx0 hy0 hUp hUq (by linarith) (by linarith) hopt
  · have k1 := mul_neg_of_pos_of_neg hβ (sub_neg.2 hlt)
    have k2 := mul_pos hα (sub_pos.2 hlt)
    exact rp_core hb w0 w1 hM hmax hx0 hy0 hUq hUp (by linarith) (by linarith) hopt

/-- A fair trajectory of certified rounds has the terminating mutual-visibility goal. -/
theorem perpendicular_trajectory_terminates {n : ℕ} (pos : ℕ → Config n)
    (sched : RoundSchedule (Fin n)) (hfair : sched.Fair)
    (hstart : Function.Injective (pos 0))
    (hr : ∀ t, Function.Injective (pos t) → PerpendicularRound (sched t) (pos t) (pos (t+1)))
    (hsafe : ∀ t, Function.Injective (pos t) → Function.Injective (pos (t+1)) ∧
      PairDisplacementBound (pos t) (pos (t+1)) ∧
      CollinearTriples (pos (t+1)) ⊆ CollinearTriples (pos t))
    (hbreak : ∀ t, Function.Injective (pos t) → PairDisplacementBound (pos t) (pos (t+1)) →
      pos (t+1) ≠ pos t → ∃ x ∈ CollinearTriples (pos t), x ∉ CollinearTriples (pos (t+1)))
    (heligible : ∀ t, Function.Injective (pos t) →
      ((CollinearTriples (pos t)).Nonempty ↔ ∃ i, CanMove (opaqueViewPoints (pos t) i) (pos t i)))
    (hsees : ∀ t, Function.Injective (pos t) → CollinearTriples (pos t) = ∅ →
      ∀ i j, i ≠ j → SeesOpaque (pos t) i j) :
    GoalTerminating pos := by
  have hinj : ∀ t, Function.Injective (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih => exact (hsafe t ih).1
  set N : ℕ → ℕ := fun t => (CollinearTriples (pos t)).ncard with hN
  have hmono : Antitone N := by
    refine antitone_nat_of_succ_le fun t => ?_
    exact Set.ncard_le_ncard (hsafe t (hinj t)).2.2
  have hstrict : ∀ t, pos (t + 1) ≠ pos t → N (t + 1) < N t := by
    intro t hne
    obtain ⟨x, hx, hx'⟩ := hbreak t (hinj t) (hsafe t (hinj t)).2.1 hne
    exact Set.ncard_lt_ncard ⟨(hsafe t (hinj t)).2.2, fun h => hx' (h hx)⟩
  have hdrop : ∀ t, N t ≠ 0 → ∃ t', N t' < N t := by
    intro t ht
    have hne : (CollinearTriples (pos t)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact ht (by simp [hN, h])
    obtain ⟨i, hi⟩ := (heligible t (hinj t)).1 hne
    have hmov : ∃ s ≥ t, pos (s + 1) ≠ pos s := by
      by_contra h
      push Not at h
      have hconst : ∀ s ≥ t, pos s = pos t := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => rfl
        | succ s hs ih => rw [h s hs, ih]
      obtain ⟨t1, ht1, hact⟩ := hfair i t
      have hloc := (hr t1 (hinj t1)).1 i hact
      rw [hconst t1 ht1] at hloc
      have hmv : pos (t1 + 1) i ≠ pos t i := hloc.1.2 hi
      apply hmv
      rw [h t1 ht1, hconst t1 ht1]
    obtain ⟨s, hs, hne'⟩ := hmov
    exact ⟨s + 1, lt_of_lt_of_le (hstrict s hne') (hmono hs)⟩
  have hzero : ∃ T, N T = 0 := by
    have key : ∀ m, ∀ t, N t = m → ∃ T, N T = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro t ht
        by_cases h0 : m = 0
        · exact ⟨t, ht.trans h0⟩
        · obtain ⟨t', ht'⟩ := hdrop t (ht ▸ h0)
          exact ih (N t') (ht ▸ ht') t' rfl
    exact key _ 0 rfl
  obtain ⟨T, hT⟩ := hzero
  have hzs : ∀ s ≥ T, N s = 0 := fun s hs => Nat.eq_zero_of_le_zero (hT ▸ hmono hs)
  have hstay : ∀ s ≥ T, pos (s + 1) = pos s := by
    intro s hs
    by_contra h
    have := hstrict s h
    rw [hzs s hs] at this
    exact Nat.not_lt_zero _ this
  have hconst : ∀ s ≥ T, pos s = pos T := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [hstay s hs, ih]
  refine ⟨hinj, T, fun i t' ht' => by rw [hconst t' ht'], ?_⟩
  apply hsees T (hinj T)
  exact (Set.ncard_eq_zero (Set.toFinite _)).1 hT

/-- **Fair rounds of the rule reach terminating mutual visibility**: collision-free throughout,
all robots stopped from some round on, and every pair mutually visible then. -/
theorem perpendicular_trajectory_goal {n : ℕ} (pos : ℕ → Config n)
    (sched : RoundSchedule (Fin n)) (hfair : sched.Fair)
    (hstart : Function.Injective (pos 0))
    (hr : ∀ t, Function.Injective (pos t) → PerpendicularRound (sched t) (pos t) (pos (t + 1))) :
    GoalTerminating pos := by
  refine perpendicular_trajectory_terminates pos sched hfair hstart hr ?_ ?_ ?_ ?_
  · intro t ht
    have hb := pair_displacement_bound ht (opaque_rays_represented ht) (hr t ht)
    exact ⟨injective_of_pair_displacement_bound ht hb, hb,
      perpendicular_round_collinear_subset (opaque_rays_represented ht) (hr t ht)⟩
  · intro t ht hb hne
    exact perpendicular_round_breaks_triple ht hb (hr t ht) hne
  · intro t ht
    exact collinear_triples_nonempty_iff ht
  · intro t ht h
    exact sees_of_no_collinear_triples ht h

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
