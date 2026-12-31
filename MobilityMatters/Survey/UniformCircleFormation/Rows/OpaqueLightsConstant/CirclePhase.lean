module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# UCF, opaque lights, ASYNC, phase 2: from a convex polygon to a circle (split of hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 4, transition 2, and Lemma 1 (Procedure Circle Formation) | `circle_phase` | PROVED (existence of a rule; three colours, two epochs; the rule is not the paper's procedure) |

The robots on the smallest enclosing circle stay; every other robot goes radially outwards to it.

**The rule** (`circleRule`), colours `0` (start), `1` (moving), `2` (on the circle, last):
* colour `0`: take the smallest enclosing circle of the robots you see, go radially to it, show `1`;
* colour `1` or `2`: show `2` and stay.

**Why no private memory is needed.** A robot that moves radially outwards leaves the convex hull of
the start, so it never comes between two robots that have not moved (`Geo.no_hit`). The robots on
the smallest enclosing circle never move, and all robots stay in its disc. So a robot in colour `0`
sees all of them at any time, and the smallest enclosing circle of its view is the circle of the
start (`IsC.of_subset`, `IsC.unique`). The circle is described by `IsC`: the disc holds all points,
and the centre is in the convex hull of the points on the circle.

**Why the end is recognised.** A robot with the last colour is on the circle. If some robot does not
show the last colour, then the nearest robot towards it is strictly inside the disc, or is that
robot itself; it is visible and does not show the last colour (`Geo.nearest`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-! ## The smallest enclosing circle -/

/-- `(o, r)` is the **smallest enclosing circle** of `X`: the disc holds `X`, and the centre is in the
convex hull of the points of `X` on the circle. -/
def IsC (X : Set P) (o : P) (r : ℝ) : Prop :=
  (∀ x ∈ X, dist x o ≤ r) ∧ o ∈ convexHull ℝ {x | x ∈ X ∧ dist x o = r}

/-- A point of a convex hull has a generating point in every closed half-plane bounded at it. -/
theorem exists_inner_le_of_mem_hull {C : Set P} {o : P} (h : o ∈ convexHull ℝ C) (w : P) :
    ∃ t ∈ C, inner ℝ w (t - o) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hc : _root_.Convex ℝ {t : P | inner ℝ w o < innerSL ℝ w t} :=
    convex_halfSpace_gt (innerSL ℝ w).toLinearMap.isLinear _
  have hs : C ⊆ {t : P | inner ℝ w o < innerSL ℝ w t} := by
    intro t ht
    have := hcon t ht
    rw [inner_sub_right] at this
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply]
    linarith
  have := convexHull_min hs hc h
  simp at this

/-- Another centre is farther from some point on the circle. -/
theorem IsC.far {X : Set P} {o : P} {r : ℝ} (h : IsC X o r) (o' : P) :
    ∃ t ∈ X, r ^ 2 + dist o' o ^ 2 ≤ dist t o' ^ 2 := by
  obtain ⟨t, ⟨ht, htr⟩, hi⟩ := exists_inner_le_of_mem_hull h.2 (o' - o)
  refine ⟨t, ht, ?_⟩
  have h1 : t - o' = (t - o) - (o' - o) := by abel
  rw [← htr, dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, norm_sub_sq_real (t - o) (o' - o)]
  have := real_inner_comm (o' - o) (t - o)
  linarith

/-- The smallest enclosing circle is unique. -/
theorem IsC.unique {X : Set P} {o o' : P} {r r' : ℝ} (h : IsC X o r) (h' : IsC X o' r') :
    o' = o ∧ r' = r := by
  have key : ∀ {o o' : P} {r r' : ℝ}, IsC X o r → IsC X o' r' →
      r ^ 2 + dist o' o ^ 2 ≤ r' ^ 2 ∧ 0 ≤ r' := by
    intro o o' r r' h h'
    obtain ⟨t, ht, h1⟩ := h.far o'
    have h2 := h'.1 t ht
    have h3 : 0 ≤ dist t o' := dist_nonneg
    exact ⟨by nlinarith, h3.trans h2⟩
  obtain ⟨h1, h2⟩ := key h h'
  obtain ⟨h3, h4⟩ := key h' h
  have h5 : dist o o' = dist o' o := dist_comm _ _
  rw [h5] at h3
  have h6 : dist o' o = 0 := by
    have : dist o' o ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  refine ⟨dist_eq_zero.1 h6, ?_⟩
  rw [h6] at h1 h3
  nlinarith

/-- A set of points of the disc that holds all the points on the circle has the same smallest
enclosing circle. -/
theorem IsC.of_subset {X Y : Set P} {o : P} {r : ℝ} (h : IsC X o r) (hY : ∀ y ∈ Y, dist y o ≤ r)
    (hX : ∀ x ∈ X, dist x o = r → x ∈ Y) : IsC Y o r :=
  have hs : {x | x ∈ X ∧ dist x o = r} ⊆ {x | x ∈ Y ∧ dist x o = r} :=
    fun x hx => ⟨hX x hx.1 hx.2, hx.2⟩
  ⟨hY, convexHull_mono hs h.2⟩

/-- The smallest enclosing circle follows a similarity. -/
theorem IsC.map {X : Set P} {o : P} {r k : ℝ} (h : IsC X o r) (hk : 0 < k) (g : P →ₗ[ℝ] P)
    (hg : ∀ v, ‖g v‖ = k * ‖v‖) (p : P) :
    IsC ((fun x => g (x - p)) '' X) (g (o - p)) (k * r) := by
  have hd : ∀ x, dist (g (x - p)) (g (o - p)) = k * dist x o := by
    intro x
    rw [dist_eq_norm, ← map_sub, hg, dist_eq_norm]
    congr 2
    abel
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hd]
    exact mul_le_mul_of_nonneg_left (h.1 x hx) hk.le
  · let φ : P →ᵃ[ℝ] P := g.toAffineMap.comp (AffineMap.id ℝ P - AffineMap.const ℝ P p)
    have hφ : ∀ x, φ x = g (x - p) := fun x => by simp [φ]
    have h1 : φ o ∈ φ '' convexHull ℝ {x | x ∈ X ∧ dist x o = r} := ⟨o, h.2, rfl⟩
    rw [AffineMap.image_convexHull, hφ] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨x, ⟨hx, hxr⟩, rfl⟩
    rw [hφ]
    exact ⟨⟨x, hx, rfl⟩, by rw [hd, hxr]⟩

/-- Every finite nonempty set has a smallest enclosing circle. -/
theorem exists_isC (X : Finset P) (hX : X.Nonempty) : ∃ o r, IsC (X : Set P) o r := by
  let F : P → ℝ := fun o => X.sup' hX fun x => dist x o
  have hF : Continuous F :=
    Continuous.finset_sup'_apply hX fun x _ => continuous_const.dist continuous_id
  have hle : ∀ o, ∀ x ∈ X, dist x o ≤ F o := fun o x hx =>
    Finset.le_sup' (fun x => dist x o) hx
  obtain ⟨x₀, hx₀⟩ := hX
  have hlim : Filter.Tendsto F (Filter.cocompact P) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun o => by rw [dist_comm]; exact hle o x₀ hx₀)
      (tendsto_dist_right_cocompact_atTop x₀)
  obtain ⟨o, ho⟩ := hF.exists_forall_le hlim
  refine ⟨o, F o, hle o, ?_⟩
  by_contra hcon
  have hfin : ({x | x ∈ (X : Set P) ∧ dist x o = F o} : Set P).Finite :=
    X.finite_toSet.subset fun x hx => hx.1
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ {x | x ∈ (X : Set P) ∧ dist x o = F o})
    (hfin.isCompact_convexHull ℝ).isClosed hcon
  let v : P := (InnerProductSpace.toDual ℝ P).symm f
  have hv : ∀ y, inner ℝ v y = f y := fun y => InnerProductSpace.toDual_symm_apply
  have hev : ∀ x ∈ X, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), dist x (o + ε • v) < F o := by
    intro x hx
    by_cases hxr : dist x o = F o
    · have h1 : 0 < inner ℝ v (x - o) := by
        rw [inner_sub_right, hv, hv]
        have := hf x (subset_convexHull ℝ _ ⟨hx, hxr⟩)
        linarith
      have hc : Continuous fun ε : ℝ => ε * ‖v‖ ^ 2 := by fun_prop
      have h2 : ∀ᶠ ε : ℝ in nhds 0, ε * ‖v‖ ^ 2 < 2 * inner ℝ v (x - o) :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using h1)
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with ε h3 h4
      have h4 : 0 < ε := h4
      have h5 : dist x (o + ε • v) ^ 2 < dist x o ^ 2 := by
        have h6 : x - (o + ε • v) = (x - o) - ε • v := by abel
        rw [dist_eq_norm, dist_eq_norm, h6, norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
        nlinarith
      rw [← hxr]
      exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h5
    · have hc : Continuous fun ε : ℝ => dist x (o + ε • v) := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const
        (by simpa using lt_of_le_of_ne (hle o x hx) hxr))
  obtain ⟨ε, hε⟩ := ((Filter.eventually_all_finset X).2 hev).exists
  exact absurd (ho (o + ε • v)) (not_le.2 ((Finset.sup'_lt_iff _).2 hε))

/-! ## Radial moves from a strictly convex polygon -/

/-- The start `c` of the phase, with its smallest enclosing circle `(o, r)`. -/
structure Geo {n : ℕ} (c : Config n) (o : P) (r : ℝ) : Prop where
  inj : Function.Injective c
  conv : ConvexIndependent ℝ c
  isC : IsC (Set.range c) o r
  pos : 0 < r

/-- The radial projection of `x` to the circle. -/
noncomputable def radial (o : P) (r : ℝ) (x : P) : P := o + (r / ‖x - o‖) • (x - o)

/-- The positions during the phase: every robot is on its way to the circle. -/
def OnWay {n : ℕ} (c : Config n) (o : P) (r : ℝ) (p : Config n) : Prop :=
  ∀ j, p j ∈ segment ℝ (c j) (radial o r (c j))

/-- For `G : Geo c o r` and `j : Fin n`, the start position `c j` is not in the convex hull of the start positions of the other robots, `c '' {j}ᶜ`. This is the strict-convexity content of `G.conv` (`ConvexIndependent ℝ c`) applied to the singleton complement `{j}ᶜ`. -/
theorem Geo.notMem {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) (j : Fin n) :
    c j ∉ convexHull ℝ (c '' {j}ᶜ) := fun h => G.conv {j}ᶜ j h rfl

/-- For `G : Geo c o r` and `j : Fin n` with `hj : dist (c j) o ≠ r`, the centre `o` lies in the convex hull of the start positions of the other robots, `c '' {j}ᶜ`. The hypothesis says `c j` is not on the circle of radius `r`, so every point of `X` on that circle, whose hull contains `o` by `G.isC.2`, is one of the other robots. -/
theorem Geo.centre_mem {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) {j : Fin n}
    (hj : dist (c j) o ≠ r) : o ∈ convexHull ℝ (c '' {j}ᶜ) := by
  refine convexHull_mono ?_ G.isC.2
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact ⟨k, fun h => hj (by rw [← Set.mem_singleton_iff.1 h]; exact hk), rfl⟩

/-- **A robot that moves outwards leaves the hull**: it meets no point of the hull of the others. -/
theorem Geo.no_hit {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) {j : Fin n} {μ : ℝ}
    (h1 : 1 ≤ μ) (h2 : μ * dist (c j) o ≤ r) :
    o + μ • (c j - o) ∉ convexHull ℝ (c '' {j}ᶜ) := by
  intro hq
  have hμ : 0 < μ := by linarith
  by_cases hd : dist (c j) o = r
  · have : μ = 1 := by
      rw [hd] at h2
      have := G.pos
      nlinarith
    rw [this, one_smul, add_sub_cancel] at hq
    exact G.notMem j hq
  · refine G.notMem j ?_
    have := (convex_convexHull ℝ (c '' {j}ᶜ)) (G.centre_mem hd) hq
      (a := 1 - μ⁻¹) (b := μ⁻¹) (by have := inv_le_one_of_one_le₀ h1; linarith)
      (by positivity) (by ring)
    convert this using 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, sub_smul, one_smul]
    abel

/-- For `G : Geo c o r` and `j : Fin n`, the start position `c j` is different from the centre `o`, stated as `0 < ‖c j - o‖`. If `c j = o`, then `c j` would lie in the convex hull of the other robots, contradicting `Geo.notMem`, using `G.centre_mem` and `G.pos`. -/
theorem Geo.ne_centre {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) (j : Fin n) :
    0 < ‖c j - o‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  refine G.notMem j ?_
  have := G.centre_mem (j := j) (by rw [h, dist_self]; exact G.pos.ne)
  rwa [← h] at this

/-- For `G : Geo c o r` and `j : Fin n`, the radial projection `radial o r (c j)` of the start position `c j` lies on the circle: its distance to the centre `o` is exactly the radius `r`. This uses `Geo.ne_centre j` so that the scaling factor `r / ‖c j - o‖` in `radial` is defined and positive. -/
theorem Geo.dist_radial {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) (j : Fin n) :
    dist (radial o r (c j)) o = r := by
  have h := G.ne_centre j
  rw [dist_eq_norm, radial, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos G.pos h), div_mul_cancel₀ _ h.ne']

/-- For `G : Geo c o r` and `j : Fin n`, if `h : dist (c j) o = r`, i.e. `c j` already lies on the circle, then its radial projection is itself: `radial o r (c j) = c j`. -/
theorem Geo.radial_eq {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) {j : Fin n}
    (h : dist (c j) o = r) : radial o r (c j) = c j := by
  rw [radial, ← dist_eq_norm, h, div_self G.pos.ne', one_smul, add_sub_cancel]

/-- A robot on its way is at `o + μ (c j - o)` with `μ ≥ 1`, inside the disc. -/
theorem Geo.param {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r) (hp : OnWay c o r p)
    (j : Fin n) : ∃ μ : ℝ, 1 ≤ μ ∧ μ * dist (c j) o ≤ r ∧ p j = o + μ • (c j - o) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hp j
  have hd := G.ne_centre j
  have hr : ‖c j - o‖ ≤ r := by rw [← dist_eq_norm]; exact G.isC.1 _ ⟨j, rfl⟩
  have h1 : 1 ≤ r / ‖c j - o‖ := (one_le_div hd).2 hr
  have ha' : a = 1 - b := by linarith
  refine ⟨a + b * (r / ‖c j - o‖), by nlinarith, ?_, ?_⟩
  · rw [dist_eq_norm, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
    nlinarith
  · rw [← h, radial, ha']
    module

/-- For `G : Geo c o r`, a configuration `p` with `hp : OnWay c o r p`, and `j : Fin n`, the position `p j` is no farther from the centre `o` than the radius `r`: `dist (p j) o ≤ r`. By `OnWay`, `p j` lies on the segment from the start `c j` to its radial projection `radial o r (c j)`, which `Geo.dist_radial` places at distance `r` from `o`. -/
theorem Geo.dist_le {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r) (hp : OnWay c o r p)
    (j : Fin n) : dist (p j) o ≤ r := by
  obtain ⟨μ, h1, h2, h3⟩ := G.param hp j
  rwa [h3, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith), ← dist_eq_norm]

/-- The robots never meet. -/
theorem Geo.injective {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r)
    (hp : OnWay c o r p) : Function.Injective p := by
  have key : ∀ i j (μ ν : ℝ), i ≠ j → 1 ≤ μ → μ ≤ ν →
      o + μ • (c i - o) ≠ o + ν • (c j - o) := by
    intro i j μ ν hij h1 h2 h
    have hμ : 0 < μ := by linarith
    have h3 : (ν / μ) • (c j - o) = c i - o := by
      have := congrArg (fun x => μ⁻¹ • x) (add_left_cancel h)
      simp only [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at this
      rw [this, div_eq_inv_mul]
    have h4 : 1 ≤ ν / μ := (one_le_div hμ).2 h2
    refine G.no_hit (j := j) h4 ?_ ?_
    · have h5 := congrArg norm h3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm,
        ← dist_eq_norm] at h5
      rw [h5]
      exact G.isC.1 _ ⟨i, rfl⟩
    · rw [h3, add_sub_cancel]
      exact subset_convexHull ℝ _ ⟨i, hij, rfl⟩
  intro i j h
  by_contra hij
  obtain ⟨μ, h1, _, h2⟩ := G.param hp i
  obtain ⟨ν, h3, _, h4⟩ := G.param hp j
  rw [h2, h4] at h
  rcases le_total μ ν with h5 | h5
  · exact key i j μ ν hij h1 h5 h
  · exact key j i ν μ (Ne.symm hij) h3 h5 h.symm

/-- A robot that has not moved sees every robot of the start's circle. -/
theorem Geo.sees {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r) (hp : OnWay c o r p)
    {i k : Fin n} (hi : p i = c i) (hk : dist (c k) o = r) : p k = c k ∧ SeesOpaque p i k := by
  have hpk : p k = c k := by
    have := hp k
    rwa [G.radial_eq hk, segment_same, Set.mem_singleton_iff] at this
  refine ⟨hpk, fun l hli hlk hl => ?_⟩
  obtain ⟨μ, h1, h2, h3⟩ := G.param hp l
  refine G.no_hit h1 h2 ?_
  rw [← h3]
  rw [hi, hpk] at hl
  have hi' : c i ∈ c '' {l}ᶜ := ⟨i, Ne.symm hli, rfl⟩
  have hk' : c k ∈ c '' {l}ᶜ := ⟨k, Ne.symm hlk, rfl⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hi')
    (subset_convexHull ℝ _ hk') (openSegment_subset_segment ℝ _ _ hl)

/-- A point strictly between `x` and `y` is nearer to `x` than `y` is. -/
theorem dist_lt_of_mem_openSegment {x y z : P} (hxy : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    dist x z < dist x y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have h0 : 0 < dist x y := dist_pos.2 hxy
  have h1 : x - (a • x + b • y) = b • (x - y) := by
    rw [← sub_eq_iff_eq_add'.2 hab.symm]
    module
  rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos hb, ← dist_eq_norm]
  nlinarith

/-- Towards any other robot `j`, a robot sees `j` or a robot strictly inside the disc. -/
theorem Geo.nearest {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r) (hp : OnWay c o r p)
    {i j : Fin n} (hij : i ≠ j) :
    SeesOpaque p i j ∨ ∃ k, SeesOpaque p i k ∧ dist (p k) o < r := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ p k ∈ openSegment ℝ (p i) (p j)
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine Or.inl fun l hli _ hl => ?_
    have : l ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, hl⟩
    rw [hS] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨k, hkS, hmin⟩ := S.exists_min_image (fun k => dist (p i) (p k)) hS
    obtain ⟨_, hki, hk⟩ := Finset.mem_filter.1 hkS
    refine Or.inr ⟨k, fun l hli hlk hl => ?_, ?_⟩
    · have hl' : p l ∈ openSegment ℝ (p i) (p j) := by
        obtain ⟨a, b, ha, hb, hab, h⟩ := hl
        obtain ⟨a', b', ha', hb', hab', h'⟩ := hk
        refine ⟨a + b * a', b * b', by positivity, by positivity, ?_, ?_⟩
        · linear_combination hab + b * hab'
        · rw [← h, ← h']
          module
      have h1 := hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, hl'⟩)
      have h2 := dist_lt_of_mem_openSegment (fun h => hki (G.injective hp h).symm) hl
      linarith
    · have h1 : p i ∈ Metric.closedBall o r := G.dist_le hp i
      have h2 : p j ∈ Metric.closedBall o r := G.dist_le hp j
      have h3 := (strictConvex_closedBall ℝ o r).openSegment_subset h1 h2
        (fun h => hij (G.injective hp h)) hk
      rwa [interior_closedBall _ G.pos.ne', Metric.mem_ball] at h3

/-! ## Local views -/

/-- `loc` as a linear map. -/
noncomputable def locL (f : Frame) : P →ₗ[ℝ] P where
  toFun := loc f
  map_add' x y := by
    simp only [loc, WithLp.ofLp_add, Matrix.mulVec_add, smul_add, WithLp.toLp_add]
  map_smul' a x := by
    simp only [loc, WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply, ← WithLp.toLp_smul]
    rw [smul_comm]

/-- For a frame `f : Frame` and a vector `v : P`, applying the local coordinate change `loc f` and then the global coordinate change `glo f` returns `v`: `glo f (loc f v) = v`. Thus `loc f` and `glo f` are inverse coordinate changes for `f`. -/
theorem glo_loc (f : Frame) (v : P) : glo f (loc f v) = v := by
  simp only [glo, loc]
  rw [Matrix.mulVec_smul, Frame.rot_rot_transpose, smul_smul, inv_mul_cancel₀ f.scale_pos.ne',
    one_smul]

/-- For a frame `f : Frame` and a vector `v : P`, the linear map `locL f` (the linear version of `loc f`) scales norms by the frame's scale: `‖locL f v‖ = f.scale * ‖v‖`. The rotation part of `f` is orthogonal, so only the scaling changes the norm. -/
theorem norm_loc (f : Frame) (v : P) : ‖locL f v‖ = f.scale * ‖v‖ := by
  have h := f.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    at h00 h01 h11
  rw [Matrix.one_apply_ne (by decide)] at h01
  have h2 : ‖locL f v‖ ^ 2 = (f.scale * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [locL, loc, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Pi.smul_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul]
    linear_combination f.scale ^ 2 * (v 0 ^ 2 * h00 + 2 * v 0 * v 1 * h01 + v 1 ^ 2 * h11)
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg f.scale_pos.le (norm_nonneg _)) two_ne_zero).1 h2

/-- The points of a view. -/
def viewPts (V : Finset (P × Fin 3)) : Set P := {x | ∃ k, (x, k) ∈ V}

/-- The smallest enclosing circle of a view. -/
noncomputable def viewC (V : Finset (P × Fin 3)) : P × ℝ :=
  Classical.epsilon fun q : P × ℝ => IsC (viewPts V) q.1 q.2

/-- **The rule of the phase.** -/
noncomputable def circleRule : Rule (Fin 3) := fun x V =>
  if x = 0 then (1, radial (viewC V).1 (viewC V).2 0) else (2, 0)

/-- A robot in the first colour finds its radial projection to the circle of the start. -/
theorem Geo.target {n : ℕ} {c p : Config n} {o : P} {r : ℝ} (G : Geo c o r) (hp : OnWay c o r p)
    {i : Fin n} (hi : p i = c i) (f : Frame) (col : Fin n → Fin 3) :
    p i + glo f (circleRule 0 (lview f p col i)).2 = radial o r (c i) := by
  classical
  let Y : Set P := {x | ∃ j, (j = i ∨ SeesOpaque p i j) ∧ p j = x}
  have hY : IsC Y o r := by
    refine G.isC.of_subset ?_ ?_
    · rintro _ ⟨j, _, rfl⟩
      exact G.dist_le hp j
    · rintro _ ⟨k, rfl⟩ hk
      exact ⟨k, Or.inr (G.sees hp hi hk).2, (G.sees hp hi hk).1⟩
  have hV : viewPts (lview f p col i) = (fun x => locL f (x - p i)) '' Y := by
    ext x
    simp only [viewPts, lview, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Y]
    constructor
    · rintro ⟨k, j, hj, h1, _⟩
      exact ⟨p j, ⟨j, hj, rfl⟩, h1⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, h1⟩
      exact ⟨col j, j, hj, h1, rfl⟩
  have h1 := hY.map f.scale_pos (locL f) (norm_loc f) (p i)
  rw [← hV] at h1
  have h2 : IsC (viewPts (lview f p col i)) (viewC (lview f p col i)).1
      (viewC (lview f p col i)).2 :=
    Classical.epsilon_spec (p := fun q : P × ℝ => IsC (viewPts (lview f p col i)) q.1 q.2)
      ⟨(_, _), h1⟩
  obtain ⟨h3, h4⟩ := h1.unique h2
  have h5 : radial (locL f (o - p i)) (f.scale * r) 0 = loc f (radial o r (c i) - p i) := by
    change _ = locL f _
    have h6 : radial o r (c i) - p i = (o - p i) + (r / ‖c i - o‖) • (c i - o) := by
      rw [radial]; abel
    rw [h6, map_add, map_smul, radial, zero_sub, norm_neg, norm_loc, hi,
      mul_div_mul_left _ _ f.scale_pos.ne', norm_sub_rev, ← map_neg, neg_sub]
  simp only [circleRule, ite_true, h3, h4]
  rw [h5, glo_loc]
  abel

/-! ## The run -/

/-- The state of one robot during the phase: start `c`, target `T`, position `p`. -/
def RSt (c T p : P) (x : Fin 3) (h : APh (Fin 3)) : Prop :=
  (x = 0 ∧ p = c ∧ (h = .idle ∨ h = .pend 0 c ∨ h = .pend 1 T ∨ h = .move c)) ∨
  (x = 1 ∧ ((h = .move T ∧ p ∈ segment ℝ c T) ∨ (p = T ∧ (h = .idle ∨ h = .pend 2 T)))) ∨
  (x = 2 ∧ p = T ∧ (h = .idle ∨ h = .pend 2 T ∨ h = .move T))

/-- The invariant of the phase. -/
def CInv {n : ℕ} (c : Config n) (o : P) (r : ℝ) (s : ASt n (Fin 3)) : Prop :=
  ∀ i, RSt (c i) (radial o r (c i)) (s.pos i) (s.col i) (s.ph i)

/-- The robot shows a colour from `m` on, or its *Compute* will. -/
def Reached (m : Fin 3) (x : Fin 3) (h : APh (Fin 3)) : Prop :=
  m ≤ x ∨ ∃ z y, m ≤ z ∧ h = .pend z y

/-- If `h : CInv c o r s`, then the current positions `s.pos` are on the way from the start `c` to the circle: `OnWay c o r s.pos`. That is, for every robot `j`, `s.pos j` lies on the segment from `c j` to `radial o r (c j)`, according to the colour and phase recorded in `s` by `CInv` and `RSt`. -/
theorem CInv.onWay {n : ℕ} {c : Config n} {o : P} {r : ℝ} {s : ASt n (Fin 3)}
    (h : CInv c o r s) : OnWay c o r s.pos := by
  intro j
  rcases h j with ⟨_, h1, _⟩ | ⟨_, ⟨_, h1⟩ | ⟨h1, _⟩⟩ | ⟨_, h1, _⟩
  · rw [h1]; exact left_mem_segment ℝ _ _
  · exact h1
  · rw [h1]; exact right_mem_segment ℝ _ _
  · rw [h1]; exact right_mem_segment ℝ _ _

/-- For points `x y : P`, membership in the degenerate segment `segment ℝ x x` is equivalent to `y = x`: the segment from `x` to itself is the singleton `{x}`. -/
theorem mem_segment_self_iff {x y : P} : y ∈ segment ℝ x x ↔ y = x := by
  rw [segment_same, Set.mem_singleton_iff]

/-- One event keeps the invariant and what is reached; a *Look* reaches the next colour. -/
theorem CInv.step {n : ℕ} {c : Config n} {o : P} {r : ℝ} (G : Geo c o r) (f : Fin n → Frame)
    {s : ASt n (Fin 3)} (h : CInv c o r s) (e : Ev n P) (i : Fin n) :
    RSt (c i) (radial o r (c i)) ((s.next circleRule f e).pos i) ((s.next circleRule f e).col i)
      ((s.next circleRule f e).ph i) ∧
    (∀ m, Reached m (s.col i) (s.ph i) →
      Reached m ((s.next circleRule f e).col i) ((s.next circleRule f e).ph i)) ∧
    (e = .look i → s.ph i = .idle →
      Reached 1 ((s.next circleRule f e).col i) ((s.next circleRule f e).ph i) ∧
      (1 ≤ s.col i → Reached 2 ((s.next circleRule f e).col i) ((s.next circleRule f e).ph i))) := by
  have hi := h i
  have hlook : s.ph i = .idle →
      (s.col i = 0 ∧ s.pos i = c i ∧ (APh.pend (out circleRule (f i) s i).1
        (s.pos i + glo (f i) (out circleRule (f i) s i).2)) = .pend 1 (radial o r (c i))) ∨
      (1 ≤ s.col i ∧ s.pos i = radial o r (c i) ∧ (APh.pend (out circleRule (f i) s i).1
        (s.pos i + glo (f i) (out circleRule (f i) s i).2)) = .pend 2 (radial o r (c i))) := by
    intro hid
    rcases hi with ⟨h0, h1, _⟩ | ⟨h0, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨h0, h1, _⟩
    · refine Or.inl ⟨h0, h1, ?_⟩
      have := G.target h.onWay h1 (f i) s.col
      rw [out, h0, this]
      rfl
    · rw [hid] at h1; cases h1
    · refine Or.inr ⟨by rw [h0], h1, ?_⟩
      simp [out, h0, circleRule, glo_zero, h1]
    · refine Or.inr ⟨by rw [h0]; decide, h1, ?_⟩
      simp [out, h0, circleRule, glo_zero, h1]
  rcases next_robot circleRule f s e i with ⟨h1, h2, h3⟩ | ⟨he, h0, h1, h2, h3⟩ |
    ⟨x, y, h0, h1, h2, h3⟩ | ⟨y, h0, h1, h2, h3⟩
  · refine ⟨?_, fun m hm => by rwa [h1, h2], fun he hid => ?_⟩
    · rw [h1, h2]
      rcases h3 with h3 | ⟨y, hy, h3⟩
      · rw [h3]; exact hi
      · unfold RSt at hi ⊢
        rw [hy] at hi ⊢
        rcases hi with ⟨h4, h5, h6⟩ | ⟨h4, ⟨h5, h6⟩ | ⟨_, h6⟩⟩ | ⟨h4, h5, h6⟩
        · simp only [reduceCtorEq, false_or, APh.move.injEq] at h6
          rw [h5, h6, mem_segment_self_iff] at h3
          exact Or.inl ⟨h4, h3, by simp [h6]⟩
        · simp only [APh.move.injEq] at h5
          subst h5
          exact Or.inr (Or.inl ⟨h4, Or.inl ⟨rfl, (convex_segment _ _).segment_subset h6
            (right_mem_segment ℝ _ _) h3⟩⟩)
        · simp at h6
        · simp only [reduceCtorEq, false_or, APh.move.injEq] at h6
          rw [h5, h6, mem_segment_self_iff] at h3
          exact Or.inr (Or.inr ⟨h4, h3, by simp [h6]⟩)
    · exfalso
      subst he
      have : (s.next circleRule f (.look i)).ph i ≠ .idle := by simp [ASt.next, hid]
      exact this (h2.trans hid)
  · rw [h1, h2, h3]
    rcases hlook h0 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · rw [h6]
      refine ⟨Or.inl ⟨h4, h5, by simp⟩, fun m hm => ?_, fun _ _ =>
        ⟨Or.inr ⟨1, _, le_rfl, rfl⟩, fun h7 => ?_⟩⟩
      · rcases hm with hm | ⟨z, y, _, hm⟩
        · exact Or.inl hm
        · rw [h0] at hm; cases hm
      · rw [h4] at h7; exact absurd h7 (by decide)
    · rw [h6]
      refine ⟨?_, fun m hm => ?_, fun _ _ =>
        ⟨Or.inl h4, fun _ => Or.inr ⟨2, _, le_rfl, rfl⟩⟩⟩
      · have : s.col i = 1 ∨ s.col i = 2 := by
          generalize s.col i = x at h4
          revert h4; revert x; decide
        rcases this with h7 | h7
        · exact Or.inr (Or.inl ⟨h7, Or.inr ⟨h5, by simp⟩⟩)
        · exact Or.inr (Or.inr ⟨h7, h5, by simp⟩)
      · rcases hm with hm | ⟨z, y, _, hm⟩
        · exact Or.inl hm
        · rw [h0] at hm; cases hm
  · have hle : s.col i ≤ x := by
      unfold RSt at hi
      rw [h0] at hi
      rcases hi with ⟨h4, _⟩ | ⟨h4, ⟨h5, _⟩ | ⟨_, h6⟩⟩ | ⟨h4, _, h6⟩
      · rw [h4]; exact Fin.zero_le _
      · cases h5
      · simp only [reduceCtorEq, false_or, APh.pend.injEq] at h6
        rw [h4, h6.1]; decide
      · simp only [reduceCtorEq, false_or, or_false, APh.pend.injEq] at h6
        rw [h4, h6.1]
    rw [h1, h2, h3]
    refine ⟨?_, fun m hm => ?_, fun _ hid => ?_⟩
    · unfold RSt at hi ⊢
      rw [h0] at hi
      rcases hi with ⟨h4, h5, h6⟩ | ⟨h4, ⟨h5, _⟩ | ⟨h5, h6⟩⟩ | ⟨h4, h5, h6⟩
      · simp only [reduceCtorEq, false_or, or_false, APh.pend.injEq] at h6
        rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · exact Or.inl ⟨h6, h5, by simp [h7]⟩
        · exact Or.inr (Or.inl ⟨h6, Or.inl ⟨by rw [h7], by
            rw [h5]; exact left_mem_segment ℝ _ _⟩⟩)
      · cases h5
      · simp only [reduceCtorEq, false_or, APh.pend.injEq] at h6
        exact Or.inr (Or.inr ⟨h6.1, h5, by simp [h6.2]⟩)
      · simp only [reduceCtorEq, false_or, or_false, APh.pend.injEq] at h6
        exact Or.inr (Or.inr ⟨h6.1, h5, by simp [h6.2]⟩)
    · rcases hm with hm | ⟨z, y', hz, hm⟩
      · exact Or.inl (hm.trans hle)
      · rw [h0] at hm
        cases hm
        exact Or.inl hz
    · rw [h0] at hid; cases hid
  · rw [h1, h2, h3]
    refine ⟨?_, fun m hm => ?_, fun _ hid => ?_⟩
    · unfold RSt at hi ⊢
      rw [h0] at hi
      rcases hi with ⟨h4, h5, h6⟩ | ⟨h4, ⟨h5, _⟩ | ⟨_, h6⟩⟩ | ⟨h4, h5, h6⟩
      · simp only [reduceCtorEq, false_or, APh.move.injEq] at h6
        exact Or.inl ⟨h4, h6, by simp⟩
      · simp only [APh.move.injEq] at h5
        exact Or.inr (Or.inl ⟨h4, Or.inr ⟨h5, by simp⟩⟩)
      · simp at h6
      · simp only [reduceCtorEq, false_or, APh.move.injEq] at h6
        exact Or.inr (Or.inr ⟨h4, h6, by simp⟩)
    · rcases hm with hm | ⟨z, y', _, hm⟩
      · exact Or.inl hm
      · rw [h0] at hm; cases hm
    · rw [h0] at hid; cases hid

/-- A strictly convex polygon with its smallest enclosing circle. -/
theorem exists_geo {n : ℕ} (hn : 3 ≤ n) {c : Config n} (h : Convex n c) : ∃ o r, Geo c o r := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨o, r, hC⟩ := exists_isC (Finset.univ.image c) (Finset.univ_nonempty.image c)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hC
  refine ⟨o, r, h.1, h.2, hC, ?_⟩
  by_contra hr
  have h0 : ∀ i, c i = o := fun i => dist_le_zero.1 ((hC.1 _ ⟨i, rfl⟩).trans (not_lt.1 hr))
  have := h.1 ((h0 ⟨0, by omega⟩).trans (h0 ⟨1, by omega⟩).symm)
  simp at this

/-- The invariant holds during the whole phase. -/
theorem cInv_run {n : ℕ} {o : P} {r : ℝ} (f : Fin n → Frame) (s₀ : ASt n (Fin 3))
    (ev : ℕ → Ev n P) (G : Geo s₀.pos o r) (hq : Quiet 0 s₀) (t : ℕ) :
    CInv s₀.pos o r (arun circleRule f s₀ ev t) := by
  induction t with
  | zero =>
    intro i
    obtain ⟨h1, h2⟩ := hq i
    refine Or.inl ⟨h1, rfl, ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h2))
  | succ t ih => exact fun i => (ih.step G f (ev t) i).1

/-- **Circle formation** from a strictly convex polygon in constantly many epochs. -/
theorem circle_phase :
    Solvable Convex OnCircle := by
  refine ⟨Fin 3, inferInstance, circleRule, 0, 2, 2, by decide, fun V => rfl, ?_, ?_⟩
  · intro n hn f s₀ ev hq hpre t i hi hsee
    obtain ⟨o, r, G⟩ := exists_geo hn hpre
    have I := cInv_run f s₀ ev G hq t
    generalize arun circleRule f s₀ ev t = s at *
    have hlast : ∀ k, s.col k = 2 → s.pos k = radial o r (s₀.pos k) ∧
        (s.ph k = .idle ∨ s.ph k = .pend 2 (s.pos k) ∨ s.ph k = .move (s.pos k)) := by
      intro k hk
      rcases I k with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩
      · rw [hk] at h; exact absurd h (by decide)
      · rw [hk] at h; exact absurd h (by decide)
      · exact ⟨h1, by rw [h1]; exact h2⟩
    have hall : ∀ j, s.col j = 2 := by
      intro j
      by_cases hij : i = j
      · rw [← hij]; exact hi
      · rcases G.nearest I.onWay hij with h | ⟨k, h1, h2⟩
        · exact hsee j h
        · rw [(hlast k (hsee k h1)).1, G.dist_radial] at h2
          exact absurd h2 (lt_irrefl _)
    exact ⟨fun j => ⟨hall j, (hlast j (hall j)).2⟩, G.injective I.onWay, o, r, G.pos, fun j => by
      rw [(hlast j (hall j)).1, G.dist_radial]⟩
  · intro n hn f s₀ ev hq hpre s T hep i
    obtain ⟨o, r, G⟩ := exists_geo hn hpre
    have I := cInv_run f s₀ ev G hq
    have keep : ∀ m t t', t ≤ t' →
        Reached m ((arun circleRule f s₀ ev t).col i) ((arun circleRule f s₀ ev t).ph i) →
        Reached m ((arun circleRule f s₀ ev t').col i) ((arun circleRule f s₀ ev t').ph i) := by
      intro m t t' htt h
      induction t', htt using Nat.le_induction with
      | base => exact h
      | succ t' _ ih => exact ((I t').step G f (ev t') i).2.1 m ih
    have mono : ∀ m t t', t ≤ t' → m ≤ (arun circleRule f s₀ ev t).col i →
        m ≤ (arun circleRule f s₀ ev t').col i := by
      intro m t t' htt h
      induction t', htt using Nat.le_induction with
      | base => exact h
      | succ t' _ ih =>
        rcases next_robot circleRule f (arun circleRule f s₀ ev t') (ev t') i with
          ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨x, y, h0, h1, h2, h3⟩ | ⟨_, _, h1, _⟩
        · exact ih.trans h1.symm.le
        · exact ih.trans h1.symm.le
        · rcases ((I t').step G f (ev t') i).2.1 m (Or.inl ih) with h4 | ⟨z, w, _, h4⟩
          · exact h4
          · rw [h3] at h4; cases h4
        · exact ih.trans h1.symm.le
    have epoch : ∀ m u v, AEpoch (arun circleRule f s₀ ev) ev u v →
        (∀ a, u ≤ a → ev a = .look i → (arun circleRule f s₀ ev a).ph i = .idle →
          Reached m ((arun circleRule f s₀ ev (a + 1)).col i)
            ((arun circleRule f s₀ ev (a + 1)).ph i)) →
        m ≤ (arun circleRule f s₀ ev v).col i := by
      rintro m u v ⟨_, h⟩ hlook
      obtain ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, h6, y, h7⟩ := h i
      have hab : a + 1 ≤ b := by
        rcases Nat.lt_or_ge a b with h | h
        · exact h
        · rw [le_antisymm h2 h, h7] at h5; cases h5
      rcases keep m _ _ hab (hlook a h1 h4 h5) with h8 | ⟨z, w, _, h8⟩
      · exact mono m b v h3.le h8
      · rw [h7] at h8; cases h8
    obtain ⟨u, hu, w, hw, hwT⟩ := hep
    have e1 := epoch 1 s u hu fun a _ h1 h2 => (((I a).step G f (ev a) i).2.2 h1 h2).1
    have e2 := epoch 2 u w hw fun a ha h1 h2 =>
      (((I a).step G f (ev a) i).2.2 h1 h2).2 (mono 1 u a ha e1)
    have e3 := mono 2 w T hwT e2
    exact le_antisymm (Fin.le_last _) e3

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
