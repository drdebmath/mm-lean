module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Mamino square plans: Non-convex relabelling and altitude foot

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Non-convex, p. 4 | `nonConvex_plan_exists` | PROVED |

Its conclusion is the corresponding plan of `AsyncSquarePlans.lean`, unfolded; that file imports this one.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- Membership in the closed segment `[a, b]` as an explicit convex combination: `z ∈ segment ℝ a b` iff there are weights `u, v ≥ 0` with `u + v = 1` and `u • a + v • b = z`. -/
private theorem nonConvexPlan_segment_iff (a b z : P) :
    z ∈ segment ℝ a b ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u • a + v • b = z := by
  first
  | rfl
  | simp only [segment, Set.mem_image, Set.mem_setOf_eq, Prod.exists,
      and_assoc, and_left_comm, and_comm, eq_comm]

/-- Nesting of a triangle point: if `z = u • a + v • b + w • c` with non-negative weights summing to `1`, then `z` lies on a segment from `a` to some point `p` of the opposite side `[b, c]`. If `v + w = 0` then `z = a` and `p = b` is used. -/
private theorem nonConvexPlan_nest {a b c z : P} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hz : u • a + v • b + w • c = z) :
    ∃ p ∈ segment ℝ b c, z ∈ segment ℝ a p := by
  by_cases h : v + w = 0
  · have hv' : v = 0 := by linarith
    have hw' : w = 0 := by linarith
    have hu' : u = 1 := by linarith
    have hz' : a = z := by
      simpa only [hu', hv', hw', one_smul, zero_smul, add_zero] using hz
    refine ⟨b, left_mem_segment ℝ b c, ?_⟩
    rw [← hz']
    exact left_mem_segment ℝ a b
  · have hnonneg : 0 ≤ v + w := add_nonneg hv hw
    have hmul (r : ℝ) : (v + w) * (r / (v + w)) = r := by
      rw [mul_comm, div_mul_cancel₀ _ h]
    let p : P := (v / (v + w)) • b + (w / (v + w)) • c
    refine ⟨p, (nonConvexPlan_segment_iff b c p).2 ?_,
      (nonConvexPlan_segment_iff a p z).2 ?_⟩
    · refine ⟨v / (v + w), w / (v + w), div_nonneg hv hnonneg,
        div_nonneg hw hnonneg, ?_, rfl⟩
      rw [← add_div, div_self h]
    · refine ⟨u, v + w, hu, hnonneg, by linarith only [hsum], ?_⟩
      simpa only [p, smul_add, smul_smul, hmul, add_assoc] using hz

/-- Cyclic relabelling of the non-convex hypothesis: if `a, b, c` are not collinear (`orient a b c ≠ 0`) and `z` lies on a segment from `a` to a point of `[b, c]`, then `orient b c a ≠ 0` and `z` lies on a segment from `b` to a point of `[c, a]`. -/
private theorem nonConvexPlan_rotate {a b c z : P}
    (h : orient a b c ≠ 0 ∧ ∃ p ∈ segment ℝ b c, z ∈ segment ℝ a p) :
    orient b c a ≠ 0 ∧ ∃ p ∈ segment ℝ c a, z ∈ segment ℝ b p := by
  obtain ⟨ho, p, hp, hz⟩ := h
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := (nonConvexPlan_segment_iff b c p).1 hp
  obtain ⟨s, t, hs, ht, hst, hz⟩ := (nonConvexPlan_segment_iff a _ z).1 hz
  refine ⟨fun hzero => ho ((orient_cyc a b c).trans hzero), ?_⟩
  refine nonConvexPlan_nest (mul_nonneg ht hu) (mul_nonneg ht hv) hs ?_ ?_
  · calc
      t * u + t * v + s = t * (u + v) + s := by ring
      _ = 1 := by rw [huv, mul_one, add_comm, hst]
  · calc
      (t * u) • b + (t * v) • c + s • a =
          s • a + t • (u • b + v • c) := by
        simp only [smul_add, smul_smul]
        abel
      _ = z := hz

/-- Squared Euclidean distance between `a` and `b`, as `sqDot (b - a) (b - a)`. -/
noncomputable def nonConvexPlan_sqLen (a b : P) : ℝ :=
  sqDot (b - a) (b - a)

/-- Altitude foot on the longest side: for three pairwise distinct points `a, b, c` where the sides `bc` and `ca` are no longer than `ab` (squared lengths), there is a point `p` strictly inside the open segment `(a, b)` such that `c - p` is orthogonal to `b - a`. -/
private theorem nonConvexPlan_foot {a b c : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : nonConvexPlan_sqLen b c ≤ nonConvexPlan_sqLen a b)
    (h₂ : nonConvexPlan_sqLen c a ≤ nonConvexPlan_sqLen a b) :
    ∃ p ∈ openSegment ℝ a b, sqDot (c - p) (b - a) = 0 := by
  let w := sqDot (b - a) (b - a)
  let s := sqDot (c - a) (b - a)
  change nonConvexPlan_sqLen b c ≤ w at h₁
  change nonConvexPlan_sqLen c a ≤ w at h₂
  have hw : 0 < w := dot_self_pos (sub_ne_zero.mpr hab.symm)
  have hcaPos : 0 < nonConvexPlan_sqLen c a := dot_self_pos (sub_ne_zero.mpr hac)
  have hbcPos : 0 < nonConvexPlan_sqLen b c := dot_self_pos (sub_ne_zero.mpr hbc.symm)
  have hcomm (u v : P) : sqDot u v = sqDot v u := by
    simp only [dot_eq]
    ring
  have hdiff (u v : P) :
      sqDot (u - v) (u - v) = sqDot u u + sqDot v v - 2 * sqDot u v := by
    rw [dot_sub u v (u - v), hcomm u (u - v), hcomm v (u - v),
      dot_sub u v u, dot_sub u v v, hcomm v u]
    ring
  have hlen : nonConvexPlan_sqLen b c = nonConvexPlan_sqLen c a + w - 2 * s := by
    change sqDot (c - b) (c - b) =
      sqDot (a - c) (a - c) + sqDot (b - a) (b - a) - 2 * sqDot (c - a) (b - a)
    rw [show c - b = (c - a) - (b - a) by abel, hdiff (c - a) (b - a),
      show a - c = -(c - a) by abel, dot_neg, dot_neg_r, neg_neg]
  have hs : 0 < s := by linarith only [h₁, hlen, hcaPos]
  have hsw : s < w := by linarith only [h₂, hlen, hbcPos]
  let t : ℝ := s / w
  have ht₀ : 0 < t := div_pos hs hw
  have ht₁ : t < 1 := (div_lt_iff₀ hw).2 (by simpa only [one_mul] using hsw)
  have htw : t * w = s := div_mul_cancel₀ s hw.ne'
  refine ⟨a + t • (b - a), ?_, ?_⟩
  · have hweights : ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v = 1 ∧
        u • a + v • b = a + t • (b - a) := by
      refine ⟨1 - t, t, sub_pos.mpr ht₁, ht₀, by ring, ?_⟩
      rw [sub_smul, one_smul, smul_sub]
      abel
    first
    | exact hweights
    | simpa only [openSegment, Set.mem_image, Set.mem_setOf_eq, Prod.exists,
        and_assoc, and_left_comm, and_comm, eq_comm] using hweights
  · calc
      sqDot (c - (a + t • (b - a))) (b - a) = s - t * w := by
        rw [show c - (a + t • (b - a)) = (c - a) - t • (b - a) by abel,
          dot_sub, dot_smul]
      _ = 0 := sub_eq_zero.mpr htw.symm

/-- Mamino2016Square §4, non-convex case: for an injective configuration `x` of four robots in the labelled non-convex class, there is a relabelling `e` of the robots, still in that class, and a destination configuration `d` where robot `3` moves to the foot `p` of the altitude from `y 2` onto the open segment `(y 0, y 1)` (with `y = x ∘ e`) and every other robot stays put. -/
theorem nonConvex_plan_exists {x : Config 4} (hx : Function.Injective x)
    (h : LabelledClass 3 x) :
    ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4), LabelledClass 3 (x ∘ e) ∧
      (fun y d : Config 4 => ∃ p ∈ openSegment ℝ (y 0) (y 1),
        sqDot (y 2 - p) (y 1 - y 0) = 0 ∧ d 3 = p ∧ ∀ j ≠ 3, d j = y j) (x ∘ e) d := by
  have hlabel : ∃ e : Fin 4 ≃ Fin 4, LabelledClass 3 (x ∘ e) ∧
      nonConvexPlan_sqLen (x (e 1)) (x (e 2)) ≤ nonConvexPlan_sqLen (x (e 0)) (x (e 1)) ∧
      nonConvexPlan_sqLen (x (e 2)) (x (e 0)) ≤ nonConvexPlan_sqLen (x (e 0)) (x (e 1)) := by
    let A := nonConvexPlan_sqLen (x 0) (x 1)
    let B := nonConvexPlan_sqLen (x 1) (x 2)
    let C := nonConvexPlan_sqLen (x 2) (x 0)
    have hmax : (B ≤ A ∧ C ≤ A) ∨ (C ≤ B ∧ A ≤ B) ∨ (A ≤ C ∧ B ≤ C) := by
      rcases le_total A B with hAB | hBA
      · rcases le_total B C with hBC | hCB
        · exact Or.inr (Or.inr ⟨hAB.trans hBC, hBC⟩)
        · exact Or.inr (Or.inl ⟨hCB, hAB⟩)
      · rcases le_total A C with hAC | hCA
        · exact Or.inr (Or.inr ⟨hAC, hBA.trans hAC⟩)
        · exact Or.inl ⟨hBA, hCA⟩
    have hrot := nonConvexPlan_rotate (a := x 0) (b := x 1) (c := x 2) (z := x 3)
      (show NonConvex x from h)
    let e : Fin 4 ≃ Fin 4 := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)
    have he₀ : e 0 = 1 := by rfl
    have he₁ : e 1 = 2 := by rfl
    have he₂ : e 2 = 0 := by rfl
    have he₃ : e 3 = 3 := by rfl
    rcases hmax with hA | hB | hC
    · exact ⟨Equiv.refl _, h, hA.1, hA.2⟩
    · refine ⟨e, ?_⟩
      change NonConvex (x ∘ e) ∧ _
      simpa only [NonConvex, Function.comp_apply, he₀, he₁, he₂, he₃] using
        And.intro hrot hB
    · let e' : Fin 4 ≃ Fin 4 := e.trans e
      have he₀' : e' 0 = 2 := by
        change e (e 0) = 2
        rw [he₀, he₁]
      have he₁' : e' 1 = 0 := by
        change e (e 1) = 0
        rw [he₁, he₂]
      have he₂' : e' 2 = 1 := by
        change e (e 2) = 1
        rw [he₂, he₀]
      have he₃' : e' 3 = 3 := by
        change e (e 3) = 3
        exact (congrArg (fun i : Fin 4 => e i) he₃).trans he₃
      refine ⟨e', ?_⟩
      change NonConvex (x ∘ e') ∧ _
      simpa only [NonConvex, Function.comp_apply, he₀', he₁', he₂', he₃'] using
        And.intro (nonConvexPlan_rotate hrot) hC
  obtain ⟨e, hclass, h₁, h₂⟩ := hlabel
  have hy : Function.Injective (x ∘ e) := hx.comp e.injective
  have hne {i j : Fin 4} (hij : i ≠ j) : (x ∘ e) i ≠ (x ∘ e) j :=
    fun heq => hij (hy heq)
  obtain ⟨p, hp, hperp⟩ := nonConvexPlan_foot
    (hne (by decide : (0 : Fin 4) ≠ 1)) (hne (by decide : (0 : Fin 4) ≠ 2))
    (hne (by decide : (1 : Fin 4) ≠ 2)) h₁ h₂
  refine ⟨e, fun j => if j = 3 then p else (x ∘ e) j, hclass, p, hp, hperp, ?_, ?_⟩
  · simp
  · intro j hj
    exact if_neg hj

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
