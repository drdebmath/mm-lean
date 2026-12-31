module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The direct rule for circle formation: directions along a move

Vectors are positions relative to the centre of the smallest enclosing circle.  `dir v` is the unit
vector of `v`.  A robot has a fixed *home* direction `h`; its move ends at `y`, and its position
`x` lies in the cone of `h` and `y`.  Along the move its direction turns monotonically away from
`h`.  Own argument (hub task #6903), not taken from a paper.

| statement | Lean name | status |
|---|---|---|
| a nonnegative combination of `a` and `b` is no farther in direction from `a` than `b` | `dir_cone_le` | PROVED |
| what one robot keeps along its move | `OneOk`, `OneOk.move` | DEFINED, PROVED |
| the direction turns monotonically away from home | `OneOk.le`, `OneOk.mono` | PROVED |
| on its home ray a robot moves only outwards | `OneOk.same_or_on`, `OneOk.move_on` | PROVED |
| robots that share a home ray, one behind the other | `Behind`, `Behind.move_self`, `Behind.move_ahead` | DEFINED, PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CircleFormation.DirectRule

open MobilityMatters.Plane

/-- The direction of a vector: its unit vector (`0` for the zero vector). -/
noncomputable def dir (v : P) : P := ‖v‖⁻¹ • v

/-- The direction of a nonzero vector has length `1`. -/
theorem norm_dir {v : P} (hv : v ≠ 0) : ‖dir v‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- A vector is its length times its direction. -/
theorem norm_smul_dir (v : P) : ‖v‖ • dir v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- A positive multiple has the same direction. -/
theorem dir_smul {t : ℝ} (ht : 0 < t) (v : P) : dir (t • v) = dir v := by
  rw [dir, dir, norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

/-- A unit vector is its own direction. -/
theorem dir_unit {a : P} (ha : ‖a‖ = 1) : dir a = a := by rw [dir, ha]; simp

/-- A positive multiple of a unit vector has that vector as its direction. -/
theorem dir_smul_unit {a : P} (ha : ‖a‖ = 1) {t : ℝ} (ht : 0 < t) : dir (t • a) = a := by
  rw [dir_smul ht, dir_unit ha]

/-- A vector of direction `h` is its length times `h`. -/
theorem eq_smul_of_dir {v h : P} (hd : dir v = h) : v = ‖v‖ • h := by
  rw [← hd, norm_smul_dir]

/-- A vector with a positive inner product is not zero. -/
theorem ne_zero_of_inner_pos {h x : P} (hx : 0 < inner ℝ h x) : x ≠ 0 := by
  rintro rfl; simp at hx

/-- The squared distance of two unit vectors, by their inner product. -/
theorem norm_sub_sq_unit {a b : P} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖ ^ 2 = 2 - 2 * inner ℝ a b := by
  rw [norm_sub_sq_real, ha, hb]; ring

/-- A nonzero combination `s a + t b` with `s, t ≥ 0` has a direction no farther from the unit
vector `a` than the direction of `b`, when the angle of `a` and `b` is at most a right angle. -/
theorem dir_cone_le {a b x : P} (ha : ‖a‖ = 1) (hb : b ≠ 0) (hab : 0 ≤ inner ℝ a b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x = s • a + t • b) (hx0 : x ≠ 0) :
    ‖dir x - a‖ ≤ ‖dir b - a‖ := by
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hN : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 := norm_sub_sq_unit (norm_dir hx0) ha
  have h2 := norm_sub_sq_unit (norm_dir hb) ha
  have e1 : inner ℝ (dir x) a = ‖x‖⁻¹ * (s + t * inner ℝ a b) := by
    rw [dir, real_inner_smul_left, hx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, real_inner_comm b a]
    ring
  have e2 : inner ℝ (dir b) a = ‖b‖⁻¹ * inner ℝ a b := by
    rw [dir, real_inner_smul_left, real_inner_comm b a]
  have hkB : inner ℝ a b ≤ ‖b‖ := by
    have := real_inner_le_norm a b
    rwa [ha, one_mul] at this
  have hNle : ‖x‖ ≤ s + t * ‖b‖ := by
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, ha, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, mul_one]
  have key : ‖b‖⁻¹ * inner ℝ a b ≤ ‖x‖⁻¹ * (s + t * inner ℝ a b) := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hB hN]
    nlinarith [mul_le_mul_of_nonneg_left hNle hab, mul_le_mul_of_nonneg_left hkB hs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, h2, e1, e2]
  linarith

/-- What one robot keeps: home direction `h`, position `x`, end `y` of its pending move (`y = x`
when it is idle), all relative to the centre of the circle of radius `R`. -/
structure OneOk (R : ℝ) (h x y : P) : Prop where
  unit : ‖h‖ = 1
  hx : 0 < inner ℝ h x
  hy : 0 < inner ℝ h y
  nx : ‖x‖ ≤ R
  ny : ‖y‖ ≤ R
  cone : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • h + β • y
  land : ‖x‖ = R → y = x
  out : dir y = h → ‖x‖ ≤ ‖y‖

namespace OneOk

variable {R : ℝ} {h x y : P}

/-- The robot is not at the centre. -/
theorem x_ne (o : OneOk R h x y) : x ≠ 0 := ne_zero_of_inner_pos o.hx
/-- The move does not end at the centre. -/
theorem y_ne (o : OneOk R h x y) : y ≠ 0 := ne_zero_of_inner_pos o.hy

/-- The end of the move is at least as far from home, in direction, as the position. -/
theorem le (o : OneOk R h x y) : ‖dir x - h‖ ≤ ‖dir y - h‖ := by
  obtain ⟨α, β, hα, hβ, e⟩ := o.cone
  exact dir_cone_le o.unit o.y_ne o.hy.le hα hβ e o.x_ne

/-- A robot whose move ends on its home ray is on its home ray. -/
theorem on_of_on (o : OneOk R h x y) (hy : dir y = h) : dir x = h := by
  have := o.le
  rw [hy, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- A strictly intermediate point of a move is strictly inside the circle, so a robot that reaches
the circle has ended its move. -/
theorem _root_.MobilityMatters.Survey.CircleFormation.DirectRule.segment_on_circle {R : ℝ} {x y x' : P}
    (nx : ‖x‖ ≤ R) (ny : ‖y‖ ≤ R) (hx' : x' ∈ segment ℝ x y) (hR : ‖x'‖ = R) :
    x' = x ∨ x' = y := by
  by_cases hxy : x = y
  · subst hxy; rw [segment_same] at hx'; exact Or.inl hx'
  by_contra hcon
  rw [not_or] at hcon
  have hop : x' ∈ openSegment ℝ x y := mem_openSegment_of_ne_left_right
    (Ne.symm hcon.1) (Ne.symm hcon.2) hx'
  obtain ⟨a, b, ha, hb, hab, e⟩ := hop
  have := norm_combo_lt_of_ne nx ny hxy ha hb hab
  rw [e] at this
  linarith

/-- The robot's facts are kept along its move. -/
theorem move (o : OneOk R h x y) {x' : P} (hx' : x' ∈ segment ℝ x y) : OneOk R h x' y := by
  have hseg := hx'
  obtain ⟨a, b, ha, hb, hab, e⟩ := hx'
  have hn : ‖x'‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    rw [← e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have nx' : ‖x'‖ ≤ R := by
    have e1 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left o.nx ha, mul_le_mul_of_nonneg_left o.ny hb]
  refine ⟨o.unit, ?_, o.hy, nx', o.ny, ?_, ?_, ?_⟩
  · rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.eq_or_lt with h0 | h0
    · have : b = 1 := by linarith
      rw [← h0, this]; simpa using o.hy
    · have := mul_pos h0 o.hx
      have := mul_nonneg hb o.hy.le
      linarith
  · obtain ⟨α, β, hα, hβ, e'⟩ := o.cone
    refine ⟨a * α, a * β + b, mul_nonneg ha hα, add_nonneg (mul_nonneg ha hβ) hb, ?_⟩
    rw [← e, e']; module
  · intro hR
    rcases segment_on_circle o.nx o.ny hseg hR with h1 | h1
    · rw [h1]; exact o.land (h1 ▸ hR)
    · exact h1.symm
  · intro hd
    have := o.out hd
    have e1 : a * ‖y‖ + b * ‖y‖ = ‖y‖ := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left this ha]

/-- The direction of a moving robot turns monotonically away from home. -/
theorem mono (o : OneOk R h x y) {x' : P} (hx' : x' ∈ segment ℝ x y) :
    ‖dir x - h‖ ≤ ‖dir x' - h‖ := by
  have o' := o.move hx'
  obtain ⟨a, b, ha, hb, hab, e⟩ := hx'
  obtain ⟨α, β, hα, hβ, e'⟩ := o.cone
  rcases hβ.eq_or_lt with h0 | h0
  · have hα' : 0 < α := by
      rcases hα.eq_or_lt with h1 | h1
      · exact absurd (by rw [e', ← h0, ← h1]; simp) o.x_ne
      · exact h1
    have : dir x = h := by
      rw [e', ← h0, zero_smul, add_zero, dir_smul_unit o.unit hα']
    rw [this, sub_self, norm_zero]; exact norm_nonneg _
  · have hc : 0 < a * β + b := by
      rcases ha.eq_or_lt with h1 | h1
      · have : b = 1 := by linarith
        rw [← h1, this]; norm_num
      · have := mul_pos h1 h0; linarith
    have e2 : (a * β + b) • x = (b * α) • h + β • x' := by
      rw [← e]
      calc (a * β + b) • x = (a * β) • x + b • x := by module
        _ = (a * β) • x + b • (α • h + β • y) := by rw [← e']
        _ = _ := by module
    refine dir_cone_le o.unit o'.x_ne o'.hx.le (s := (b * α) / (a * β + b)) (t := β / (a * β + b))
      (by positivity) (by positivity) ?_ o.x_ne
    calc x = (a * β + b)⁻¹ • ((a * β + b) • x) := by
          rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = _ := by rw [e2, smul_add, smul_smul, smul_smul]; congr 2 <;> ring

/-- A robot that was on its home ray and still is has not moved, or its move ends on that ray. -/
theorem same_or_on (o : OneOk R h x y) {x' : P} (hx' : x' ∈ segment ℝ x y) (h1 : dir x = h)
    (h2 : dir x' = h) : x' = x ∨ dir y = h := by
  obtain ⟨a, b, ha, hb, hab, e⟩ := hx'
  have ex := eq_smul_of_dir h1
  have ex' := eq_smul_of_dir h2
  have hself : inner ℝ h h = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, o.unit]; norm_num
  rcases hb.eq_or_lt with h0 | h0
  · left
    have : a = 1 := by linarith
    rw [← e, ← h0, this]; simp
  · right
    have e3 : y = ((‖x'‖ - a * ‖x‖) / b) • h := by
      have : b • y = (‖x'‖ - a * ‖x‖) • h := by
        rw [sub_smul, ← ex', mul_smul, ← ex, ← e]; abel
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
    have hp := o.hy
    rw [e3, real_inner_smul_right, hself, mul_one] at hp
    rw [e3]; exact dir_smul_unit o.unit hp

/-- A robot that was on its home ray and still is has moved outwards or not at all. -/
theorem move_on (o : OneOk R h x y) {x' : P} (hx' : x' ∈ segment ℝ x y) (h1 : dir x = h)
    (h2 : dir x' = h) : ‖x‖ ≤ ‖x'‖ := by
  rcases o.same_or_on hx' h1 h2 with hs | hd
  · rw [hs]
  obtain ⟨a, b, ha, hb, hab, e⟩ := hx'
  have ex := eq_smul_of_dir h1
  have ey := eq_smul_of_dir hd
  have e4 : x' = (a * ‖x‖ + b * ‖y‖) • h := by
    rw [← e]
    conv_lhs => rw [ex, ey]
    module
  have e5 : ‖x'‖ = a * ‖x‖ + b * ‖y‖ := by
    rw [e4, norm_smul, o.unit, mul_one, Real.norm_of_nonneg (by positivity)]
  have e1 : a * ‖x‖ + b * ‖x‖ = ‖x‖ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left (o.out hd) hb]

end OneOk

/-- Robot at `x` (move ending at `y`) is behind the robot at `z` of the same home ray `h`.  While the
robot ahead is on the ray inside the circle, the one behind waits on the ray; when it has landed on
the ray, the one behind is not at its place and will not go there; when it has turned away, the one
behind stays within a quarter of its turn. -/
structure Behind (R : ℝ) (h x y z : P) : Prop where
  wait : dir z = h → ‖z‖ < R → y = x ∧ dir x = h ∧ ‖x‖ < ‖z‖
  landed : dir z = h → ‖z‖ = R → (dir x = h → ‖x‖ < R) ∧ (y = x ∨ dir y ≠ h)
  turned : dir z ≠ h → ‖dir y - h‖ ≤ ‖dir z - h‖ / 4

namespace Behind

variable {R : ℝ} {h x y z w : P}

/-- The robot behind makes a partial move: `Behind` is kept. -/
theorem move_self (b : Behind R h x y z) (o : OneOk R h x y) {x' : P} (hx' : x' ∈ segment ℝ x y) :
    Behind R h x' y z := by
  have same : y = x → x' = x := by
    rintro rfl; rwa [segment_same, Set.mem_singleton_iff] at hx'
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, b.turned⟩
  · obtain ⟨e, r⟩ := b.wait h1 h2
    rw [same e]; exact ⟨e, r⟩
  · obtain ⟨p, q⟩ := b.landed h1 h2
    refine ⟨fun hd => ?_, ?_⟩
    · refine lt_of_le_of_ne (o.move hx').nx fun hR => ?_
      have e := (o.move hx').land hR
      rcases q with q | q
      · have := same q
        rw [this] at hd hR
        exact (p hd).ne hR
      · exact q (e ▸ hd)
    · rcases q with q | q
      · left; rw [same q]; exact q
      · exact Or.inr q

/-- The robot ahead makes a partial move: `Behind` is kept. -/
theorem move_ahead (b : Behind R h x y z) (o : OneOk R h z w) {z' : P} (hz' : z' ∈ segment ℝ z w) :
    Behind R h x y z' := by
  have back : dir z' = h → dir z = h := fun hd => by
    have := o.mono hz'
    rw [hd, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · have hle := o.move_on hz' (back h1) h1
    obtain ⟨p, q, r⟩ := b.wait (back h1) (lt_of_le_of_lt hle h2)
    exact ⟨p, q, lt_of_lt_of_le r hle⟩
  · rcases o.nx.lt_or_eq with hlt | heq
    · obtain ⟨p, q, r⟩ := b.wait (back h1) hlt
      exact ⟨fun _ => r.trans hlt, Or.inl p⟩
    · exact b.landed (back h1) heq
  · by_cases hz : dir z = h
    · rcases o.nx.lt_or_eq with hlt | heq
      · obtain ⟨p, q, -⟩ := b.wait hz hlt
        rw [p, q, sub_self, norm_zero]; positivity
      · exfalso
        rw [o.land heq, segment_same, Set.mem_singleton_iff] at hz'
        exact h1 (hz' ▸ hz)
    · have := b.turned hz
      have := o.mono hz'
      linarith

end Behind

end MobilityMatters.Survey.CircleFormation.DirectRule
