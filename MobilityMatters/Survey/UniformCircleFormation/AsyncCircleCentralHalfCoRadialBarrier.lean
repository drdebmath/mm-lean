module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# ASYNC uniform circle formation: a Co-radial turn avoids a waiting Half-disk turn

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.5–5.3.6, pp. 60–63 | `centralHalf_pending_turn_separation` | PROVED |

Proof notes. Let `c` be the centre and `q` a point of the offered segment from `y` with the ray of
`z`; then `θ(y, q) = θ(y, z)` and `θ(y, q) ≤ minGap/3`.
* `z` on the ray of `x`: `θ(y, q) = θ(y, x) > 0` (`x`, `y` are not on one ray), and
  `θ(y, x) ≥ minGap` since `x, y ∈ S`, a contradiction.
* `z` strictly on the positive side of the principal line, `y` strictly on the other side: `q` is on
  the positive side, so by linearity of `cross` a point `p` of `segment(y, q) ⊆ segment(y, d)` lies
  on the principal line, away from the centre; its ray is the ray of `a` or of `b`, whose angle from
  `y` is positive, hence at least `minGap`, contradicting `θ(y, p) ≤ minGap/3`.
* `z` positive, `y` on the line: `y` is on the ray opposite to `x`, so
  `θ(y, z) = π - θ(x, z) ≥ 2π/3`, while `θ(y, q) ≤ minGap/3 ≤ θ(x, y)/3 ≤ π/3`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- If `u` and `v` are nonzero and on the same ray, the angle from any vector `s` to `u` equals the angle from `s` to `v`. -/
theorem cpb_angle_sameRay {s u v : P} (h : SameRay ℝ u v) (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle s u = InnerProductGeometry.angle s v := by
  obtain ⟨k, hk, he⟩ := h.exists_pos_left hu hv
  rw [← he, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]

/-- Two vectors on one line through the origin (direction `w`) are proportional. -/
theorem cpb_parallel {w e X : P} (hw : w ≠ 0) (he : e ≠ 0) (hwe : cross w e = 0)
    (hwX : cross w X = 0) : ∃ t : ℝ, X = t • e := by
  have h0 : w.ofLp 0 * cross e X = 0 := by
    simp only [cross] at *; linear_combination (e.ofLp 0) * hwX - (X.ofLp 0) * hwe
  have h1 : w.ofLp 1 * cross e X = 0 := by
    simp only [cross] at *; linear_combination (e.ofLp 1) * hwX - (X.ofLp 1) * hwe
  have hc : cross e X = 0 := by
    by_contra hne
    apply hw
    have a0 : w.ofLp 0 = 0 := (mul_eq_zero.1 h0).resolve_right hne
    have a1 : w.ofLp 1 = 0 := (mul_eq_zero.1 h1).resolve_right hne
    ext i; fin_cases i
    · simpa using a0
    · simpa using a1
  have hee : dot e e ≠ 0 := by
    intro h
    exact he (chg_zero_of he (by simp only [cross]; ring) h)
  refine ⟨dot e X / dot e e, ?_⟩
  have hd : dot e (X - (dot e X / dot e e) • e) = dot e X - dot e X / dot e e * dot e e := by
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hz := chg_zero_of he (p := X - (dot e X / dot e e) • e)
    (by
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [cross] at hc
      linear_combination hc)
    (by rw [hd, div_mul_cancel₀ _ hee, sub_self])
  exact sub_eq_zero.1 hz

/-- If `u` and `v` differ from the centre of `S` and their vectors from the centre are not on one ray, the angle `theta S u v` is positive. -/
theorem cpb_theta_pos {S : Finset P} {u v : P} (_hu : u ≠ center S) (_hv : v ≠ center S)
    (h : ¬ SameRay ℝ (u - center S) (v - center S)) : 0 < theta S u v := by
  rcases lt_or_eq_of_le (EuclideanGeometry.angle_nonneg u (center S) v) with h' | h'
  · exact h'
  · exfalso
    apply h
    have h0 : InnerProductGeometry.angle (u - center S) (v - center S) = 0 := h'.symm
    obtain ⟨-, r, hr, he⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0
    rw [he]
    exact SameRay.sameRay_nonneg_smul_right _ hr.le

/-- If `u` and `v` lie in `S` and `theta S u v` is positive, then `minGap S` is at most `theta S u v`. -/
theorem cpb_gap_le {S : Finset P} {u v : P} (hu : u ∈ S) (hv : v ∈ S) (h : 0 < theta S u v) :
    minGap S ≤ theta S u v := by
  have hmem : theta S u v ∈
      ((S ×ˢ S).image fun q : P × P => theta S q.1 q.2).filter fun g => 0 < g :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨hu, hv⟩, rfl⟩, h⟩
  change (if h : (((S ×ˢ S).image fun q : P × P => theta S q.1 q.2).filter
    fun g => 0 < g).Nonempty then _ else 0) ≤ _
  rw [dite_eq_left ⟨_, hmem⟩]
  exact Finset.min'_le _ _ hmem

/-- A point on the ray of a point `e` of the principal line is at least `minGap` from a point `y`
strictly off that line. -/
theorem cpb_line_gap {S : Finset P} {w y e p : P} (hy : y ∈ S) (he : e ∈ S)
    (hyc : y ≠ center S) (hec : e ≠ center S) (hyneg : cross w (y - center S) < 0)
    (heline : cross w (e - center S) = 0) {t : ℝ} (ht : 0 < t)
    (hp : p - center S = t • (e - center S)) :
    minGap S ≤ theta S y p ∧ 0 < theta S y p := by
  have hpe : theta S y p = theta S y e := by
    show InnerProductGeometry.angle (y - center S) (p - center S) =
      InnerProductGeometry.angle (y - center S) (e - center S)
    rw [hp, InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  have hpos : 0 < theta S y e := cpb_theta_pos hyc hec (fun hs => by
    obtain ⟨k, hk, hke⟩ := hs.exists_pos_left (sub_ne_zero.2 hyc) (sub_ne_zero.2 hec)
    have h2 := congrArg (cross w) hke
    rw [ch4_cross_smul_right, heline] at h2
    have := mul_neg_of_pos_of_neg hk hyneg
    linarith)
  rw [hpe]
  exact ⟨cpb_gap_le hy he hpos, hpos⟩

/-- A Co-radial turn constrained by the current angular gap avoids the other
robot's waiting Half-disk turn on the old principal line. -/
theorem centralHalf_pending_turn_separation {S : Finset P} {a b w x y d z : P}
    (ha : a ∈ S) (hb : b ∈ S) (hA : Antipodal S a b) (hR : 0 < radius S)
    (hw : w ≠ 0) (haLine : cross w (a - center S) = 0)
    (hx : x ∈ S) (hy : y ∈ S) (hxAway : x ≠ center S) (hyAway : y ≠ center S)
    (hxLine : cross w (x - center S) = 0) (hySide : cross w (y - center S) ≤ 0)
    (hxy : ¬ SameRay ℝ (x - center S) (y - center S))
    (hseg : ∀ q ∈ segment ℝ y d, q ≠ center S ∧ theta S y q ≤ minGap S / 3)
    (hzAway : z ≠ center S)
    (hz : SameRay ℝ (x - center S) (z - center S) ∨
      (0 < cross w (z - center S) ∧ theta S x z ≤ Real.pi / 3)) :
    ∀ q ∈ segment ℝ y d, ¬ SameRay ℝ (q - center S) (z - center S) := by
  intro q hq hqz
  obtain ⟨hqc, hθq⟩ := hseg q hq
  have hq0 : q - center S ≠ 0 := sub_ne_zero.2 hqc
  have hz0 : z - center S ≠ 0 := sub_ne_zero.2 hzAway
  have hx0 : x - center S ≠ 0 := sub_ne_zero.2 hxAway
  have hθqz : theta S y q = theta S y z := cpb_angle_sameRay (s := y - center S) hqz hq0 hz0
  have hxyp : 0 < theta S x y := cpb_theta_pos hxAway hyAway hxy
  have hgxy : minGap S ≤ theta S x y := cpb_gap_le hx hy hxyp
  rcases hz with hxz | ⟨hzpos, hxz⟩
  · have h1 : theta S y z = theta S y x :=
      (cpb_angle_sameRay (s := y - center S) hxz hx0 hz0).symm
    have h2 : theta S y x = theta S x y := EuclideanGeometry.angle_comm _ _ _
    linarith
  · rcases lt_or_eq_of_le hySide with hyneg | hyline
    · -- `q` is on the positive side
      have hqpos : 0 < cross w (q - center S) := by
        obtain ⟨k, hk, hke⟩ := hqz.exists_pos_left hq0 hz0
        have h2 := congrArg (cross w) hke
        rw [ch4_cross_smul_right] at h2
        by_contra hn
        push Not at hn
        have := mul_nonpos_of_nonneg_of_nonpos hk.le hn
        linarith
      set A := cross w (y - center S) with hAdef
      set B := cross w (q - center S) with hBdef
      have hAB : A - B < 0 := by linarith
      set s0 := A / (A - B) with hs0
      have hs00 : 0 ≤ s0 := div_nonneg_of_nonpos hyneg.le hAB.le
      have hs01 : s0 ≤ 1 := by
        rw [hs0, div_le_iff_of_neg hAB]; linarith
      set p := y + s0 • (q - y) with hpdef
      have hpyq : p ∈ segment ℝ y q := by
        rw [segment_eq_image']; exact ⟨s0, ⟨hs00, hs01⟩, rfl⟩
      have hpyd : p ∈ segment ℝ y d :=
        (convex_segment y d).segment_subset (left_mem_segment ℝ y d) hq hpyq
      obtain ⟨hpc, hθp⟩ := hseg p hpyd
      have hpcross : cross w (p - center S) = A + s0 * (B - A) := by
        rw [hAdef, hBdef, hpdef]
        simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hpline : cross w (p - center S) = 0 := by
        rw [hpcross, hs0, show B - A = -(A - B) by ring, mul_neg, div_mul_cancel₀ _ hAB.ne]
        ring
      have hac : a ≠ center S := by
        intro h
        have h1 : dist a (center S) = radius S := hA.1
        rw [h, dist_self] at h1
        linarith
      have hbc : b ≠ center S := by
        intro h
        have h1 : dist b (center S) = radius S := hA.2.1
        rw [h, dist_self] at h1
        linarith
      have hba : b - center S = -(a - center S) := by rw [hA.2.2, neg_neg]
      have hbline : cross w (b - center S) = 0 := by
        rw [hba, ch4_cross_neg_right, haLine, neg_zero]
      obtain ⟨t, ht⟩ := cpb_parallel hw (sub_ne_zero.2 hac) haLine hpline
      rcases lt_trichotomy t 0 with htn | ht0 | htp
      · have hpb : p - center S = (-t) • (b - center S) := by
          rw [ht, hba, smul_neg, neg_smul, neg_neg]
        obtain ⟨hg, hpos⟩ := cpb_line_gap hy hb hyAway hbc hyneg hbline (neg_pos.2 htn) hpb
        linarith
      · exact hpc (sub_eq_zero.1 (by rw [ht, ht0, zero_smul]))
      · obtain ⟨hg, hpos⟩ := cpb_line_gap hy ha hyAway hac hyneg haLine htp ht
        linarith
    · -- `y` on the principal line, on the ray opposite to `x`
      obtain ⟨t, ht⟩ := cpb_parallel hw hx0 hxLine hyline
      rcases lt_trichotomy t 0 with htn | ht0 | htp
      · have hyz : theta S y z = Real.pi - theta S x z := by
          show InnerProductGeometry.angle (y - center S) (z - center S) =
            Real.pi - InnerProductGeometry.angle (x - center S) (z - center S)
          rw [ht, InnerProductGeometry.angle_smul_left_of_neg _ _ htn,
            InnerProductGeometry.angle_neg_left]
        have hpi : theta S x y ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
        have := Real.pi_pos
        linarith
      · exact hyAway (sub_eq_zero.1 (by rw [ht, ht0, zero_smul]))
      · exact hxy (by rw [ht]; exact SameRay.sameRay_nonneg_smul_right _ htp.le)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
