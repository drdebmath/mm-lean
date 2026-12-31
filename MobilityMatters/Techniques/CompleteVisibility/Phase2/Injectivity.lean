module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight

@[expose] public section

/-!
# Phase 2 of complete visibility: prove pairwise distinct final robot positions

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_injective` | PROVED (final positions of the parabolic construction) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- Moving a point `z` by `t` along the normal `e.n` of edge `e` changes the height over edge `f` by `t` times the inner product of the two unit normals: `f.height (z + t • e.n) = f.height z + t * ⟪f.n, e.n⟫`. -/
private theorem phase2_normal_shift {k : ℕ} {p : Fin k → P}
    (f e : Phase2Edge p) (z : P) (t : ℝ) :
    f.height (z + t • e.n) = f.height z + t * inner ℝ f.n e.n := by
  unfold Phase2Edge.height
  rw [show z + t • e.n - p f.a = (z - p f.a) + t • e.n by abel,
    inner_add_right, inner_smul_right]

/-- If robot `i` lies on the supporting line of edge `e` (`e.height (p i) = 0`) and is a face point of `e`, then it has convex coordinates `a, b ≥ 0` with `a + b = 1` and `a • p e.a + b • p e.b = p i`. Moreover `e.along (p i) = b * e.length` and `p i - p e.a = e.along (p i) • e.u`. -/
private theorem phase2_side_coordinates {k : ℕ} {p : Fin k → P}
    (e : Phase2Edge p) (i : Fin k) (h : e.height (p i) = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a • p e.a + b • p e.b = p i ∧
      e.along (p i) = b * e.length ∧
      p i - p e.a = e.along (p i) • e.u := by
  obtain ⟨a, b, ha, hb, hab, hp⟩ := e.face i h
  have hvec : p i - p e.a = (b * e.length) • e.u := by
    rw [seg_sub_aux hab hp, e.stop,
      show p e.a + e.length • e.u - p e.a = e.length • e.u by abel, smul_smul]
  have hx : e.along (p i) = b * e.length := by
    rw [Phase2Edge.along, hvec, inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
    ring
  exact ⟨a, b, ha, hb, hab, hp, hx, hx ▸ hvec⟩

/-- For a non-corner robot `i` of a Phase 2 layout `D`, its arc point lies strictly above its own side edge: `0 < (D.sideEdge i).height (D.arcPoint i)`. The height gained is the positive displacement `coeff * x * (length - x)` along the unit normal. -/
private theorem phase2_arc_own_height {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) (hi : i ∉ D.corners) :
    0 < (D.sideEdge i).height (D.arcPoint i) := by
  let e := D.sideEdge i
  have hs : e.height (p i) = 0 ∧ 0 < e.along (p i) ∧ e.along (p i) < e.length :=
    D.side i hi
  have hc : 0 < D.coeff :=
    div_pos D.clearance_pos (mul_pos (by norm_num) (pow_pos D.diameter_pos _))
  change 0 < e.height (p i + (D.coeff * e.along (p i) * (e.length - e.along (p i))) • e.n)
  rw [phase2_normal_shift, hs.1, real_inner_self_eq_norm_sq, e.unit_n]
  simpa using mul_pos (mul_pos hc hs.2.1) (sub_pos.mpr hs.2.2)

/-- For a non-corner robot `i` and any edge `j` other than `D.edgeAt i`, the arc point of `i` lies strictly on the inner side of edge `j`: `(D.edges j).height (D.arcPoint i) < 0`. The proof bounds the displacement by one hundredth of the corner clearance, scaled by the weight of the endpoints that lie strictly inside line `j`, against the depth of `p i` below `j`. -/
private theorem phase2_arc_other_height {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) (hi : i ∉ D.corners)
    (j : Fin D.m) (hj : D.edgeAt i ≠ j) :
    (D.edges j).height (D.arcPoint i) < 0 := by
  let e := D.sideEdge i
  let f := D.edges j
  let d := phase2Diameter D.cornerPoints
  let δ := phase2Clearance D.cornerPoints
  let x := e.along (p i)
  let y := e.length - x
  have hs : e.height (p i) = 0 ∧ 0 < x ∧ x < e.length := D.side i hi
  have hy : 0 < y := sub_pos.mpr hs.2.2
  have hd : 0 < d := D.diameter_pos
  have hδ : 0 < δ := D.clearance_pos
  have hc : 0 ≤ D.coeff := div_nonneg hδ.le (by positivity)
  obtain ⟨a, b, ha, hb, hab, hp, hx, -⟩ := phase2_side_coordinates e i hs.1
  change x = b * e.length at hx
  have hy' : y = a * e.length := by
    change e.length - x = a * e.length
    rw [hx, show a = 1 - b by linarith]
    ring
  have ha' : 0 < a := by
    by_contra! h
    exact hy.not_ge (hy' ▸ mul_nonpos_of_nonpos_of_nonneg h e.length_pos.le)
  have hb' : 0 < b := by
    by_contra! h
    exact hs.2.1.not_ge (hx ▸ mul_nonpos_of_nonpos_of_nonneg h e.length_pos.le)
  have hend : e.a ∈ D.corners ∧ e.b ∈ D.corners := D.ends (D.edgeAt i)
  have hlen : e.length ≤ d := by
    have hdist : dist (p e.b) (p e.a) = e.length := by
      rw [dist_eq_norm, e.stop,
        show p e.a + e.length • e.u - p e.a = e.length • e.u by abel,
        norm_smul, Real.norm_of_nonneg e.length_pos.le, e.unit_u, mul_one]
    rw [← hdist]
    exact D.dist_le_diameter _ hend.2 _ hend.1
  -- Keep the weight of each endpoint strictly inside the other supporting line.
  let weight (z : P) (w : ℝ) := if f.height z < 0 then w else 0
  let t := weight (p e.a) a + weight (p e.b) b
  have weight_nonneg (z : P) (w : ℝ) (hw : 0 ≤ w) : 0 ≤ weight z w := by
    unfold weight
    split
    · exact hw
    · exact le_rfl
  have hprod : a * b ≤ t := by
    change a * b ≤ weight (p e.a) a + weight (p e.b) b
    rcases D.unique_edge (D.edgeAt i) j hj with hA | hB
    · change f.height (p e.a) < 0 at hA
      rw [show weight (p e.a) a = a by simp [weight, hA]]
      exact (mul_le_of_le_one_right ha (by linarith)).trans
        (le_add_of_nonneg_right (weight_nonneg _ _ hb))
    · change f.height (p e.b) < 0 at hB
      rw [show weight (p e.b) b = b by simp [weight, hB], mul_comm a b]
      exact (mul_le_of_le_one_right hb (by linarith)).trans
        (le_add_of_nonneg_left (weight_nonneg _ _ ha))
  have ht : 0 < t := (mul_pos ha' hb').trans_le hprod
  have hcap : D.coeff * x * y ≤ δ * t / 100 := calc
    D.coeff * x * y = D.coeff * (a * b * e.length ^ 2) := by rw [hx, hy']; ring
    _ ≤ D.coeff * (t * d ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hprod (pow_le_pow_left₀ e.length_pos.le hlen 2) (sq_nonneg _) ht.le) hc
    _ = δ * t / 100 := by
      change (δ / (100 * d ^ 2)) * (t * d ^ 2) = _
      field_simp [hd.ne']
  have hnormal : inner ℝ f.n e.n ≤ 1 := by
    simpa [f.unit_n, e.unit_n] using real_inner_le_norm f.n e.n
  have hmove : f.height (D.arcPoint i) ≤ f.height (p i) + D.coeff * x * y := by
    change f.height (p i + (D.coeff * x * y) • e.n) ≤ _
    rw [phase2_normal_shift]
    exact add_le_add_right
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc hs.2.1.le) hy.le) hnormal) _
  have hbase : f.height (p i) = a * f.height (p e.a) + b * f.height (p e.b) := by
    have hv : p i - p f.a = a • (p e.a - p f.a) + b • (p e.b - p f.a) := by
      rw [← hp, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp only [Phase2Edge.height, hv, inner_add_right, inner_smul_right]
  have depth_bound (r : Fin k) (hr : r ∈ D.corners) (w : ℝ) (hw : 0 ≤ w) :
      w * f.height (p r) ≤ -(δ * weight (p r) w) := by
    unfold weight
    split
    · rename_i h
      have hclear : δ ≤ -f.height (p r) := D.clearance_le_depth j r hr h
      calc
        _ ≤ w * (-δ) :=
          mul_le_mul_of_nonneg_left (show f.height (p r) ≤ -δ by linarith) hw
        _ = _ := by ring
    · simpa using (mul_nonpos_of_nonneg_of_nonpos hw
        (show f.height (p r) ≤ 0 from f.supports r))
  have hdepth : f.height (p i) ≤ -(δ * t) := by
    rw [hbase]
    change _ ≤ -(δ * (weight (p e.a) a + weight (p e.b) b))
    rw [mul_add, neg_add]
    exact add_le_add (depth_bound _ hend.1 a ha) (depth_bound _ hend.2 b hb)
  change f.height (D.arcPoint i) < 0
  linarith only [hmove, hdepth, hcap, mul_pos hδ ht]

/-- The arc displacement is orthogonal to the side edge, so it does not change the coordinate along that edge: `(D.sideEdge i).along (D.arcPoint i) = (D.sideEdge i).along (p i)`. -/
private theorem phase2_arc_along {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    (D.sideEdge i).along (D.arcPoint i) = (D.sideEdge i).along (p i) := by
  let e := D.sideEdge i
  let t := D.coeff * e.along (p i) * (e.length - e.along (p i))
  change e.along (p i + t • e.n) = e.along (p i)
  unfold Phase2Edge.along
  rw [show p i + t • e.n - p e.a = (p i - p e.a) + t • e.n by abel,
    inner_add_right, inner_smul_right, e.orthogonal, mul_zero, add_zero]

/-- Phase 2 final positions are pairwise distinct: for a Phase 2 layout `D` over pairwise distinct positions `p`, the map `i ↦ (D.state 5 i).1` is injective. Corner robots stay at `p i` and the others move to arc points; the arc point of a non-corner robot differs from every `p j` (it is strictly above its own edge) and from arc points of robots on other edges (strictly inside the other edge), while arcs on the same edge keep their distinct along-coordinates. -/
theorem phase2_injective {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) :
    Function.Injective (fun i => (D.state 5 i).1) := by
  have hp : Function.Injective p := D.boundary.1.1.1
  have atCorner (i : Fin k) (hi : i ∈ D.corners) : (D.state 5 i).1 = p i := by
    simp [Phase2Layout.state, hi]
  have atSide (i : Fin k) (hi : i ∉ D.corners) : (D.state 5 i).1 = D.arcPoint i := by
    simp [Phase2Layout.state, hi]
  have separate (i j : Fin k) (hi : i ∉ D.corners) : D.arcPoint i ≠ p j := by
    intro h
    have hpos := phase2_arc_own_height D i hi
    rw [h] at hpos
    exact hpos.not_ge ((D.sideEdge i).supports j)
  intro i j hij
  change (D.state 5 i).1 = (D.state 5 j).1 at hij
  by_cases hi : i ∈ D.corners
  · rw [atCorner i hi] at hij
    by_cases hj : j ∈ D.corners
    · rw [atCorner j hj] at hij
      exact hp hij
    · rw [atSide j hj] at hij
      exact (separate j i hj hij.symm).elim
  · rw [atSide i hi] at hij
    by_cases hj : j ∈ D.corners
    · rw [atCorner j hj] at hij
      exact (separate i j hi hij).elim
    · rw [atSide j hj] at hij
      by_cases he : D.edgeAt i = D.edgeAt j
      · have he' : D.sideEdge i = D.sideEdge j := congrArg D.edges he
        obtain ⟨_, _, _, _, _, _, _, hvi⟩ :=
          phase2_side_coordinates (D.sideEdge i) i (D.side i hi).1
        obtain ⟨_, _, _, _, _, _, _, hvj⟩ :=
          phase2_side_coordinates (D.sideEdge j) j (D.side j hj).1
        have ht := phase2_arc_along D j
        rw [← he', ← hij, phase2_arc_along D i] at ht
        rw [← he', ← ht, ← hvi] at hvj
        exact hp (sub_left_inj.mp hvj.symm)
      · have hneg := phase2_arc_other_height D i hi (D.edgeAt j) he
        change (D.sideEdge j).height (D.arcPoint i) < 0 at hneg
        rw [hij] at hneg
        exact (hneg.not_gt (phase2_arc_own_height D j hj)).elim

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
