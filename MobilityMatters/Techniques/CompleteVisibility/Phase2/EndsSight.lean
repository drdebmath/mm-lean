module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Scout

@[expose] public section

/-!
# Phase 2, round 2: scout height, crossing and other scouts in round 2

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 (scout height) | `ends_scout_up` | PROVED |
| Sharma et al. (2016), pp. 339–342 (crossing near the scout) | `ends_cross` | PROVED |
| Sharma et al. (2016), pp. 339–342 (other scouts stay inside) | `ends_other_scout_in` | PROVED |

Proof (hub task #2086). The scout height is the product of the least distance to a side
neighbour (positive: a finite nonempty set of positive distances) and the least ratio
`y / (2 (y + |x| + extra))` over robots strictly inside the side line (nonempty because the
layout is not collinear). The segment from an inner robot `j` to the scout crosses the side line
at along-offset `h |x| / (h + y) ≤ dmin · y / 2 / (h + y) < dmin`. For a scout of another edge
`f`, an endpoint `r` of this edge lies strictly inside `f`; the crossing point of `[p r, X j]`
with `f` lies strictly between the old neighbours of `j`, so strictly inside the open edge `f`,
where this edge's height is negative (`unique_edge`); hence so is the height of `X j`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

variable {k : ℕ} {p : Fin k → P}

/-- Positions in round 2. -/
noncomputable abbrev endsPos (D : Phase2Layout p) (l : Fin k) : P := (D.state 2 l).1

open Classical in
/-- What robot `i` holds in round 2, in global coordinates: itself and the robots it sees. -/
noncomputable def endsSnap (D : Phase2Layout p) (i : Fin k) : Finset (P × Fin 4) :=
  (Finset.univ.filter fun j => j = i ∨ SeesOpaque (endsPos D) i j).image (D.state 2)

/-- The height above an edge's line is affine: for weights `a + b = 1` it of the combination `a • x + b • y` equals the same combination of the heights of `x` and `y`. -/
theorem es_height_comb (e : Phase2Edge p) {a b : ℝ} (hab : a + b = 1) (x y : P) :
    e.height (a • x + b • y) = a * e.height x + b * e.height y := by
  unfold Phase2Edge.height
  rw [show a • x + b • y - p e.a = a • (x - p e.a) + b • (y - p e.a) by
    linear_combination (norm := module) hab • p e.a]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- The along-offset on an edge's line is affine: for weights `a + b = 1` it of `a • x + b • y` equals `a` times the offset of `x` plus `b` times the offset of `y`. -/
theorem es_along_comb (e : Phase2Edge p) {a b : ℝ} (hab : a + b = 1) (x y : P) :
    e.along (a • x + b • y) = a * e.along x + b * e.along y := by
  unfold Phase2Edge.along
  rw [show a • x + b • y - p e.a = a • (x - p e.a) + b • (y - p e.a) by
    linear_combination (norm := module) hab • p e.a]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- A scout `i` moves in round 2 from `p i` along the unit normal of its side edge, by its scout height. -/
theorem es_pos (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    endsPos D i = p i + D.scoutHeight i • (D.sideEdge i).n := by
  simp [endsPos, Phase2Layout.state, hi.1, hi]

/-- For a scout, its round-2 position has height equal to the scout height above the side line, and the same along-offset as its old position `p i`. -/
theorem es_up_rel (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    (D.sideEdge i).height (endsPos D i) = D.scoutHeight i ∧
      (D.sideEdge i).along (endsPos D i) = (D.sideEdge i).along (p i) := by
  have h0 := (sc_side D hi.1).1
  have hn := sc_inner_n (D.sideEdge i) (endsPos D i) (p i)
  have hu := sc_inner_u (D.sideEdge i) (endsPos D i) (p i)
  rw [es_pos D hi] at hn hu ⊢
  rw [add_sub_cancel_left, real_inner_smul_right] at hn hu
  rw [real_inner_self_eq_norm_sq, (D.sideEdge i).unit_n, h0, one_pow, mul_one] at hn
  rw [(D.sideEdge i).orthogonal, mul_zero] at hu
  constructor <;> linarith

/-- For a scout, the least distance from `p i` to a side neighbour (`D.near i j`) is positive: the set is finite and nonempty, so the infimum is attained, and distinct robots have distinct positions. -/
theorem es_A_pos (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    0 < sInf {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} := by
  obtain ⟨-, j0, -, hj0⟩ := hi
  have hne : {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)}.Nonempty := ⟨_, j0, hj0, rfl⟩
  have hfin : {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)}.Finite :=
    (Set.finite_range fun j => dist (p i) (p j)).subset (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  obtain ⟨j, hj, hd⟩ := hne.csInf_mem hfin
  rw [hd]
  exact dist_pos.2 fun h => hj.1 (sc_inj D h)

/-- The least distance from `p i` to a side neighbour is at most the distance from `p i` to any particular side neighbour `l` (`D.near i l`): the set of distances is bounded below by `0`, so `sInf` is a lower bound of its members. -/
theorem es_A_le (D : Phase2Layout p) {i l : Fin k} (hl : D.near i l) :
    sInf {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} ≤ dist (p i) (p l) :=
  csInf_le ⟨0, by rintro _ ⟨j, -, rfl⟩; exact dist_nonneg⟩ ⟨l, hl, rfl⟩

/-- For a robot `j` strictly below the side line of `i` (`0 < scYg D i j`), the ratio `y / (2 (y + |x| + extra))` is positive: the numerator is positive and the denominator is positive because the extra term and `|x|` are nonnegative. -/
theorem es_B_elem (D : Phase2Layout p) (i j : Fin k) (hy : 0 < scYg D i j) :
    0 < scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j)) :=
  div_pos hy (by have := sc_Eg_nonneg D i j; have := abs_nonneg (scXg D i j); linarith)

/-- The least ratio `y / (2 (y + |x| + extra))` over robots strictly inside the side line of `i` is positive. The index set is nonempty because otherwise all robots would lie on the side line, contradicting that the layout is not collinear; it is finite, so the infimum is attained and `es_B_elem` applies. -/
theorem es_B_pos (D : Phase2Layout p) (i : Fin k) :
    0 < sInf {r : ℝ | ∃ j, 0 < scYg D i j ∧
      r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))} := by
  have hex : ∃ j, 0 < scYg D i j := by
    by_contra hc
    push Not at hc
    apply D.boundary.1.2
    rw [collinear_iff_of_mem (p₀ := p (D.sideEdge i).a) (Set.mem_range_self _)]
    refine ⟨(D.sideEdge i).u, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine ⟨(D.sideEdge i).along (p j), ?_⟩
    have hs : (D.sideEdge i).height (p j) ≤ 0 := (D.sideEdge i).supports j
    have hy := hc j
    simp only [scYg] at hy
    have h0 : (D.sideEdge i).height (p j) = 0 := by linarith
    have := sc_rel (D.sideEdge i) (p j) (p (D.sideEdge i).a)
    rw [(sc_edge_a (D.sideEdge i)).1, (sc_edge_a (D.sideEdge i)).2, h0] at this
    simp only [sub_zero, zero_smul, add_zero] at this
    rw [vadd_eq_add, ← this, sub_add_cancel]
  obtain ⟨j, hj⟩ := hex
  have hne : {r : ℝ | ∃ j, 0 < scYg D i j ∧
      r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))}.Nonempty :=
    ⟨_, j, hj, rfl⟩
  have hfin : {r : ℝ | ∃ j, 0 < scYg D i j ∧
      r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))}.Finite :=
    (Set.finite_range fun j => scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))).subset
      (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  obtain ⟨j', hj', hd⟩ := hne.csInf_mem hfin
  rw [hd]
  exact es_B_elem D i j' hj'

/-- The scout height of a scout `i` is positive: it is the product of the least side-neighbour distance (`es_A_pos`) and the least ratio (`es_B_pos`). -/
theorem es_h_pos (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) : 0 < D.scoutHeight i := by
  rw [sc_scoutHeight]
  exact mul_pos (es_A_pos D hi) (es_B_pos D i)

/-- For any robot `j` strictly inside the side line of `i` (`0 < scYg D i j`), the scout height of `i` is at most the least side-neighbour distance times the ratio `y / (2 (y + |x| + extra))` of `j`, since the height is that distance times the least such ratio. -/
theorem es_h_le (D : Phase2Layout p) {i j : Fin k} (hy : 0 < scYg D i j) :
    D.scoutHeight i ≤ sInf {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} *
      (scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))) := by
  rw [sc_scoutHeight]
  exact mul_le_mul_of_nonneg_left
    (csInf_le ⟨0, by rintro _ ⟨l, hl, rfl⟩; exact (es_B_elem D i l hl).le⟩ ⟨j, hy, rfl⟩)
    (Real.sInf_nonneg (by rintro _ ⟨l, -, rfl⟩; exact dist_nonneg))

/-- Real-number estimate behind the crossing bound: if `0 < h ≤ A * (y / (2 (y + |x| + E)))` with `0 < A`, `0 < y`, `0 ≤ E` and `A ≤ d`, then `h / (y + h) * |x| < d`. -/
theorem es_real {h A y x E d : ℝ} (hh : 0 < h) (hA : 0 < A) (hy : 0 < y) (hE : 0 ≤ E)
    (hle : h ≤ A * (y / (2 * (y + |x| + E)))) (hd : A ≤ d) : h / (y + h) * |x| < d := by
  have hx := abs_nonneg x
  have hq : 0 < 2 * (y + |x| + E) := by linarith
  have hqe : y / (2 * (y + |x| + E)) * (2 * (y + |x| + E)) = y := div_mul_cancel₀ _ hq.ne'
  have hq0 : 0 ≤ y / (2 * (y + |x| + E)) := div_nonneg hy.le hq.le
  have h1 : 2 * (y / (2 * (y + |x| + E))) * |x| ≤ y := by
    nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ y + E)]
  have h2 : h * |x| ≤ A * (y / (2 * (y + |x| + E))) * |x| := mul_le_mul_of_nonneg_right hle hx
  have h3 : A * (2 * (y / (2 * (y + |x| + E))) * |x|) ≤ A * y :=
    mul_le_mul_of_nonneg_left h1 hA.le
  have h4 : h * |x| < A * (y + h) := by nlinarith [mul_pos hA hy, mul_pos hA hh]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  calc h * |x| < A * (y + h) := h4
    _ ≤ d * (y + h) := mul_le_mul_of_nonneg_right hd (by linarith)

/-- For a non-corner robot `j` and a robot `l` on the side line of `j` (height `0`), the distance between `p j` and `p l` equals the absolute difference of their along-offsets on that line. -/
theorem es_dist (D : Phase2Layout p) {j : Fin k} (hj : j ∉ D.corners) {l : Fin k}
    (h0 : (D.sideEdge j).height (p l) = 0) :
    dist (p j) (p l) = |(D.sideEdge j).along (p l) - (D.sideEdge j).along (p j)| := by
  rw [dist_comm, dist_eq_norm, sc_on_line D hj (p l) h0, norm_smul, (D.sideEdge j).unit_u,
    mul_one, Real.norm_eq_abs]

/-- A non-corner robot `j` has a side neighbour `l` (`D.near j l`) on its side line with along-offset in `[0, along (p j))`, i.e. strictly before `j` and not before the edge start. It comes from the robot that sees `j` along the segment towards the first endpoint of the edge, with `sc_inj` ruling out equal offsets. -/
theorem es_nb_lo (D : Phase2Layout p) {j : Fin k} (hj : j ∉ D.corners) :
    ∃ l, D.near j l ∧ 0 ≤ (D.sideEdge j).along (p l) ∧
      (D.sideEdge j).along (p l) < (D.sideEdge j).along (p j) := by
  obtain ⟨h0, hα0, hαL⟩ := sc_side D hj
  have hne : j ≠ (D.sideEdge j).a := fun h => hj (by rw [h]; exact (D.ends (D.edgeAt j)).1)
  obtain ⟨l, hlj, hs, a, b, ha, hb, hab, hcomb⟩ := exists_sees_on_segment p (sc_inj D) j _ hne
  have hH := es_height_comb (D.sideEdge j) hab (p j) (p (D.sideEdge j).a)
  have hA := es_along_comb (D.sideEdge j) hab (p j) (p (D.sideEdge j).a)
  rw [hcomb, h0, (sc_edge_a (D.sideEdge j)).2] at hH
  rw [hcomb, (sc_edge_a (D.sideEdge j)).1] at hA
  have hl0 : (D.sideEdge j).height (p l) = 0 := by rw [hH]; ring
  refine ⟨l, ⟨Ne.symm hlj, hl0, hs⟩, by rw [hA]; nlinarith, ?_⟩
  have hle : (D.sideEdge j).along (p l) ≤ (D.sideEdge j).along (p j) := by rw [hA]; nlinarith
  refine lt_of_le_of_ne hle fun heq => hlj (sc_inj D ?_)
  have := sc_on_line D hj (p l) hl0
  rw [heq, sub_self, zero_smul, sub_eq_zero] at this
  exact this

/-- A non-corner robot `j` has a side neighbour `l` (`D.near j l`) on its side line with along-offset in `(along (p j), length]`, i.e. strictly after `j` and not beyond the end of the edge. It comes from the robot that sees `j` along the segment towards the second endpoint of the edge, with `sc_inj` ruling out equal offsets. -/
theorem es_nb_hi (D : Phase2Layout p) {j : Fin k} (hj : j ∉ D.corners) :
    ∃ l, D.near j l ∧ (D.sideEdge j).along (p j) < (D.sideEdge j).along (p l) ∧
      (D.sideEdge j).along (p l) ≤ (D.sideEdge j).length := by
  obtain ⟨h0, hα0, hαL⟩ := sc_side D hj
  have hne : j ≠ (D.sideEdge j).b := fun h => hj (by rw [h]; exact (D.ends (D.edgeAt j)).2)
  obtain ⟨l, hlj, hs, a, b, ha, hb, hab, hcomb⟩ := exists_sees_on_segment p (sc_inj D) j _ hne
  have hH := es_height_comb (D.sideEdge j) hab (p j) (p (D.sideEdge j).b)
  have hA := es_along_comb (D.sideEdge j) hab (p j) (p (D.sideEdge j).b)
  rw [hcomb, h0, (sc_edge_b (D.sideEdge j)).2] at hH
  rw [hcomb, (sc_edge_b (D.sideEdge j)).1] at hA
  have hl0 : (D.sideEdge j).height (p l) = 0 := by rw [hH]; ring
  have hle : (D.sideEdge j).along (p j) ≤ (D.sideEdge j).along (p l) := by rw [hA]; nlinarith
  refine ⟨l, ⟨Ne.symm hlj, hl0, hs⟩, ?_, by rw [hA]; nlinarith⟩
  refine lt_of_le_of_ne hle fun heq => hlj (sc_inj D ?_)
  have := sc_on_line D hj (p l) hl0
  rw [heq, sub_self, zero_smul, sub_eq_zero] at this
  exact this

/-- The scout is strictly outside its side line in round 2. -/
theorem ends_scout_up (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    0 < (D.sideEdge i).height (endsPos D i) := by
  rw [(es_up_rel D hi).1]
  exact es_h_pos D hi

/-- The segment from the scout's round-2 position to a robot off its side line crosses the side
line closer to the scout's old position than any of its old neighbours (choice of
`scoutHeight`). -/
theorem ends_cross (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) (j : Fin k)
    (hj : (D.sideEdge i).height (p j) < 0) :
    ∃ c ∈ segment ℝ (p j) (endsPos D i), (D.sideEdge i).height c = 0 ∧
      ∀ l, D.near i l →
        |(D.sideEdge i).along c - (D.sideEdge i).along (p i)| < dist (p i) (p l) := by
  obtain ⟨hX, hXa⟩ := es_up_rel D hi
  have hh : 0 < D.scoutHeight i := es_h_pos D hi
  have hy : 0 < scYg D i j := by simp only [scYg]; linarith
  have hyj : (D.sideEdge i).height (p j) = -scYg D i j := by simp only [scYg, neg_neg]
  have hyh : 0 < scYg D i j + D.scoutHeight i := by linarith
  have hs1 : 1 - scYg D i j / (scYg D i j + D.scoutHeight i) =
      D.scoutHeight i / (scYg D i j + D.scoutHeight i) := by
    field_simp
    ring
  have hs0 : 0 ≤ scYg D i j / (scYg D i j + D.scoutHeight i) := div_nonneg hy.le hyh.le
  have hs1' : 0 ≤ 1 - scYg D i j / (scYg D i j + D.scoutHeight i) := by
    rw [hs1]; exact div_nonneg hh.le hyh.le
  have hab : (1 - scYg D i j / (scYg D i j + D.scoutHeight i)) +
      scYg D i j / (scYg D i j + D.scoutHeight i) = 1 := by ring
  refine ⟨(1 - scYg D i j / (scYg D i j + D.scoutHeight i)) • p j +
      (scYg D i j / (scYg D i j + D.scoutHeight i)) • endsPos D i,
    ⟨_, _, hs1', hs0, hab, rfl⟩, ?_, ?_⟩
  · rw [es_height_comb _ hab, hX, hyj, hs1]
    ring
  · intro l hl
    rw [es_along_comb _ hab, hXa]
    have hx : (1 - scYg D i j / (scYg D i j + D.scoutHeight i)) * (D.sideEdge i).along (p j) +
        scYg D i j / (scYg D i j + D.scoutHeight i) * (D.sideEdge i).along (p i) -
          (D.sideEdge i).along (p i) =
        (1 - scYg D i j / (scYg D i j + D.scoutHeight i)) * scXg D i j := by
      simp only [scXg]; ring
    rw [hx, abs_mul, abs_of_nonneg hs1', hs1]
    exact es_real hh (es_A_pos D hi) hy (sc_Eg_nonneg D i j) (es_h_le D hy) (es_A_le D hl)

/-- A scout of another edge stays strictly inside this scout's side line in round 2. -/
theorem ends_other_scout_in (D : Phase2Layout p) {i j : Fin k} (hi : D.scout i)
    (hj : D.scout j) (hij : D.edgeAt j ≠ D.edgeAt i) :
    (D.sideEdge i).height (endsPos D j) < 0 := by
  have _hup := ends_scout_up D hi
  obtain ⟨r, hrf, hre⟩ : ∃ r, (D.sideEdge j).height (p r) < 0 ∧
      (D.sideEdge i).height (p r) = 0 := by
    rcases D.unique_edge (D.edgeAt i) (D.edgeAt j) (Ne.symm hij) with h | h
    · exact ⟨_, h, (sc_edge_a (D.sideEdge i)).2⟩
    · exact ⟨_, h, (sc_edge_b (D.sideEdge i)).2⟩
  obtain ⟨c, ⟨a, b, ha, hb, hab, hcomb⟩, hc0, hcl⟩ := ends_cross D hj r hrf
  have hjc := hj.1
  obtain ⟨l, hl, hl0, hll⟩ := es_nb_lo D hjc
  obtain ⟨l', hl', hl'j, hl'L⟩ := es_nb_hi D hjc
  have h1 := hcl l hl
  have h2 := hcl l' hl'
  rw [es_dist D hjc hl.2.1, abs_of_neg (sub_neg.2 hll)] at h1
  rw [es_dist D hjc hl'.2.1, abs_of_pos (sub_pos.2 hl'j)] at h2
  have hα1 := (abs_lt.1 h1).1
  have hα2 := (abs_lt.1 h2).2
  have hcf := sc_rel (D.sideEdge j) c (p (D.sideEdge j).a)
  rw [(sc_edge_a (D.sideEdge j)).1, (sc_edge_a (D.sideEdge j)).2, hc0] at hcf
  simp only [sub_zero, zero_smul, add_zero] at hcf
  have hE1 := sc_inner_n (D.sideEdge i) c (p (D.sideEdge j).a)
  rw [hcf, real_inner_smul_right] at hE1
  have hb' : p (D.sideEdge j).b - p (D.sideEdge j).a = (D.sideEdge j).length • (D.sideEdge j).u := by
    rw [(D.sideEdge j).stop, add_sub_cancel_left]
  have hE2 := sc_inner_n (D.sideEdge i) (p (D.sideEdge j).b) (p (D.sideEdge j).a)
  rw [hb', real_inner_smul_right] at hE2
  have hsa : (D.sideEdge i).height (p (D.sideEdge j).a) ≤ 0 := (D.sideEdge i).supports _
  have hsb : (D.sideEdge i).height (p (D.sideEdge j).b) ≤ 0 := (D.sideEdge i).supports _
  have hL := (D.sideEdge j).length_pos
  have key : (D.sideEdge j).length * (D.sideEdge i).height c =
      ((D.sideEdge j).length - (D.sideEdge j).along c) * (D.sideEdge i).height (p (D.sideEdge j).a) +
        (D.sideEdge j).along c * (D.sideEdge i).height (p (D.sideEdge j).b) := by
    linear_combination (-(D.sideEdge j).length) * hE1 + (D.sideEdge j).along c * hE2
  have hcneg : (D.sideEdge i).height c < 0 := by
    have hpos : 0 < (D.sideEdge j).along c := by linarith
    have hlt : 0 < (D.sideEdge j).length - (D.sideEdge j).along c := by linarith
    have hneg : (D.sideEdge j).length * (D.sideEdge i).height c < 0 := by
      rcases D.unique_edge (D.edgeAt j) (D.edgeAt i) hij with h | h
      · have h' : (D.sideEdge i).height (p (D.sideEdge j).a) < 0 := h
        rw [key]
        nlinarith [mul_neg_of_pos_of_neg hlt h', mul_nonpos_of_nonneg_of_nonpos hpos.le hsb]
      · have h' : (D.sideEdge i).height (p (D.sideEdge j).b) < 0 := h
        rw [key]
        nlinarith [mul_neg_of_pos_of_neg hpos h', mul_nonpos_of_nonneg_of_nonpos hlt.le hsa]
    by_contra hge
    push Not at hge
    have := mul_nonneg hL.le hge
    linarith
  have hH := es_height_comb (D.sideEdge i) hab (p r) (endsPos D j)
  rw [hcomb, hre, mul_zero, zero_add] at hH
  by_contra hge
  push Not at hge
  have := mul_nonneg hb hge
  linarith

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
