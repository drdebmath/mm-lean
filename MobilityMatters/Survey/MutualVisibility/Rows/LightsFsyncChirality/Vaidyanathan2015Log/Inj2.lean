module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Program

@[expose] public section

/-!
# No collision after the Phase-2 scout round

Stub of hub task #1741 (split).  Status: STATED ONLY until proved.

In the configuration after the scout round of Phase 2 ([Sharma2016Complete] FSYNC round 2.2, pp. 339-342, as
transcribed in hub task #1886: `Phase2Layout.state 2`) no two robots share a point.
-/

/-!
## Status (hub task #4001)

| source | Lean name | status |
|---|---|---|
| [Sharma2016Complete] round 2.2 pp. 339-342 (#1886 transcription): no collision after the scout round | `inj2` | PROVED |
| the scout height is nonnegative, bounded by a near distance times a depth ratio | `scoutHeight_nonneg`, `scoutHeight_le` | PROVED |
| a scout robot has a near robot in view on the rising side of another side line | `near_bound` | PROVED |
| a scout point lies strictly inside every other original side line | `scout_inside` | PROVED |

Proof.  A scout `i` on side `e` moves to `p i + h • n_e` with `h ≥ 0`.  Against an unmoved robot
the `e`-height (`h` versus `≤ 0`) forces `h = 0`.  Two scouts on one side share the `e`-coordinates,
so their original points agree.  For scouts on different sides `e ≠ f` the scout point of `i` has
negative `f`-height: with `α = ⟨n_f, u_e⟩`, `β = ⟨n_f, n_e⟩ > 0`, an endpoint `l` of `f` strictly
inside `e` gives `β y_l = α x_l - A` (`A` the depth of `p i` inside `f`), the nearest robot of the
side in the direction where `f` rises is near with `|α| · dist ≤ A`, and the factor
`y_l / (2 (y_l + |x_l| + extra))` of `scoutHeight` gives `β h ≤ |x_l| A / (2 (y_l + |x_l|)) < A`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Inj2

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- Coordinates in an orthonormal pair of the plane. -/
theorem decomp {u n : P} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : inner ℝ u n = 0) (w : P) :
    w = inner ℝ u w • u + inner ℝ n w • n := by
  have ho : Orthonormal ℝ ![u, n] := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hu, hn, h, real_inner_comm u n]
  let b := OrthonormalBasis.mk ho (by
    have hli := ho.linearIndependent
    have := hli.span_eq_top_of_card_eq_finrank' (by simp)
    rw [this])
  have := b.sum_repr' w
  simpa [Fin.sum_univ_two, b] using this.symm

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A difference of two points in the coordinates of an edge. -/
theorem edge_sub {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z w : P) :
    z - w = (e.along z - e.along w) • e.u + (e.height z - e.height w) • e.n := by
  have h1 : e.along z - e.along w = inner ℝ e.u (z - w) := by
    unfold Phase2Edge.along
    rw [← inner_sub_right]
    congr 1
    abel
  have h2 : e.height z - e.height w = inner ℝ e.n (z - w) := by
    unfold Phase2Edge.height
    rw [← inner_sub_right]
    congr 1
    abel
  rw [h1, h2]
  exact decomp e.unit_u e.unit_n e.orthogonal (z - w)

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A difference of `f`-heights is the inner product of the displacement with `f.n`.  Used in the scout round (round 4 of the eight rounds of the complete visibility proof, in `near_bound` and `scout_inside`) to express height differences through along-coordinates and slopes of two side lines. -/
theorem height_sub {k : ℕ} {p : Fin k → P} (f : Phase2Edge p) (z w : P) :
    f.height z - f.height w = inner ℝ f.n (z - w) := by
  unfold Phase2Edge.height
  rw [← inner_sub_right]
  congr 1
  abel

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A shift by `t • e.n` changes an `f`-height by `t * inner ℝ f.n e.n`, the projection of the shift onto `f.n`.  Used in `scout_inside` to compute the `f`-height of the scout point `p i + h • e.n`, and specialised to `own_height_shift`. -/
theorem height_shift {k : ℕ} {p : Fin k → P} (f e : Phase2Edge p) (z : P) (t : ℝ) :
    f.height (z + t • e.n) = f.height z + t * inner ℝ f.n e.n := by
  unfold Phase2Edge.height
  rw [show z + t • e.n - p f.a = (z - p f.a) + t • e.n by abel,
    inner_add_right, inner_smul_right]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A shift along the own normal `e.n` of an edge raises its own `e`-height by exactly `t`.  Used in `inj2` (round 4, no collision after the scout round) to force the scout height to `0` when a scout point equals an original point. -/
theorem own_height_shift {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) (t : ℝ) :
    e.height (z + t • e.n) = e.height z + t := by
  rw [height_shift, real_inner_self_eq_norm_sq, e.unit_n]
  ring

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A shift along the own normal `e.n` of an edge leaves its along-coordinate unchanged, since `e.u` is orthogonal to `e.n`.  Used in `inj2` (round 4, no collision after the scout round) to compare the along-coordinates of two scout points on the same side. -/
theorem along_shift {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) (t : ℝ) :
    e.along (z + t • e.n) = e.along z := by
  unfold Phase2Edge.along
  rw [show z + t • e.n - p e.a = (z - p e.a) + t • e.n by abel,
    inner_add_right, inner_smul_right, e.orthogonal, mul_zero, add_zero]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A convex combination, shifted by `c`: when `a + b = 1`, the combination `a • z + b • w` minus `c` is the same combination of the displacements `z - c` and `w - c`. -/
theorem comb_sub {z w c : P} {a b : ℝ} (hab : a + b = 1) :
    a • z + b • w - c = a • (z - c) + b • (w - c) := by
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The `e`-height of a convex combination is the same convex combination of the `e`-heights: when `a + b = 1`, `e.height` of `a • z + b • w` is `a * e.height z + b * e.height w`, since `e.height` measures the inner product with `e.n` relative to `p e.a`. -/
theorem height_comb {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {z w : P} {a b : ℝ}
    (hab : a + b = 1) : e.height (a • z + b • w) = a * e.height z + b * e.height w := by
  unfold Phase2Edge.height
  rw [comb_sub hab, inner_add_right, inner_smul_right, inner_smul_right]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The `e`-along-coordinate of a convex combination is the same convex combination of the `e`-along-coordinates: when `a + b = 1`, `e.along` of `a • z + b • w` is `a * e.along z + b * e.along w`, since `e.along` measures the inner product with `e.u` relative to `p e.a`. -/
theorem along_comb {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {z w : P} {a b : ℝ}
    (hab : a + b = 1) : e.along (a • z + b • w) = a * e.along z + b * e.along w := by
  unfold Phase2Edge.along
  rw [comb_sub hab, inner_add_right, inner_smul_right, inner_smul_right]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The first endpoint `p e.a` lies on the edge line, so its `e`-height is `0`. -/
theorem height_a {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : e.height (p e.a) = 0 := by
  simp [Phase2Edge.height]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The first endpoint `p e.a` is the origin of the `e`-coordinates, so its `e`-along-coordinate is `0`. -/
theorem along_a {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : e.along (p e.a) = 0 := by
  simp [Phase2Edge.along]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The second endpoint `p e.b` lies on the edge line (it differs from `p e.a` by `e.length • e.u`, which is orthogonal to `e.n`), so its `e`-height is `0`. -/
theorem height_b {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : e.height (p e.b) = 0 := by
  unfold Phase2Edge.height
  rw [e.stop, add_sub_cancel_left, inner_smul_right, real_inner_comm, e.orthogonal, mul_zero]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The second endpoint `p e.b` is `e.length • e.u` beyond `p e.a` along the unit tangent, so its `e`-along-coordinate is `e.length`. -/
theorem along_b {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : e.along (p e.b) = e.length := by
  unfold Phase2Edge.along
  rw [e.stop, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, e.unit_u]
  ring

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The scout height is never negative. -/
theorem scoutHeight_nonneg {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    0 ≤ D.scoutHeight i := by
  classical
  dsimp only [Phase2Layout.scoutHeight]
  apply mul_nonneg
  · apply Real.sInf_nonneg
    rintro _ ⟨j, -, rfl⟩
    exact dist_nonneg
  · apply Real.sInf_nonneg
    rintro _ ⟨j, hy, rfl⟩
    apply div_nonneg hy.le
    have : 0 ≤ ∑ l : Fin k, (if D.near i l ∧ l ∉ D.corners then
        |((D.sideEdge i).along (p j) - (D.sideEdge i).along (p i)) -
          ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))| +
        |(D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)| else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have := abs_nonneg ((D.sideEdge i).along (p j) - (D.sideEdge i).along (p i))
    linarith

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The scout height is at most the distance to a near robot times the depth ratio of any
robot strictly inside the side line. -/
theorem scoutHeight_le {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j l : Fin k)
    (hj : D.near i j) (hl : 0 < -(D.sideEdge i).height (p l)) :
    D.scoutHeight i ≤ dist (p i) (p j) * (-(D.sideEdge i).height (p l) /
      (2 * (-(D.sideEdge i).height (p l) +
        |(D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)|))) := by
  classical
  have hex : ∀ m : Fin k, 0 ≤ ∑ l' : Fin k, (if D.near i l' ∧ l' ∉ D.corners then
        |((D.sideEdge i).along (p m) - (D.sideEdge i).along (p i)) -
          ((D.sideEdge i).along (p l') - (D.sideEdge i).along (p i))| +
        |(D.sideEdge i).along (p l') - (D.sideEdge i).along (p i)| else 0) :=
    fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  dsimp only [Phase2Layout.scoutHeight]
  have hb1 : BddBelow {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, -, rfl⟩
    exact dist_nonneg
  have hmem : ∀ r ∈ {r : ℝ | ∃ m, 0 < -(D.sideEdge i).height (p m) ∧
      r = -(D.sideEdge i).height (p m) / (2 * (-(D.sideEdge i).height (p m) +
        |(D.sideEdge i).along (p m) - (D.sideEdge i).along (p i)| +
        ∑ l' : Fin k, (if D.near i l' ∧ l' ∉ D.corners then
        |((D.sideEdge i).along (p m) - (D.sideEdge i).along (p i)) -
          ((D.sideEdge i).along (p l') - (D.sideEdge i).along (p i))| +
        |(D.sideEdge i).along (p l') - (D.sideEdge i).along (p i)| else 0)))}, 0 ≤ r := by
    rintro _ ⟨m, hy, rfl⟩
    apply div_nonneg hy.le
    have := hex m
    have := abs_nonneg ((D.sideEdge i).along (p m) - (D.sideEdge i).along (p i))
    linarith
  refine mul_le_mul (csInf_le hb1 ⟨j, hj, rfl⟩) ((csInf_le ⟨0, hmem⟩ ⟨l, hl, rfl⟩).trans ?_)
    (Real.sInf_nonneg hmem) dist_nonneg
  apply div_le_div_of_nonneg_left hl.le
  · have := abs_nonneg ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))
    linarith
  · have := hex l
    linarith

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A side robot has a near robot on either side of its side line: on the side where another
supporting line `f` rises along the side, the nearest robot of the side is in view, and its
distance times the slope is at most the depth of the side robot inside `f`. -/
theorem near_bound {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) (hs : D.scout i)
    (f : Phase2Edge p) :
    ∃ m, D.near i m ∧
      |inner ℝ f.n (D.sideEdge i).u| * dist (p i) (p m) ≤ -f.height (p i) := by
  classical
  have hi : i ∉ D.corners := hs.1
  obtain ⟨h0, hx0, hxl⟩ := D.side i hi
  change (D.sideEdge i).height (p i) = 0 at h0
  change 0 < (D.sideEdge i).along (p i) at hx0
  change (D.sideEdge i).along (p i) < (D.sideEdge i).length at hxl
  set e := D.sideEdge i with he
  set α := inner ℝ f.n e.u with hα
  have hfi : f.height (p i) ≤ 0 := f.supports i
  -- difference along the side line
  have hline : ∀ m, e.height (p m) = 0 →
      f.height (p m) - f.height (p i) = α * (e.along (p m) - e.along (p i)) := by
    intro m hm
    rw [height_sub, edge_sub e (p m) (p i), hm, h0, sub_self, zero_smul, add_zero,
      inner_smul_right]
    ring
  by_cases hα0 : α = 0
  · obtain ⟨c, -, hc⟩ := hs.2
    refine ⟨c, hc, ?_⟩
    rw [hα0, abs_zero, zero_mul]
    linarith
  let xm : Fin k → ℝ := fun m => e.along (p m) - e.along (p i)
  let T := Finset.univ.filter (fun m => e.height (p m) = 0 ∧ 0 < α * xm m)
  have hne : T.Nonempty := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · refine ⟨e.a, Finset.mem_filter.2 ⟨Finset.mem_univ _, height_a e, ?_⟩⟩
      change 0 < α * (e.along (p e.a) - e.along (p i))
      rw [along_a]
      nlinarith
    · refine ⟨e.b, Finset.mem_filter.2 ⟨Finset.mem_univ _, height_b e, ?_⟩⟩
      change 0 < α * (e.along (p e.b) - e.along (p i))
      rw [along_b]
      nlinarith
  obtain ⟨m, hmT, hmin⟩ := Finset.exists_min_image T (fun m => α * xm m) hne
  obtain ⟨-, hm0, hmpos⟩ := Finset.mem_filter.1 hmT
  have hmi : i ≠ m := by
    rintro rfl
    simp [xm] at hmpos
  have hsee : SeesOpaque p i m := by
    intro l hli hlm hseg
    obtain ⟨a, b, ha, hb, hab, hp⟩ := hseg
    have hlh : e.height (p l) = 0 := by
      rw [← hp, height_comb e hab, h0, hm0]
      ring
    have hlx : xm l = b * xm m := by
      change e.along (p l) - e.along (p i) = b * (e.along (p m) - e.along (p i))
      rw [← hp, along_comb e hab, show a = 1 - b by linarith]
      ring
    have hb1 : b < 1 := by linarith
    have hlT : l ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlh, by
      rw [hlx]; nlinarith⟩
    have := hmin l hlT
    change α * xm m ≤ α * xm l at this
    rw [hlx] at this
    nlinarith
  refine ⟨m, ⟨hmi, hm0, hsee⟩, ?_⟩
  have hdist : dist (p i) (p m) = |xm m| := by
    rw [dist_comm, dist_eq_norm, edge_sub e (p m) (p i), hm0, h0, sub_self, zero_smul,
      add_zero, norm_smul, Real.norm_eq_abs, e.unit_u, mul_one]
  rw [hdist, ← abs_mul, abs_of_pos hmpos]
  have h1 := hline m hm0
  have h2 : f.height (p m) ≤ 0 := f.supports m
  change α * xm m ≤ -f.height (p i)
  change f.height (p m) - f.height (p i) = α * xm m at h1
  linarith

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- **A scout stays strictly inside every other original side line.** -/
theorem scout_inside {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) (hs : D.scout i)
    (g : Fin D.m) (hg : D.edgeAt i ≠ g) :
    (D.edges g).height (p i + D.scoutHeight i • (D.sideEdge i).n) < 0 := by
  classical
  have hi : i ∉ D.corners := hs.1
  obtain ⟨h0, hx0, hxl⟩ := D.side i hi
  change (D.sideEdge i).height (p i) = 0 at h0
  change 0 < (D.sideEdge i).along (p i) at hx0
  change (D.sideEdge i).along (p i) < (D.sideEdge i).length at hxl
  have hh : 0 ≤ D.scoutHeight i := scoutHeight_nonneg D i
  have hU := D.unique_edge (D.edgeAt i) g hg
  have hU' := D.unique_edge g (D.edgeAt i) hg.symm
  change (D.edges g).height (p (D.sideEdge i).a) < 0 ∨
    (D.edges g).height (p (D.sideEdge i).b) < 0 at hU
  change (D.sideEdge i).height (p (D.edges g).a) < 0 ∨
    (D.sideEdge i).height (p (D.edges g).b) < 0 at hU'
  set e := D.sideEdge i with he
  set f := D.edges g with hf
  set h := D.scoutHeight i with hhdef
  set α := inner ℝ f.n e.u with hα
  set β := inner ℝ f.n e.n with hβ
  -- depth of the side robot inside `f`
  have hFb : f.height (p e.b) = f.height (p e.a) + α * e.length := by
    have := height_sub f (p e.b) (p e.a)
    rw [e.stop, add_sub_cancel_left, inner_smul_right] at this
    rw [e.stop]
    linarith
  have hFi : f.height (p i) = f.height (p e.a) + α * e.along (p i) := by
    have := height_sub f (p i) (p e.a)
    rw [edge_sub e (p i) (p e.a), h0, height_a, along_a, sub_self, zero_smul, add_zero,
      sub_zero, inner_smul_right] at this
    linarith
  have hfa : f.height (p e.a) ≤ 0 := f.supports e.a
  have hfb : f.height (p e.b) ≤ 0 := f.supports e.b
  have hneg : f.height (p i) < 0 := by
    have hL := e.length_pos
    rcases hU with hA | hB
    · have h1 := mul_neg_of_pos_of_neg (sub_pos.2 hxl) hA
      have h2 := mul_nonpos_of_nonneg_of_nonpos hx0.le hfb
      rw [hFb] at h2
      nlinarith
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hxl).le hfa
      have h2 := mul_neg_of_pos_of_neg hx0 hB
      rw [hFb] at h2
      nlinarith
  rw [height_shift]
  change f.height (p i) + h * β < 0
  rcases le_or_gt β 0 with hβ0 | hβ0
  · nlinarith
  -- an endpoint `l` of `f` strictly inside `e`
  obtain ⟨l, hle, hlf⟩ : ∃ l, e.height (p l) < 0 ∧ f.height (p l) = 0 := by
    rcases hU' with hA | hB
    · exact ⟨f.a, hA, height_a f⟩
    · exact ⟨f.b, hB, height_b f⟩
  set A := -f.height (p i) with hA
  set x := e.along (p l) - e.along (p i) with hx
  set y := -e.height (p l) with hy
  have hy0 : 0 < y := by linarith
  have hA0 : 0 < A := by linarith
  have hE : β * y = α * x - A := by
    have := height_sub f (p l) (p i)
    rw [edge_sub e (p l) (p i), h0, sub_zero, inner_add_right, inner_smul_right,
      inner_smul_right, hlf] at this
    rw [hy, hx, hA]
    linarith
  obtain ⟨m, hmn, hmd⟩ := near_bound D i hs f
  set d := dist (p i) (p m) with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hb := scoutHeight_le D i m l hmn hy0
  rw [← hd, ← hhdef, ← hx] at hb
  change |α| * d ≤ A at hmd
  set R := y / (2 * (y + |x|)) with hR
  have hW : 0 < 2 * (y + |x|) := by have := abs_nonneg x; linarith
  have hR2 : R * (2 * (y + |x|)) = y := by
    rw [hR]; field_simp
  have hαx : α * x ≤ |α| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have h1 : β * d * R * (2 * (y + |x|)) = d * (α * x - A) := by
    calc β * d * R * (2 * (y + |x|)) = β * d * (R * (2 * (y + |x|))) := by ring
      _ = d * (β * y) := by rw [hR2]; ring
      _ = d * (α * x - A) := by rw [hE]
  have h2 : d * (α * x - A) ≤ A * |x| := by
    nlinarith [mul_le_mul_of_nonneg_left hαx hd0, mul_le_mul_of_nonneg_right hmd (abs_nonneg x),
      mul_nonneg hd0 hA0.le]
  have h3 : A * |x| < A * (2 * (y + |x|)) :=
    mul_lt_mul_of_pos_left (by have := abs_nonneg x; linarith) hA0
  have h4 : β * d * R < A := by
    have : β * d * R * (2 * (y + |x|)) < A * (2 * (y + |x|)) := by linarith
    exact lt_of_mul_lt_mul_right this hW.le
  have h5 : β * h ≤ β * (d * R) := mul_le_mul_of_nonneg_left hb hβ0.le
  have : h * β < A := by nlinarith
  linarith

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- After the scout round a scout stands at its scout point. -/
theorem state2_scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (m : Fin k) (hs : D.scout m) :
    (D.state 2 m).1 = p m + D.scoutHeight m • (D.sideEdge m).n := by
  classical
  unfold Phase2Layout.state
  simp [hs.1, hs]

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- After the scout round every other robot stands at its original point. -/
theorem state2_other {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (m : Fin k) (hs : ¬D.scout m) :
    (D.state 2 m).1 = p m := by
  classical
  unfold Phase2Layout.state
  by_cases hc : m ∈ D.corners <;> simp [hc, hs]

/-- **No collision after the scout round** (`Program.Inj2Stmt`). -/
theorem inj2 : Program.Inj2Stmt := by
  intro k p D i j hij
  have hp : Function.Injective p := D.boundary.1.1.1
  change (D.state 2 i).1 = (D.state 2 j).1 at hij
  -- a scout point equal to an original point is that robot's own point
  have mixed : ∀ a b, D.scout a →
      p a + D.scoutHeight a • (D.sideEdge a).n = p b → a = b := by
    intro a b hs hab
    have h0 : (D.sideEdge a).height (p a) = 0 := (D.side a hs.1).1
    have hsup : (D.sideEdge a).height (p b) ≤ 0 := (D.sideEdge a).supports b
    rw [← hab, own_height_shift, h0] at hsup
    have hz : D.scoutHeight a = 0 := le_antisymm (by linarith) (scoutHeight_nonneg D a)
    rw [hz, zero_smul, add_zero] at hab
    exact hp hab
  by_cases hi : D.scout i <;> by_cases hj : D.scout j
  · rw [state2_scout D i hi, state2_scout D j hj] at hij
    by_cases he : D.edgeAt i = D.edgeAt j
    · have he' : D.sideEdge i = D.sideEdge j := congrArg D.edges he
      have h0i : (D.sideEdge i).height (p i) = 0 := (D.side i hi.1).1
      have h0j : (D.sideEdge j).height (p j) = 0 := (D.side j hj.1).1
      rw [← he'] at hij h0j
      have hal := congrArg (D.sideEdge i).along hij
      have hht := congrArg (D.sideEdge i).height hij
      rw [along_shift, along_shift] at hal
      rw [own_height_shift, own_height_shift, h0i, h0j] at hht
      have := edge_sub (D.sideEdge i) (p i) (p j)
      rw [hal, h0i, h0j, sub_self, sub_self, zero_smul, zero_smul, add_zero] at this
      exact hp (sub_eq_zero.1 this)
    · have hneg := scout_inside D i hi (D.edgeAt j) he
      change (D.sideEdge j).height _ < 0 at hneg
      have h0j : (D.sideEdge j).height (p j) = 0 := (D.side j hj.1).1
      rw [hij, own_height_shift, h0j] at hneg
      have := scoutHeight_nonneg D j
      linarith
  · rw [state2_scout D i hi, state2_other D j hj] at hij
    exact mixed i j hi hij
  · rw [state2_other D i hi, state2_scout D j hj] at hij
    exact (mixed j i hj hij.symm).symm
  · rw [state2_other D i hi, state2_other D j hj] at hij
    exact hp hij

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Inj2
