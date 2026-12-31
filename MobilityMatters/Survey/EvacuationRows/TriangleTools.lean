module

public import MobilityMatters.Survey.EvacuationRows.TriangleLemma33

@[expose] public section

/-!
# Theorem 3.2 of [Chuangpishit2020Triangles]: generic tools and the marked points

§5.1 and §5.2 of `proof/triangle-theorem32-design.md`.  Two face-to-face robots start at the
centroid `O` of the unit equilateral triangle; `V : VertexRuns Boundary33 2` is the family of
their runs, one for every exit on the boundary.  The coordinates are those of
`TriangleTwoLower.lean`: `A = l33A` (the apex), `B = l33B`, `C = l33C`, and `D, E, F` the
midpoints of `AB, AC, BC`.

* `F_eq_of_spec33`: the first-discovery time is determined by its specification.
* `visit_then_far_exit` (**P4**): a robot that is at `P` at the time `t`, before news of the
  exit `a` of its run or of another exit `q` can have reached `P`, moves in the same way in
  the run of `q`, and still needs `|Pq|`.
* `from_centroid33` (**P1**), `A_unvisited_before` (**P6**), `forced_visit33` (**P3**).
* `y33_tight`: `0.2886 < y < 0.2887`.
* `m33`, `marked_centroid`, `marked_sep`, `m33_injective`, `opp_far_A/B/C`: the six marked
  points (§4.1).
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## §5.1 Generic tools -/

/-- The first-discovery time is the unique time with its specification. -/
theorem F_eq_of_spec33 {ι : Type} {k : ℕ} (V : VertexRuns ι k) (a : ι) (F' : ℝ)
    (h0 : 0 ≤ F') (hi : ∃ i, V.run a i F' = V.v a)
    (hmin : ∀ i t, 0 ≤ t → V.run a i t = V.v a → F' ≤ t) : V.F a = F' := by
  obtain ⟨hF0, ⟨j, hj⟩, hFmin⟩ := V.F_spec a
  obtain ⟨i, hi⟩ := hi
  exact le_antisymm (hFmin i F' h0 hi) (hmin j (V.F a) hF0 hj)

/-- **P4 (a visit, then a far exit).**  If robot `i` is at `P` at the time `t` in the run of
`a`, and news of neither `a` nor `q` can have reached `P` by `t`, then it is at `P` at `t` in
the run of `q` too, and it reaches `q` only after `t + |Pq|`. -/
theorem visit_then_far_exit {ι : Type} {k : ℕ} (V : VertexRuns ι k) (a q : ι) (i : Fin k)
    {t : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P)
    (hA : t < V.F a + dist (V.v a) P) (hQ : t < V.F q + dist (V.v q) P) :
    t + dist P (V.v q) ≤ V.T := by
  have hag := agree_through_visit_of_cone_gaps (fun i => V.speed a i) (fun i => V.speed q i)
    (fun i => (V.start a i).trans (V.start q i).symm)
    (fun j h hh hv => (V.F_spec a).2.2 j h hh hv)
    (fun j h hh hv => (V.F_spec q).2.2 j h hh hv) (V.causal a q) i ht hP hA hQ
  have hPq : V.run q i t = P := (hag t ht le_rfl).symm.trans hP
  obtain ⟨t', ht'0, ht'T, ht'⟩ := V.reach q i
  rcases le_total t' t with h | h
  · exfalso
    have hF := (V.F_spec q).2.2 i t' ht'0 ht'
    have hg := V.gap (a := q) (i := i) ht'0 h
    rw [ht', hPq] at hg
    linarith
  · have hg := V.gap (a := q) (i := i) ht h
    rw [hPq, ht'] at hg
    linarith

/-- **P1 from the start**: a robot at `P` at the time `t` has walked `|OP|`. -/
theorem from_centroid33 (V : VertexRuns Boundary33 2) (hc : V.c = triangleCentroid)
    {a : Boundary33} {i : Fin 2} {t : ℝ} {P : E} (ht : 0 ≤ t) (hP : V.run a i t = P) :
    dist triangleCentroid P ≤ t := by
  have h := hop33 V le_rfl ht ((V.start a i).trans hc) hP
  linarith

/-- **P6**: in the run of `A`, no robot is at `A` before `t_A`. -/
theorem A_unvisited_before (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    {s : ℝ} (hs : s < V.F a33) : ∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A := by
  intro i t ht0 hts hit
  have := (V.F_spec a33).2.2 i t ht0 (by rw [hex]; exact hit)
  linarith

/-- **P3 (forced visit)**: below `L`, a boundary point `p` whose deadline `L - |Ap|` is at
most `s` is visited by some robot by `s` in the run of `A`, unless `A` is. -/
theorem forced_visit33 (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hT : V.T < L33) (p : Boundary33) {s : ℝ} (hs : 0 ≤ s)
    (hsum : L33 ≤ s + dist l33A p.val)
    (hA : ∀ i t, 0 ≤ t → t ≤ s → V.run a33 i t ≠ l33A) :
    ∃ i t, 0 ≤ t ∧ t ≤ s ∧ V.run a33 i t = p.val := by
  by_contra hn
  push Not at hn
  have key := two_unvisited_on_reference V a33 p hs (by rw [hex]; exact hA)
    (by rw [hex]; exact hn)
  rw [hex] at key
  change s + dist l33A p.val ≤ V.T at key
  linarith

/-- The sharper enclosure of `y = √3/6` used in Lemma 3.5. -/
theorem y33_tight : (2886:ℝ)/10000 < y33 ∧ y33 < 2887/10000 := by
  have hs := Real.sqrt_nonneg 3
  have hs2 := Polygons.sqrt3_sq
  unfold y33
  constructor <;> nlinarith

/-! ## §5.2 The marked points -/

/-- The six marked points `A, B, C, D, E, F`. -/
noncomputable def m33 : Fin 6 → Boundary33 := ![a33, b33, c33, d33, e33, f33]

theorem m33_vals : (m33 0).val = l33A ∧ (m33 1).val = l33B ∧ (m33 2).val = l33C ∧
    (m33 3).val = l33D ∧ (m33 4).val = l33E ∧ (m33 5).val = l33F :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dist_O_A33 : dist triangleCentroid l33A = 2 * y33 := by
  rw [centroid33_eq, l33A_eq]
  apply dist_pt_eq33 (by unfold y33; positivity)
  unfold y33; ring

theorem dist_O_D33 : dist triangleCentroid l33D = y33 := lemma33_marked_distances.1

theorem dist_O_E33 : dist triangleCentroid l33E = y33 := by
  rw [centroid33_eq, l33E_eq]
  apply dist_pt_eq33 (by unfold y33; positivity)
  unfold y33; linear_combination (-1/48 : ℝ) * Polygons.sqrt3_sq

theorem dist_O_F33 : dist triangleCentroid l33F = y33 := by
  rw [centroid33_eq, l33F_eq]
  apply dist_pt_eq33 (by unfold y33; positivity)
  unfold y33; ring

theorem y33_pos : 0 < y33 := by unfold y33; positivity

/-- Every marked point is at least `y` from the centroid. -/
theorem marked_centroid (k : Fin 6) : y33 ≤ dist triangleCentroid (m33 k).val := by
  have hy := y33_pos
  fin_cases k
  · change y33 ≤ dist triangleCentroid l33A; rw [dist_O_A33]; linarith
  · change y33 ≤ dist triangleCentroid l33B; rw [dist_O_B33]; linarith
  · change y33 ≤ dist triangleCentroid l33C; rw [dist_O_C33]; linarith
  · change y33 ≤ dist triangleCentroid l33D; rw [dist_O_D33]
  · change y33 ≤ dist triangleCentroid l33E; rw [dist_O_E33]
  · change y33 ≤ dist triangleCentroid l33F; rw [dist_O_F33]

theorem dist_A_B33 : dist l33A l33B = 1 := by
  rw [show l33A = triangleC from rfl, show l33B = triangleA from rfl]; exact Polygons.dist_CA

theorem dist_A_C33 : dist l33A l33C = 1 := by
  rw [show l33A = triangleC from rfl, show l33C = triangleB from rfl, dist_comm]
  exact Polygons.dist_BC

theorem dist_B_C33 : dist l33B l33C = 1 := by
  rw [show l33B = triangleA from rfl, show l33C = triangleB from rfl]; exact Polygons.dist_AB

theorem dist_A_F33 : dist l33A l33F = h33 := by
  rw [l33A_eq, l33F_eq]
  apply dist_pt_eq33 (by unfold h33 y33; positivity)
  unfold h33 y33; ring

theorem dist_D_E33 : dist l33D l33E = 1/2 := by
  rw [l33D_eq, l33E_eq]
  exact dist_pt_eq33 (by norm_num) (by ring)

theorem dist_D_F33 : dist l33D l33F = 1/2 := by
  rw [l33D_eq, l33F_eq]
  exact dist_pt_eq33 (by norm_num) (by linear_combination (1/16 : ℝ) * Polygons.sqrt3_sq)

theorem dist_B_F33 : dist l33B l33F = 1/2 := by
  rw [l33B_eq, l33F_eq]
  exact dist_pt_eq33 (by norm_num) (by ring)

theorem h33_eq : h33 = 3 * y33 := rfl

theorem half_le_h33 : 1/2 ≤ h33 := by
  have := y33_bounds; unfold h33; linarith

/-- Two different marked points are at least `1/2` apart (the fifteen unordered pairs). -/
theorem marked_sep_list :
    1/2 ≤ dist l33A l33B ∧ 1/2 ≤ dist l33A l33C ∧ 1/2 ≤ dist l33A l33D ∧
    1/2 ≤ dist l33A l33E ∧ 1/2 ≤ dist l33A l33F ∧ 1/2 ≤ dist l33B l33C ∧
    1/2 ≤ dist l33B l33D ∧ 1/2 ≤ dist l33B l33E ∧ 1/2 ≤ dist l33B l33F ∧
    1/2 ≤ dist l33C l33D ∧ 1/2 ≤ dist l33C l33E ∧ 1/2 ≤ dist l33C l33F ∧
    1/2 ≤ dist l33D l33E ∧ 1/2 ≤ dist l33D l33F ∧ 1/2 ≤ dist l33E l33F := by
  have hh := half_le_h33
  obtain ⟨-, hDB, hBE, hAE, -, hCD, -, hFE, hAD⟩ := lemma33_marked_distances
  refine ⟨by rw [dist_A_B33]; norm_num, by rw [dist_A_C33]; norm_num, by rw [hAD],
    by rw [hAE], by rw [dist_A_F33]; exact hh, by rw [dist_B_C33]; norm_num,
    by rw [dist_B_D33], by rw [hBE]; exact hh, by rw [dist_B_F33],
    by rw [hCD]; exact hh, by rw [dist_C_E33], by rw [dist_C_F33],
    by rw [dist_D_E33], by rw [dist_D_F33], by rw [dist_comm, hFE]⟩

/-- **Two different marked points are at least `1/2` apart.** -/
theorem marked_sep (j k : Fin 6) (h : j ≠ k) : 1/2 ≤ dist (m33 j).val (m33 k).val := by
  obtain ⟨hAB, hAC, hAD, hAE, hAF, hBC, hBD, hBE, hBF, hCD, hCE, hCF, hDE, hDF, hEF⟩ :=
    marked_sep_list
  fin_cases j <;> fin_cases k <;> simp at h <;>
    simp only [m33, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    first
    | assumption
    | rwa [dist_comm]

theorem m33_injective : Function.Injective m33 := by
  intro j k h
  by_contra hne
  have := marked_sep j k hne
  rw [h, dist_self] at this
  norm_num at this

/-- The marked points of the side opposite to `A`. -/
theorem opp_far_A : h33 ≤ dist l33B l33A ∧ h33 ≤ dist l33F l33A ∧ h33 ≤ dist l33C l33A := by
  have := lemma33_height_lt_one
  refine ⟨by rw [dist_comm, dist_A_B33]; linarith, by rw [dist_comm, dist_A_F33],
    by rw [dist_comm, dist_A_C33]; linarith⟩

/-- The marked points of the side opposite to `B`. -/
theorem opp_far_B : h33 ≤ dist l33A l33B ∧ h33 ≤ dist l33E l33B ∧ h33 ≤ dist l33C l33B := by
  have := lemma33_height_lt_one
  refine ⟨by rw [dist_A_B33]; linarith, by rw [dist_comm, lemma33_marked_distances.2.2.1],
    by rw [dist_comm, dist_B_C33]; linarith⟩

/-- The marked points of the side opposite to `C`. -/
theorem opp_far_C : h33 ≤ dist l33A l33C ∧ h33 ≤ dist l33D l33C ∧ h33 ≤ dist l33B l33C := by
  have := lemma33_height_lt_one
  refine ⟨by rw [dist_A_C33]; linarith, by rw [dist_comm, lemma33_marked_distances.2.2.2.2.2.1],
    by rw [dist_B_C33]; linarith⟩

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
